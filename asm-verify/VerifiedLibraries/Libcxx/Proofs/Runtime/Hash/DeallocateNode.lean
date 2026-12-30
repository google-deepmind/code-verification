/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable
public import VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.InsertDtorAtoms

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Object.PlacementTransport

/-!
# Immediate-Parametric LLVM 22 `libc++` `<__hash_table>` `__deallocate_node_list` Proofs

Placement-generic machine-code proofs (`ProofLib.ABI.V2` `FnSpecAt` / `AbiCallOk` + symbolic
execution) for both immediate-parametric LLVM 22 `libc++`
`std::__1::__hash_table::__deallocate_node_list(__next_pointer __np)` canonical templates from
`InsertDtorAtoms`:

1. **POD nodes (`hashTableDeallocNodeListPodCanonAtom nodeSize`, `52` B, `13` insns)**:
   shrink-wrapped (`cbz x1, +0x30`), `stackNeed = 32 + deleteStack`, loops over all nodes
   starting at `x1`, calling `_ZdlPvm(node, nodeSize)` for any `16 ≤ nodeSize < 65536`
   (`nodeSize % 8 = 0`).
2. **Non-trivial element nodes (`hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak`,
   `64` B, `16` insns)**: shrink-wrapped (`cbz x1, +0x3c`), `stackNeed = 32 + max dtorStack deleteStack`,
   loops over all nodes starting at `x1`, executing `ldr x20, [x0], #dtorOff`, calling
   `dtorSym(node + dtorOff)`, and then calling `_ZdlPvm(node, nodeSize)` for any
   `16 ≤ dtorOff < 256`, `dtorOff + dtorSize ≤ nodeSize < 65536` (`nodeSize % 8 = 0`).

Also exports shared immediate-decoding lemmas (`hashTableMovW1Word`, `hashTableLdrX20PostWord`,
`hashTableLdrX21PostWord`), veneer-aware call helpers, node-list representation
(`HashNodeListAt`), and `CxxAbiIface` specializations reused by `Dtor.lean`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Pure

/-! ## 1. Node-List Representation & Shared Destructor/Delete Specifications -/

public section

theorem callSpec_fn1_void_pre (stackNeed : Nat) (pre post : BitVec 64 → SepProp)
    (rb : MachineRegs) :
    (CallSpec.fn1_void stackNeed .sysv pre post).toAbiSpec.pre rb = pre rb.x0 := rfl

theorem callSpec_fn1_void_post (stackNeed : Nat) (pre post : BitVec 64 → SepProp)
    (rb rb' : MachineRegs) :
    (CallSpec.fn1_void stackNeed .sysv pre post).toAbiSpec.post rb rb' = post rb.x0 := rfl

theorem callSpec_fn2_void_pre (stackNeed : Nat) (pre post : BitVec 64 → BitVec 64 → SepProp)
    (rb : MachineRegs) :
    (CallSpec.fn2_void stackNeed .sysv pre post).toAbiSpec.pre rb = pre rb.x0 rb.x1 := rfl

theorem callSpec_fn2_void_post (stackNeed : Nat) (pre post : BitVec 64 → BitVec 64 → SepProp)
    (rb rb' : MachineRegs) :
    (CallSpec.fn2_void stackNeed .sysv pre post).toAbiSpec.post rb rb' = post rb.x0 rb.x1 := rfl

/-- Null-terminated singly-linked list of `<__hash_table>` nodes starting at `headPtr`
    (without owning the table's sentinel cell `[this + 16] ↦ headPtr`).
    Each node `n` owns its 16-byte header (`[n.ptr] ↦ next`, `[n.ptr + 8] ↦ n.hash`),
    payload `pay n.ptr n.val`, and `n.ptr ≠ 0#64`. -/
@[expose] def HashNodeListAt {α : Type} (pay : BitVec 64 → α → SepProp)
    (headPtr : BitVec 64) : List (CxxHashEntry α) → SepProp
  | [] => ⌜headPtr = 0#64⌝
  | n :: rest =>
    ⌜headPtr = n.ptr ∧ n.ptr ≠ 0#64⌝ ∗
    ptsToU64 n.ptr .full (hashHeadPtr CxxHashEntry.ptr rest) ∗
    ptsToU64 (n.ptr + 8#64) .full n.hash ∗
    pay n.ptr n.val ∗
    HashNodeListAt pay (hashHeadPtr CxxHashEntry.ptr rest) rest

@[simp] theorem hashNodeListAt_nil {α : Type} (pay : BitVec 64 → α → SepProp)
    (headPtr : BitVec 64) :
    HashNodeListAt pay headPtr ([] : List (CxxHashEntry α)) = ⌜headPtr = 0#64⌝ := rfl

@[simp] theorem hashNodeListAt_cons {α : Type} (pay : BitVec 64 → α → SepProp)
    (headPtr : BitVec 64) (n : CxxHashEntry α) (rest : List (CxxHashEntry α)) :
    HashNodeListAt pay headPtr (n :: rest) =
      (⌜headPtr = n.ptr ∧ n.ptr ≠ 0#64⌝ ∗
       ptsToU64 n.ptr .full (hashHeadPtr CxxHashEntry.ptr rest) ∗
       ptsToU64 (n.ptr + 8#64) .full n.hash ∗
       pay n.ptr n.val ∗
       HashNodeListAt pay (hashHeadPtr CxxHashEntry.ptr rest) rest) := rfl

/-- Split a sentinel-rooted `CxxHashChainAt` into the sentinel slot `[sentinel] ↦ headPtr`
    plus `HashNodeListAt` starting at `headPtr`. -/
theorem cxxHashChainAt_to_hashNodeListAt {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (sentinel : BitVec 64) (ns : List (CxxHashEntry α)) :
    CxxHashChainAt valOff elemRep nodeBlock sentinel ns ⊢
      ptsToU64 sentinel .full (hashHeadPtr CxxHashEntry.ptr ns) ∗
      HashNodeListAt (fun p v => elemRep (p + valOff) v ∗ nodeBlock p)
        (hashHeadPtr CxxHashEntry.ptr ns) ns := by
  induction ns generalizing sentinel with
  | nil =>
    simp only [cxxHashChainAt_nil, hashHeadPtr_nil, hashNodeListAt_nil]
    ipm enter as hS
    ipm frame!
  | cons n rest ih =>
    rw [cxxHashChainAt_cons]
    simp only [hashHeadPtr_cons, hashNodeListAt_cons]
    ipm enter as [hSent, hHash, hElem, hBlk, pure hNe, hChain]
    ipm have [hNext, hRest] consuming hChain by ih n.ptr
    ipm frame!

/-- Allocator-parametric `CallSpec` for sized deallocation `operator delete(void* p, size_t sz)`
    (`_ZdlPvm`), releasing an `sz`-byte block at `ptr` and transforming `allocPre` to `allocPost`. -/
@[expose] def hashDeleteSizedCallSpec (block : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp) (ptr : BitVec 64) (sz deleteStack : Nat) : CallSpec :=
  .fn2_void (stackNeed := deleteStack)
    (pre := fun ptrArg szArg =>
      ⌜ptrArg = ptr ∧ szArg = BitVec.ofNat 64 sz ∧ ptr ≠ 0#64⌝ ∗
      ptsToUninit ptr sz ∗
      block ptr sz ∗
      allocPre)
    (post := fun _ _ => allocPost)

/-- Generic `CallSpec` for an element destructor `T::~T(T* this)` destroying `elemRep elemPtr v`
    into `ptsToUninit elemPtr elemSize` while transforming `allocPre` into `allocPost`. -/
@[expose] def hashElemDtorCallSpec {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (elemSize : Nat) (allocPre allocPost : SepProp) (elemPtr : BitVec 64) (v : α)
    (dtorStack : Nat) : CallSpec :=
  .fn1_void (stackNeed := dtorStack)
    (pre := fun thisArg =>
      ⌜thisArg = elemPtr⌝ ∗
      elemRep elemPtr v ∗
      allocPre)
    (post := fun _ => ptsToUninit elemPtr elemSize ∗ allocPost)

/-- `CxxAbiIface`-specialized element destructor `CallSpec` matching `libcxxStringDtorBudgetSpec`,
    nested container destructors, and `CxxDtorContract`: destroys `elemRep elemPtr v` under
    `cxx.Heap phys slotsAvail` and yields `ptsToUninit elemPtr elemSize` with non-decreasing
    physical budget `∃ₛ phys', ⌜phys ≤ phys'⌝ ∗ cxx.Heap phys' slotsAvail`. -/
@[expose] def hashElemDtorCxxAbiCallSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl) {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (elemSize : Nat) (elemPtr : BitVec 64) (v : α) (phys slotsAvail dtorStack : Nat) : CallSpec :=
  hashElemDtorCallSpec elemRep elemSize (cxx.Heap phys slotsAvail)
    (∃ₛ phys', ⌜phys ≤ phys'⌝ ∗ cxx.Heap phys' slotsAvail) elemPtr v dtorStack

/-- `AbiSpec` form of `hashElemDtorCxxAbiCallSpec`. -/
@[expose] def hashElemDtorCxxAbiSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl) {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (elemSize : Nat) (elemPtr : BitVec 64) (v : α) (phys slotsAvail dtorStack : Nat) : AbiSpec :=
  (hashElemDtorCxxAbiCallSpec cxx elemRep elemSize elemPtr v phys slotsAvail dtorStack).toAbiSpec

/-- Fold an abstract allocator/world state `s0 : S` across a list of destroyed & deallocated nodes:
    for each entry `e`, applies `dtorStep` (element destructor) followed by `delStep` (node delete). -/
@[expose] def hashDtorFoldState {α S : Type} (dtorStep : S → α → S) (delStep : S → S)
    (s0 : S) (ns : List (CxxHashEntry α)) : S :=
  ns.foldl (fun s e => delStep (dtorStep s e.val)) s0

@[simp] theorem hashDtorFoldState_nil {α S : Type} (dtorStep : S → α → S) (delStep : S → S)
    (s0 : S) :
    hashDtorFoldState dtorStep delStep s0 ([] : List (CxxHashEntry α)) = s0 := rfl

@[simp] theorem hashDtorFoldState_cons {α S : Type} (dtorStep : S → α → S) (delStep : S → S)
    (s0 : S) (n : CxxHashEntry α) (rest : List (CxxHashEntry α)) :
    hashDtorFoldState dtorStep delStep s0 (n :: rest) =
      hashDtorFoldState dtorStep delStep (delStep (dtorStep s0 n.val)) rest := rfl

theorem hashDtorFoldState_succ {α : Type} (k : Nat) (ns : List (CxxHashEntry α)) :
    hashDtorFoldState (fun n _ => n) (fun n => n + 1) k ns = k + ns.length := by
  induction ns generalizing k with
  | nil => simp
  | cons n rest ih =>
    simp only [hashDtorFoldState_cons, ih, List.length_cons]
    omega

/-- Lift `cxx.delete_sized_block_ok` into `FnSpecAt` for `hashDeleteSizedCallSpec`. -/
theorem fnSpecAt_hashDeleteSized_of_cxxAbi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (ptr : BitVec 64) (sz physAvail slotsAvail : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (hashDeleteSizedCallSpec cxx.Block (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail + Mallocng.Pure.freePhysRefund sz) slotsAvail)
        ptr sz cxx.deleteStackNeed) := by
  apply fnSpecAt_of_abiCallOk
  have hOk := AbiCallOk.mono_ctx hCxx (cxx.delete_sized_block_ok ptr sz physAvail slotsAvail)
  refine hOk.conseq
    (hneed := by
      dsimp only [freeBlockBudgetSpec, hashDeleteSizedCallSpec, CallSpec.fn2_void,
        CallSpec.toAbiSpec, CallSig.c]
      exact Nat.le_refl _) ?_ ?_
  · intro rb
    rw [hashDeleteSizedCallSpec, callSpec_fn2_void_pre]
    dsimp only [freeBlockBudgetSpec]
    ipm enter as [pure hP, hU, hB, hH]
    rcases hP with ⟨hx0, _, hne⟩
    ipm frame!
  · intro rb rb'
    rw [hashDeleteSizedCallSpec, callSpec_fn2_void_post]
    dsimp only [freeBlockBudgetSpec]
    exact Entails.rfl

/-- Existential-budget lift of `cxx.delete_sized_block_ok` into `FnSpecAt` for
    `hashDeleteSizedCallSpec`. -/
theorem fnSpecAt_hashDeleteSized_of_cxxAbi_exists {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (ptr : BitVec 64) (sz minPhys slotsAvail : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (hashDeleteSizedCallSpec cxx.Block
        (∃ₛ phys', ⌜minPhys ≤ phys'⌝ ∗ cxx.Heap phys' slotsAvail)
        (∃ₛ phys', ⌜minPhys + Mallocng.Pure.freePhysRefund sz ≤ phys'⌝ ∗ cxx.Heap phys' slotsAvail)
        ptr sz cxx.deleteStackNeed) := by
  apply fnSpecAt_of_abiCallOk
  intro rb cap hsp hcap
  rw [hashDeleteSizedCallSpec, callSpec_fn2_void_pre]
  simp only [callSpec_fn2_void_post]
  refine Reaches.mono_pre (P' :=
    ∃ₛ phys' : Nat, ⌜minPhys ≤ phys'⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (freeBlockBudgetSpec cxx.Heap cxx.Block ptr sz phys' slotsAvail
          cxx.deleteStackNeed).pre rb)) ?_ ?_
  · ipm enter as [hCtx, hRegs, hStk, pure hP, hU, hB, exists phys', [pure hLe, hHeap]]
    rcases hP with ⟨hx0, _, hne⟩
    ipm goal exists phys'
    dsimp only [freeBlockBudgetSpec]
    ipm frame!
  · refine Reaches.exists_left fun phys' => Reaches.pure_left fun hLe => ?_
    have hDel := AbiCallOk.mono_ctx hCxx (cxx.delete_sized_block_ok ptr sz phys' slotsAvail)
    refine Reaches.mono_post ?_ (hDel rb cap hsp hcap)
    intro pc'
    dsimp only [freeBlockBudgetSpec]
    ipm enter as [pure hPc, exists rb', [pure hCs, hRegs', hStk', hHeap']]
    ipm goal split; · ipm goal pure; exact hPc
    ipm goal exists rb'
    ipm goal split; · ipm goal pure; exact hCs
    ipm frame [hRegs', hStk']
    ipm goal exists (phys' + Mallocng.Pure.freePhysRefund sz)
    ipm frame!

/-- Lift a `hashElemDtorCxxAbiCallSpec` family to existential lower-bounded `cxx.Heap` state. -/
theorem fnSpecAt_hashElemDtor_of_cxxAbi_exists {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (cxx : CxxAbiIface onExit pl) {α : Type} (dtorAddr : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (elemSize : Nat)
    (elemPtr : BitVec 64) (v : α) (phys0 minPhys slotsAvail dtorStack : Nat)
    (hGe0 : phys0 ≤ minPhys)
    (hDtor : ∀ phys, phys0 ≤ phys →
      ctx ⊢ FnSpecAt onExit dtorAddr
        (hashElemDtorCxxAbiCallSpec cxx elemRep elemSize elemPtr v phys slotsAvail dtorStack)) :
    ctx ⊢ FnSpecAt onExit dtorAddr
      (hashElemDtorCallSpec elemRep elemSize
        (∃ₛ phys', ⌜minPhys ≤ phys'⌝ ∗ cxx.Heap phys' slotsAvail)
        (∃ₛ phys', ⌜minPhys ≤ phys'⌝ ∗ cxx.Heap phys' slotsAvail)
        elemPtr v dtorStack) := by
  apply fnSpecAt_of_abiCallOk
  intro rb cap hsp hcap
  rw [hashElemDtorCallSpec, callSpec_fn1_void_pre]
  simp only [callSpec_fn1_void_post]
  refine Reaches.mono_pre (P' :=
    ∃ₛ phys' : Nat, ⌜minPhys ≤ phys'⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (hashElemDtorCxxAbiCallSpec cxx elemRep elemSize elemPtr v phys' slotsAvail
          dtorStack).toAbiSpec.pre rb)) ?_ ?_
  · ipm enter as [hCtx, hRegs, hStk, pure hx0, hElem, exists phys', [pure hLe, hHeap]]
    ipm goal exists phys'
    rw [hashElemDtorCxxAbiCallSpec, hashElemDtorCallSpec, callSpec_fn1_void_pre]
    ipm frame!
  · refine Reaches.exists_left fun phys' => Reaches.pure_left fun hLe => ?_
    have hOk := abiCallOk_of_fnSpecAt (hDtor phys' (Nat.le_trans hGe0 hLe))
    refine Reaches.mono_post ?_ (hOk rb cap hsp hcap)
    intro pc'
    simp only [hashElemDtorCxxAbiCallSpec, hashElemDtorCallSpec, callSpec_fn1_void_post]
    ipm enter as [pure hPc, exists rb', [pure hCs, hRegs', hStk', hU, exists phys'', [pure hLe', hHeap']]]
    ipm goal split; · ipm goal pure; exact hPc
    ipm goal exists rb'
    ipm goal split; · ipm goal pure; exact hCs
    ipm frame [hRegs', hStk', hU]
    ipm goal exists phys''
    ipm frame!

/-! ## 2. `__deallocate_node_list` Specifications (POD & Non-Trivial Element) -/

/-- Calling-convention-abstract `CallSpec` for immediate-parametric POD
    `std::__1::__hash_table::__deallocate_node_list(__next_pointer __np)` (`52` B, `13` insns,
    `stackNeed = 32 + deleteStack`). -/
@[expose] def hashTableDeallocNodeListPodCallSpec {α : Type}
    (pay : BitVec 64 → α → SepProp) (allocState : Nat → SepProp)
    (ns : List (CxxHashEntry α)) (k deleteStack : Nat) : CallSpec :=
  .fn2_void (stackNeed := 32 + deleteStack)
    (pre := fun _ headArg =>
      HashNodeListAt pay headArg ns ∗ allocState k)
    (post := fun _ _ => allocState (k + ns.length))

/-- `AbiSpec` form of `hashTableDeallocNodeListPodCallSpec`. -/
@[expose] def hashTableDeallocNodeListPodSpec {α : Type}
    (pay : BitVec 64 → α → SepProp) (allocState : Nat → SepProp)
    (ns : List (CxxHashEntry α)) (k deleteStack : Nat) : AbiSpec :=
  (hashTableDeallocNodeListPodCallSpec pay allocState ns k deleteStack).toAbiSpec

/-- `CxxAbiIface`-specialized `CallSpec` for POD `__deallocate_node_list`. -/
@[expose] def hashTableDeallocNodeListPodCxxAbiCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type} (nodeSize : Nat)
    (pay : BitVec 64 → α → SepProp) (ns : List (CxxHashEntry α))
    (physAvail slotsAvail : Nat) : CallSpec :=
  .fn2_void (stackNeed := 32 + cxx.deleteStackNeed)
    (pre := fun _ headArg =>
      HashNodeListAt pay headArg ns ∗ cxx.Heap physAvail slotsAvail)
    (post := fun _ _ =>
      cxx.Heap (physAvail + ns.length * Mallocng.Pure.freePhysRefund nodeSize) slotsAvail)

/-- `AbiSpec` form of `hashTableDeallocNodeListPodCxxAbiCallSpec`. -/
@[expose] def hashTableDeallocNodeListPodCxxAbiSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type} (nodeSize : Nat)
    (pay : BitVec 64 → α → SepProp) (ns : List (CxxHashEntry α))
    (physAvail slotsAvail : Nat) : AbiSpec :=
  (hashTableDeallocNodeListPodCxxAbiCallSpec cxx nodeSize pay ns physAvail slotsAvail).toAbiSpec

/-- Calling-convention-abstract `CallSpec` for immediate-parametric non-trivial element
    `std::__1::__hash_table::__deallocate_node_list(__next_pointer __np)` (`64` B, `16` insns,
    `stackNeed = 32 + max dtorStack deleteStack`), threading an abstract state
    `allocState : S → SepProp` through each element destructor (`dtorStep`) and node
    deallocation (`delStep`). -/
@[expose] def hashTableDeallocNodeListElemCallSpec {α S : Type}
    (pay : BitVec 64 → α → SepProp) (allocState : S → SepProp)
    (dtorStep : S → α → S) (delStep : S → S)
    (ns : List (CxxHashEntry α)) (s0 : S) (dtorStack deleteStack : Nat) : CallSpec :=
  .fn2_void (stackNeed := 32 + max dtorStack deleteStack)
    (pre := fun _ headArg =>
      HashNodeListAt pay headArg ns ∗ allocState s0)
    (post := fun _ _ => allocState (hashDtorFoldState dtorStep delStep s0 ns))

/-- `AbiSpec` form of `hashTableDeallocNodeListElemCallSpec`. -/
@[expose] def hashTableDeallocNodeListElemSpec {α S : Type}
    (pay : BitVec 64 → α → SepProp) (allocState : S → SepProp)
    (dtorStep : S → α → S) (delStep : S → S)
    (ns : List (CxxHashEntry α)) (s0 : S) (dtorStack deleteStack : Nat) : AbiSpec :=
  (hashTableDeallocNodeListElemCallSpec pay allocState dtorStep delStep ns s0
    dtorStack deleteStack).toAbiSpec

/-- `CxxAbiIface`-specialized `CallSpec` for non-trivial element `__deallocate_node_list`. -/
@[expose] def hashTableDeallocNodeListElemCxxAbiCallSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type} (nodeSize : Nat)
    (pay : BitVec 64 → α → SepProp) (ns : List (CxxHashEntry α))
    (physAvail slotsAvail dtorStack : Nat) : CallSpec :=
  .fn2_void (stackNeed := 32 + max dtorStack cxx.deleteStackNeed)
    (pre := fun _ headArg =>
      HashNodeListAt pay headArg ns ∗ cxx.Heap physAvail slotsAvail)
    (post := fun _ _ =>
      ∃ₛ phys', ⌜physAvail + ns.length * Mallocng.Pure.freePhysRefund nodeSize ≤ phys'⌝ ∗
        cxx.Heap phys' slotsAvail)

/-- `AbiSpec` form of `hashTableDeallocNodeListElemCxxAbiCallSpec`. -/
@[expose] def hashTableDeallocNodeListElemCxxAbiSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl) {α : Type} (nodeSize : Nat)
    (pay : BitVec 64 → α → SepProp) (ns : List (CxxHashEntry α))
    (physAvail slotsAvail dtorStack : Nat) : AbiSpec :=
  (hashTableDeallocNodeListElemCxxAbiCallSpec cxx nodeSize pay ns physAvail slotsAvail
    dtorStack).toAbiSpec

/-! ## 3. Shared Immediate-Word Decoding, Node Coalescing, & Veneer-Aware Call Helpers -/

/-- Extract a 32-bit little-endian word from the left half of `xs ++ ys`. -/
theorem word32OfBytesLE_append_left (xs ys : List (BitVec 8)) (off : Nat)
    (h : off + 4 ≤ xs.length) :
    Arm64.word32OfBytesLE (xs ++ ys) off = Arm64.word32OfBytesLE xs off := by
  simp only [Arm64.word32OfBytesLE]
  have h0 : off < xs.length := by omega
  have h1 : off + 1 < xs.length := by omega
  have h2 : off + 2 < xs.length := by omega
  have h3 : off + 3 < xs.length := by omega
  simp [List.getElem?_append_left, h0, h1, h2, h3]

/-- Extract a 32-bit little-endian word from the right half of `xs ++ ys`. -/
theorem word32OfBytesLE_append_right (xs ys : List (BitVec 8)) (off : Nat)
    (h : xs.length ≤ off) :
    Arm64.word32OfBytesLE (xs ++ ys) off = Arm64.word32OfBytesLE ys (off - xs.length) := by
  simp only [Arm64.word32OfBytesLE]
  have h0 : xs.length ≤ off := by omega
  have h1 : xs.length ≤ off + 1 := by omega
  have h2 : xs.length ≤ off + 2 := by omega
  have h3 : xs.length ≤ off + 3 := by omega
  have e1 : off + 1 - xs.length = off - xs.length + 1 := by omega
  have e2 : off + 2 - xs.length = off - xs.length + 2 := by omega
  have e3 : off + 3 - xs.length = off - xs.length + 3 := by omega
  simp [List.getElem?_append_right, h0, h1, h2, h3, e1, e2, e3]

/-- Round-trip `word32OfBytesLE (leBytes32 w ++ rest) 0 = w`. -/
theorem word32OfBytesLE_leBytes32_append (w : BitVec 32) (rest : List (BitVec 8)) :
    Arm64.word32OfBytesLE (Arm64.leBytes32 w ++ rest) 0 = w := by
  simp only [Arm64.word32OfBytesLE, Arm64.leBytes32, List.cons_append, List.nil_append]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · have hlt8 : i - 8 < 8 := by omega
      have heq : 8 + (i - 8) = i := by omega
      simp [h8, hlt8, heq]
    · by_cases h24 : i < 24
      · have hn1 : ¬(i - 8 < 8) := by omega
        have hl2 : i - 8 - 8 < 8 := by omega
        have heq : 16 + (i - 8 - 8) = i := by omega
        simp [h8, hn1, hl2, heq]
      · have hn1 : ¬(i - 8 < 8) := by omega
        have hn2 : ¬(i - 8 - 8 < 8) := by omega
        have hl3 : i - 8 - 8 - 8 < 8 := by omega
        have heq : 24 + (i - 8 - 8 - 8) = i := by omega
        simp [h8, hn1, hn2, hl3, heq]

private theorem bv32_and_beq_false_of_fixed {w base fixed m c : BitVec 32}
    (hfix : w &&& fixed = base &&& fixed)
    (hne : (base &&& fixed) &&& m ≠ c &&& fixed) :
    (w &&& m == c) = false := by
  cases heq : (w &&& m == c)
  · rfl
  · exfalso
    have h1 := eq_of_beq heq
    have h2 : (w &&& m) &&& fixed = c &&& fixed := congrArg (· &&& fixed) h1
    have h3 : (w &&& m) &&& fixed = (w &&& fixed) &&& m := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_and]
      cases w.getLsbD i <;> cases m.getLsbD i <;> cases fixed.getLsbD i <;> rfl
    rw [h3, hfix] at h2
    exact hne h2

private theorem bv32_beq_false_of_fixed {w base fixed c : BitVec 32}
    (hfix : w &&& fixed = base &&& fixed)
    (hne : base &&& fixed ≠ c &&& fixed) :
    (w == c) = false := by
  cases heq : (w == c)
  · rfl
  · exfalso; rw [eq_of_beq heq] at hfix; exact hne hfix.symm

private theorem bv32_and_beq_true_of_fixed {w base fixed m c : BitVec 32}
    (hfix : w &&& fixed = base &&& fixed)
    (hsub : m &&& fixed = m)
    (heq : (base &&& fixed) &&& m = c) :
    (w &&& m == c) = true := by
  have h1 : w &&& m = (w &&& fixed) &&& m := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hm := congrArg (fun v => v.getLsbD i) hsub
    simp only [BitVec.getLsbD_and] at hm ⊢
    cases hm' : m.getLsbD i <;> simp [hm'] at hm ⊢
    simp [hm]
  rw [h1, hfix, heq]; exact beq_self_eq_true c

private theorem nat_testBit_of_lt_pow {n k : Nat} (h : n < 2 ^ k) : n.testBit k = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

/-- Exact AArch64 decode of `hashTableMovW1Word nodeSize` (`MOVZ W1, #nodeSize`) for
    `nodeSize < 65536`. -/
theorem decode_hashTableMovW1Word {nodeSize : Nat} (hlt : nodeSize < 65536) :
    Arm64.decode (hashTableMovW1Word nodeSize) =
      some (.moveWide .W32 .MOVZ .x1 (BitVec.ofNat 16 nodeSize) 0) := by
  have hmod : nodeSize &&& 0xFFFF = nodeSize := by
    have := Nat.and_two_pow_sub_one_eq_mod nodeSize 16
    simpa [Nat.mod_eq_of_lt hlt] using this
  have hbit : ∀ i : Nat, i < 32 →
      (hashTableMovW1Word nodeSize).getLsbD i =
        ((0x52800001#32).getLsbD i ||
          (decide (5 ≤ i ∧ i < 21) && (BitVec.ofNat 16 nodeSize).getLsbD (i - 5))) := by
    intro i hi
    simp only [hashTableMovW1Word, hmod, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h5 : i < 5
    · have hnot : ¬(5 ≤ i ∧ i < 21) := by omega
      simp [h5, hnot]
    · by_cases h21 : i < 21
      · have hge : 5 ≤ i ∧ i < 21 := by omega
        have hlt16 : i - 5 < 16 := by omega
        have hlt32 : i - 5 < 32 := by omega
        simp [h5, hge, hlt16, hlt32]
      · have hnot : ¬(5 ≤ i ∧ i < 21) := by omega
        have h0 : nodeSize.testBit (i - 5) = false :=
          nat_testBit_of_lt_pow
            (Nat.lt_of_lt_of_le (show nodeSize < 2 ^ 16 by omega)
              (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h5, hnot, h0]
  have hfix : hashTableMovW1Word nodeSize &&& 0xffe0001f#32 = 0x52800001#32 &&& 0xffe0001f#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, hbit i hi]
    by_cases hmid : 5 ≤ i ∧ i < 21
    · have h0 : (0xffe0001f#32).getLsbD i = false :=
        (by decide : ∀ j : Fin 32, 5 ≤ j.val → j.val < 21 → (0xffe0001f#32).getLsbD j.val = false)
          ⟨i, hi⟩ hmid.1 hmid.2
      simp [h0]
    · simp [hmid]
  have h31 : (hashTableMovW1Word nodeSize).getLsbD 31 = false := by
    have := congrArg (fun v => v.getLsbD 31) hfix; simpa using this
  have hopc : (hashTableMovW1Word nodeSize).extractLsb' 29 2 = 2#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hbit (29 + i) (by omega)]
    have hnot : ¬(5 ≤ 29 + i ∧ 29 + i < 21) := by omega
    simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
    exact (by decide : ∀ j : Fin 2, (0x52800001#32).getLsbD (29 + j.val) = (2#2).getLsbD j.val) ⟨i, hi⟩
  have hhw : (hashTableMovW1Word nodeSize).extractLsb' 21 2 = 0#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hbit (21 + i) (by omega)]
    have hnot : ¬(5 ≤ 21 + i ∧ 21 + i < 21) := by omega
    simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
    exact (by decide : ∀ j : Fin 2, (0x52800001#32).getLsbD (21 + j.val) = (0#2).getLsbD j.val) ⟨i, hi⟩
  have hrd : (hashTableMovW1Word nodeSize).extractLsb' 0 5 = 1#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [hbit i (by omega)]
    have hnot : ¬(5 ≤ i ∧ i < 21) := by omega
    simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
    exact (by decide : ∀ j : Fin 5, (0x52800001#32).getLsbD j.val = (1#5).getLsbD j.val) ⟨i, hi⟩
  have himm : (hashTableMovW1Word nodeSize).extractLsb' 5 16 = BitVec.ofNat 16 nodeSize := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hbit (5 + i) (by omega)]
    have h0 : (0x52800001#32).getLsbD (5 + i) = false :=
      (by decide : ∀ j : Fin 16, (0x52800001#32).getLsbD (5 + j.val) = false) ⟨i, hi⟩
    have hrange : 5 ≤ 5 + i ∧ 5 + i < 21 := by omega
    simp [h0, hrange]
  unfold Arm64.decode
  simp only [
    bv32_beq_false_of_fixed hfix (by decide : (0x52800001#32 &&& 0xffe0001f#32) ≠ 0xd503201f#32 &&& 0xffe0001f#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0x52800001#32 &&& 0xffe0001f#32) &&& 0xffe0001f#32 ≠ 0xd4000001#32 &&& 0xffe0001f#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0x52800001#32 &&& 0xffe0001f#32) &&& 0xffe0001f#32 ≠ 0xd4200000#32 &&& 0xffe0001f#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0x52800001#32 &&& 0xffe0001f#32) &&& 0xfffff01f#32 ≠ 0xd503201f#32 &&& 0xffe0001f#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0x52800001#32 &&& 0xffe0001f#32) &&& 0xffff0000#32 ≠ 0x00000000#32 &&& 0xffe0001f#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0x52800001#32 &&& 0xffe0001f#32) &&& 0xffffffe0#32 ≠ 0xd50b7420#32 &&& 0xffe0001f#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0x52800001#32 &&& 0xffe0001f#32) &&& 0xffffffe0#32 ≠ 0xd50b7b20#32 &&& 0xffe0001f#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0x52800001#32 &&& 0xffe0001f#32) &&& 0xffffffe0#32 ≠ 0xd50b7520#32 &&& 0xffe0001f#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0x52800001#32 &&& 0xffe0001f#32) &&& 0x1f000000#32 ≠ 0x10000000#32 &&& 0xffe0001f#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0x52800001#32 &&& 0xffe0001f#32) &&& 0x1f800000#32 ≠ 0x11000000#32 &&& 0xffe0001f#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0x52800001#32 &&& 0xffe0001f#32) &&& 0x1f800000#32 ≠ 0x12000000#32 &&& 0xffe0001f#32),
    bv32_and_beq_true_of_fixed hfix (by decide : 0x1f800000#32 &&& 0xffe0001f#32 = 0x1f800000#32)
      (by decide : (0x52800001#32 &&& 0xffe0001f#32) &&& 0x1f800000#32 = 0x12800000#32),
    h31, hopc, hhw, hrd, himm, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem decode_ldrPostWord_core {base : BitVec 32} {rt : Reg} {dtorOff : Nat}
    (hlt : dtorOff < 256)
    (hBaseHi : base &&& 0xffe00fe0#32 = 0xf8400400#32)
    (hBaseMid : base &&& 0x001ff000#32 = 0#32)
    (hRt : Reg.fromZRBits (base.extractLsb' 0 5) = rt)
    (hRtNe0 : base.extractLsb' 0 5 ≠ 0#5) :
    Arm64.decode (base ||| (BitVec.ofNat 32 (dtorOff &&& 0x1FF) <<< 12)) =
      some (.ldr .W64 .X64 false rt (.PostIndex .x0 (BitVec.ofNat 64 dtorOff))) := by
  let w := base ||| (BitVec.ofNat 32 (dtorOff &&& 0x1FF) <<< 12)
  have hmod : dtorOff &&& 0x1FF = dtorOff := by
    have := Nat.and_two_pow_sub_one_eq_mod dtorOff 9
    simpa [Nat.mod_eq_of_lt (by omega : dtorOff < 2 ^ 9)] using this
  have hbit : ∀ i : Nat, i < 32 →
      w.getLsbD i =
        (base.getLsbD i || (decide (12 ≤ i ∧ i < 21) && (BitVec.ofNat 9 dtorOff).getLsbD (i - 12))) := by
    intro i hi
    simp only [w, hmod, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and]
    by_cases h12 : i < 12
    · have hnot : ¬(12 ≤ i ∧ i < 21) := by omega
      simp [h12, hnot]
    · by_cases h21 : i < 21
      · have hge : 12 ≤ i ∧ i < 21 := by omega
        have hlt9 : i - 12 < 9 := by omega
        have hlt32 : i - 12 < 32 := by omega
        simp [h12, hge, hlt9, hlt32]
      · have hnot : ¬(12 ≤ i ∧ i < 21) := by omega
        have h0 : dtorOff.testBit (i - 12) = false :=
          nat_testBit_of_lt_pow
            (Nat.lt_of_lt_of_le (show dtorOff < 2 ^ 8 by omega)
              (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h12, hnot, h0]
  have hfix : w &&& 0xffe00fe0#32 = 0xf8400400#32 &&& 0xffe00fe0#32 := by
    rw [← hBaseHi]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, hbit i hi]
    by_cases hmid : 12 ≤ i ∧ i < 21
    · have h0 : (0xffe00fe0#32).getLsbD i = false :=
        (by decide : ∀ j : Fin 32, 12 ≤ j.val → j.val < 21 → (0xffe00fe0#32).getLsbD j.val = false)
          ⟨i, hi⟩ hmid.1 hmid.2
      simp [h0]
    · simp [hmid]
  have hfixLo : ∀ i : Nat, i < 5 → w.getLsbD i = base.getLsbD i := by
    intro i hi; rw [hbit i (by omega)]
    have hnot : ¬(12 ≤ i ∧ i < 21) := by omega
    simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
  have hfixBit : ∀ i : Nat, i < 32 → (0xffe00fe0#32).getLsbD i = true →
      w.getLsbD i = (0xf8400400#32).getLsbD i := by
    intro i hi hm
    have := congrArg (fun v => v.getLsbD i) hfix
    simpa [BitVec.getLsbD_and, hm] using this
  have hsz : w.extractLsb' 30 2 = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hfixBit (30 + i) (by omega)
      ((by decide : ∀ j : Fin 2, (0xffe00fe0#32).getLsbD (30 + j.val) = true) ⟨i, hi⟩)]
    exact (by decide : ∀ j : Fin 2, (0xf8400400#32).getLsbD (30 + j.val) = (3#2).getLsbD j.val) ⟨i, hi⟩
  have hopc : w.extractLsb' 22 2 = 1#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hfixBit (22 + i) (by omega)
      ((by decide : ∀ j : Fin 2, (0xffe00fe0#32).getLsbD (22 + j.val) = true) ⟨i, hi⟩)]
    exact (by decide : ∀ j : Fin 2, (0xf8400400#32).getLsbD (22 + j.val) = (1#2).getLsbD j.val) ⟨i, hi⟩
  have hrn : w.extractLsb' 5 5 = 0#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hfixBit (5 + i) (by omega)
      ((by decide : ∀ j : Fin 5, (0xffe00fe0#32).getLsbD (5 + j.val) = true) ⟨i, hi⟩)]
    exact (by decide : ∀ j : Fin 5, (0xf8400400#32).getLsbD (5 + j.val) = (0#5).getLsbD j.val) ⟨i, hi⟩
  have hrtBits : w.extractLsb' 0 5 = base.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    exact hfixLo i hi
  have hbit21 : w.getLsbD 21 = false :=
    hfixBit 21 (by omega) (by decide)
  have hmode2 : w.extractLsb' 10 2 = 1#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hfixBit (10 + i) (by omega)
      ((by decide : ∀ j : Fin 2, (0xffe00fe0#32).getLsbD (10 + j.val) = true) ⟨i, hi⟩)]
    exact (by decide : ∀ j : Fin 2, (0xf8400400#32).getLsbD (10 + j.val) = (1#2).getLsbD j.val) ⟨i, hi⟩
  have himm9 : w.extractLsb' 12 9 = BitVec.ofNat 9 dtorOff := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [hbit (12 + i) (by omega)]
    have h0 : base.getLsbD (12 + i) = false := by
      have hm := congrArg (fun v => v.getLsbD (12 + i)) hBaseMid
      have hm1 : (0x001ff000#32).getLsbD (12 + i) = true :=
        (by decide : ∀ j : Fin 9, (0x001ff000#32).getLsbD (12 + j.val) = true) ⟨i, hi⟩
      simpa [BitVec.getLsbD_and, hm1] using hm
    have hrange : 12 ≤ 12 + i ∧ 12 + i < 21 := by omega
    simp [h0, hrange]
  have hsext : (BitVec.ofNat 9 dtorOff).signExtend 64 = BitVec.ofNat 64 dtorOff := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
    by_cases h9 : i < 9
    · simp [h9]
    · have hmsb : (BitVec.ofNat 9 dtorOff).msb = false := by
        rw [BitVec.msb_eq_getLsbD_last]
        change (BitVec.ofNat 9 dtorOff).getLsbD 8 = false
        rw [BitVec.getLsbD_ofNat]
        simp [nat_testBit_of_lt_pow (by omega : dtorOff < 2 ^ 8)]
      have hbig : dtorOff.testBit i = false :=
        nat_testBit_of_lt_pow
          (Nat.lt_of_lt_of_le (show dtorOff < 2 ^ 8 by omega)
            (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h9, hmsb, hbig]
  have hne0 : (base.extractLsb' 0 5 == 0#5) = false := by
    cases heq : (base.extractLsb' 0 5 == 0#5)
    · rfl
    · exact absurd (eq_of_beq heq) hRtNe0
  change Arm64.decode w = _
  unfold Arm64.decode
  simp only [
    bv32_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) ≠ 0xd503201f#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xffe0001f#32 ≠ 0xd4000001#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xffe0001f#32 ≠ 0xd4200000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xfffff01f#32 ≠ 0xd503201f#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xffff0000#32 ≠ 0x00000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xffffffe0#32 ≠ 0xd50b7420#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xffffffe0#32 ≠ 0xd50b7b20#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xffffffe0#32 ≠ 0xd50b7520#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x1f000000#32 ≠ 0x10000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x1f800000#32 ≠ 0x11000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x1f800000#32 ≠ 0x12000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x1f800000#32 ≠ 0x12800000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x1f800000#32 ≠ 0x13000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x7f800000#32 ≠ 0x13800000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x7c000000#32 ≠ 0x14000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x7e000000#32 ≠ 0x34000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x7e000000#32 ≠ 0x36000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xff000010#32 ≠ 0x54000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xff9ffc1f#32 ≠ 0xd61f0000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x1f000000#32 ≠ 0x0a000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x1f200000#32 ≠ 0x0b000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x1fe00000#32 ≠ 0x0b200000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x1fe0fc00#32 ≠ 0x1a000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x3fe00410#32 ≠ 0x3a400000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x3fe00800#32 ≠ 0x1a800000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x7fff0000#32 ≠ 0x5ac00000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x7fe0e000#32 ≠ 0x1ac04000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x7fe00000#32 ≠ 0x1ac00000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x7f000000#32 ≠ 0x1b000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x7f800000#32 ≠ 0x28000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x3e000000#32 ≠ 0x28000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xffc00000#32 ≠ 0xf9800000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xffe00c00#32 ≠ 0xf8800000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0xffe00c00#32 ≠ 0xf8a00800#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x3f200c00#32 ≠ 0x38200000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x3f200c00#32 ≠ 0x19000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_false_of_fixed hfix (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x3f000000#32 ≠ 0x39000000#32 &&& 0xffe00fe0#32),
    bv32_and_beq_true_of_fixed hfix (by decide : 0x3f000000#32 &&& 0xffe00fe0#32 = 0x3f000000#32)
      (by decide : (0xf8400400#32 &&& 0xffe00fe0#32) &&& 0x3f000000#32 = 0x38000000#32),
    hsz, hopc, hrn, hrtBits, hRt, hbit21, hmode2, himm9, hsext, hne0,
    Bool.and_false, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
  rfl

/-- Exact AArch64 decode of `hashTableLdrX20PostWord dtorOff` (`LDR X20, [X0], #dtorOff`)
    for `dtorOff < 256`. -/
theorem decode_hashTableLdrX20PostWord {dtorOff : Nat} (hlt : dtorOff < 256) :
    Arm64.decode (hashTableLdrX20PostWord dtorOff) =
      some (.ldr .W64 .X64 false .x20 (.PostIndex .x0 (BitVec.ofNat 64 dtorOff))) :=
  decode_ldrPostWord_core hlt (by decide) (by decide) (by decide) (by decide)

/-- Exact AArch64 decode of `hashTableLdrX21PostWord dtorOff` (`LDR X21, [X0], #dtorOff`)
    for `dtorOff < 256`. -/
theorem decode_hashTableLdrX21PostWord {dtorOff : Nat} (hlt : dtorOff < 256) :
    Arm64.decode (hashTableLdrX21PostWord dtorOff) =
      some (.ldr .W64 .X64 false .x21 (.PostIndex .x0 (BitVec.ofNat 64 dtorOff))) :=
  decode_ldrPostWord_core hlt (by decide) (by decide) (by decide) (by decide)

/-- Coalesce a POD node's 16-byte header (`[p] ↦ next`, `[p + 8] ↦ hash`) and payload tail
    `ptsToUninit (p + 16#64) (nodeSize - 16)` into `ptsToUninit p nodeSize` via `|==>`. -/
theorem hashNodePod_to_uninit {p next hash : BitVec 64} {nodeSize : Nat} (hge : 16 ≤ nodeSize) :
    (ptsToU64 p .full next ∗ ptsToU64 (p + 8#64) .full hash ∗
      ptsToUninit (p + 16#64) (nodeSize - 16)) ⊢ |==> ptsToUninit p nodeSize := by
  ipm enter as [h0, h8, hTail]
  ipm update hU0 consuming h0 by AtomSep.ptsToU64_to_uninit p next
  ipm update hU8 consuming h8 by AtomSep.ptsToU64_to_uninit (p + 8#64) hash
  ipm update intro
  ipm have hU16 consuming [hU0, hU8] by
    ptsToUninit_coalesce_entails (addr1 := p) (addr2 := p + 8#64) (m := 8) (n := 8) rfl
  have hAllEq : (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) (nodeSize - 16)) ⊢
      ptsToUninit p nodeSize := by
    have hsum : 16 + (nodeSize - 16) = nodeSize := by omega
    simpa only [hsum] using
      (ptsToUninit_coalesce_entails (addr1 := p) (addr2 := p + 16#64) (m := 16)
        (n := nodeSize - 16) rfl)
  ipm have hAll consuming [hU16, hTail] by hAllEq
  ipm goal exact hAll

/-- Coalesce a destroyed non-trivial node's 16-byte header, pre-`dtorOff` prefix, destroyed
    `dtorSize`-byte subobject at `p + dtorOff`, and post-element suffix into `ptsToUninit p nodeSize`. -/
theorem hashNodeElem_to_uninit {p next hash : BitVec 64} {dtorOff dtorSize nodeSize : Nat}
    (hge : 16 ≤ dtorOff) (hend : dtorOff + dtorSize ≤ nodeSize) :
    (ptsToU64 p .full next ∗ ptsToU64 (p + 8#64) .full hash ∗
      ptsToUninit (p + 16#64) (dtorOff - 16) ∗
      ptsToUninit (p + BitVec.ofNat 64 dtorOff) dtorSize ∗
      ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize))
        (nodeSize - (dtorOff + dtorSize))) ⊢ |==> ptsToUninit p nodeSize := by
  ipm enter as [h0, h8, hPre, hMid, hSuf]
  ipm update hU0 consuming h0 by AtomSep.ptsToU64_to_uninit p next
  ipm update hU8 consuming h8 by AtomSep.ptsToU64_to_uninit (p + 8#64) hash
  ipm update intro
  ipm have hU16 consuming [hU0, hU8] by
    ptsToUninit_coalesce_entails (addr1 := p) (addr2 := p + 8#64) (m := 8) (n := 8) rfl
  have hpre : (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) (dtorOff - 16)) ⊢
      ptsToUninit p dtorOff := by
    have hs : 16 + (dtorOff - 16) = dtorOff := by omega
    simpa only [hs] using
      (ptsToUninit_coalesce_entails (addr1 := p) (addr2 := p + 16#64) (m := 16)
        (n := dtorOff - 16) rfl)
  ipm have hUOff consuming [hU16, hPre] by hpre
  ipm have hUEnd consuming [hUOff, hMid] by
    ptsToUninit_coalesce_entails (addr1 := p) (addr2 := p + BitVec.ofNat 64 dtorOff)
      (m := dtorOff) (n := dtorSize) rfl
  have hfull : (ptsToUninit p (dtorOff + dtorSize) ∗
      ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize))
        (nodeSize - (dtorOff + dtorSize))) ⊢ ptsToUninit p nodeSize := by
    have hs : (dtorOff + dtorSize) + (nodeSize - (dtorOff + dtorSize)) = nodeSize := by omega
    simpa only [hs] using
      (ptsToUninit_coalesce_entails (addr1 := p)
        (addr2 := p + BitVec.ofNat 64 (dtorOff + dtorSize))
        (m := dtorOff + dtorSize) (n := nodeSize - (dtorOff + dtorSize)) rfl)
  ipm have hAll consuming [hUEnd, hSuf] by hfull
  ipm goal exact hAll

/-- Resolve a `.call26` / `.jump26` target's `FnSpecAt` across an optional linker veneer
    (`pl.veneerAt atom.id off`). -/
theorem abiCallOk_callTarget_of_liveVeneer {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {r : RelocSite} {spec : CallSpec}
    (hadd : r.addend = 0)
    (hTarget : ctx ⊢ FnSpecAt onExit (pl.targetBase r.target) spec)
    (hVen : ∀ v, pl.veneerAt atom.id off = some v →
      ctx ⊢ ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)) :
    AbiCallOk onExit (pl.callTarget atom.id off r.target) ctx spec.toAbiSpec spec.sig.flavor := by
  cases hv : pl.veneerAt atom.id off with
  | none =>
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hv]
    exact abiCallOk_of_fnSpecAt hTarget
  | some v =>
    rw [LinkPlacement.callTarget_of_veneerAt_some _ _ _ _ _ hv]
    apply abiCallOk_of_fnSpecAt
    have hV := hVen v hv
    have hres : pl.resolveTarget r.target r.addend = pl.targetBase r.target := by
      simp [LinkPlacement.resolveTarget, hadd]
    rw [hres] at hV
    refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) ?_
    refine Entails.trans (sepConj_mono hV hTarget) ?_
    rw [sepConj_assoc]
    exact veneerLoaded_fnSpecAt

/-- Check `evalMoveWidePure` on `MOVZ W1, #nodeSize` produces `x1 := BitVec.ofNat 64 nodeSize`. -/
theorem evalPureInstr_movz_w1 (pc : BitVec 64) {nodeSize : Nat} (hlt : nodeSize < 65536)
    (rb : MachineRegs) :
    evalPureInstr? pc (.moveWide .W32 .MOVZ .x1 (BitVec.ofNat 16 nodeSize) 0) rb =
      some (pc + 4#64, { rb with x1 := BitVec.ofNat 64 nodeSize }) := by
  rw [evalPureInstr?_moveWide]
  simp only [evalMoveWidePure, MachineRegs.writeReg, MachineRegs.writeReg64]
  have h1 : BitVec.setWidth 64 (BitVec.ofNat 32 nodeSize) = BitVec.ofNat 64 nodeSize := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : nodeSize < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : nodeSize < 2 ^ 64)]
  have h2 : BitVec.setWidth 32 (BitVec.ofNat 16 nodeSize) = BitVec.ofNat 32 nodeSize := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : nodeSize < 2 ^ 32)]
  simp [MachineRegs.writeGpr, h2, h1]

/-- `checkRegSPAlignedPure rb .sp = true` from `rb.sp.toNat % 16 = 0`. -/
theorem checkRegSPAlignedPure_sp_of_mod16 {rb : MachineRegs} (h : rb.sp.toNat % 16 = 0) :
    checkRegSPAlignedPure rb .sp = true := by
  simp only [checkRegSPAlignedPure, MachineRegs.spAligned]
  have : (rb.sp &&& 15#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have h15 : rb.sp.toNat &&& 15 = rb.sp.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod rb.sp.toNat 4
    simp [h15, h]
  simp [this]

/-- Little-endian 64-bit read at offset 0 of two concatenated 64-bit words. -/
theorem word64OfBytesLE_leBytes64_append_lo (a b : BitVec 64) :
    Arm64.word64OfBytesLE (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 = a := by
  have heq : Arm64.word64OfBytesLE (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 =
      Arm64.word64OfBytesLE (Arm64.leBytes64 a) 0 := by
    simp only [Arm64.word64OfBytesLE, AsmCore.word64OfBytesLE]
    rw [word32OfBytesLE_append_left _ _ 4 (by simp [Arm64.leBytes64]),
        word32OfBytesLE_append_left _ _ 0 (by simp [Arm64.leBytes64])]
  rw [heq]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 a

/-- Little-endian 64-bit read at offset 8 of two concatenated 64-bit words. -/
theorem word64OfBytesLE_leBytes64_append_hi (a b : BitVec 64) :
    Arm64.word64OfBytesLE (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 8 = b := by
  have hlen : (Arm64.leBytes64 a).length = 8 := by simp [Arm64.leBytes64]
  have heq : Arm64.word64OfBytesLE (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 8 =
      Arm64.word64OfBytesLE (Arm64.leBytes64 b) 0 := by
    simp only [Arm64.word64OfBytesLE, AsmCore.word64OfBytesLE]
    rw [word32OfBytesLE_append_right _ _ (8 + 4) (by omega),
        word32OfBytesLE_append_right _ _ 8 (by omega), hlen]
  rw [heq]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 b

/-- Pure evaluation of `MOV Xrd, Xrm` (`ORR Xrd, XZR, Xrm, LSL #0`). -/
theorem evalPureInstr_mov64_reg (pc : BitVec 64) (rd rm : Arm64.Reg) (rb : MachineRegs) :
    evalPureInstr? pc (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) rb =
      some (pc + 4#64, rb.writeReg .W64 rd (rb.readReg64 rm)) := by
  simp [evalPureInstr?, evalLogicalShiftPure, evalLogicalPure, shiftVal, applyOptPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg]

/-- Pure evaluation of `CBZ Xrt, #off` when `rb.readReg64 rt = 0#64` (branch taken). -/
theorem evalPureInstr_cbz64_eq (pc off : BitVec 64) {rt : Arm64.Reg} {rb : MachineRegs}
    (h0 : rb.readReg64 rt = 0#64) :
    evalPureInstr? pc (.cbz .W64 false rt off) rb = some (pc + off, rb) := by
  rw [stepper_evalPureInstr?_cbz]
  simp [MachineRegs.readReg, h0]

/-- Pure evaluation of `CBZ Xrt, #off` when `rb.readReg64 rt ≠ 0#64` (fallthrough). -/
theorem evalPureInstr_cbz64_ne (pc off : BitVec 64) {rt : Arm64.Reg} {rb : MachineRegs}
    (hne : rb.readReg64 rt ≠ 0#64) :
    evalPureInstr? pc (.cbz .W64 false rt off) rb = some (pc + 4#64, rb) := by
  rw [stepper_evalPureInstr?_cbz]
  have hf : (rb.readReg64 rt == 0#64) = false := by
    cases h : (rb.readReg64 rt == 0#64)
    · rfl
    · exact absurd (eq_of_beq h) hne
  simp [MachineRegs.readReg, hf]

/-- Pure evaluation of `CBNZ Xrt, #off` when `rb.readReg64 rt = 0#64` (fallthrough). -/
theorem evalPureInstr_cbnz64_eq (pc off : BitVec 64) {rt : Arm64.Reg} {rb : MachineRegs}
    (h0 : rb.readReg64 rt = 0#64) :
    evalPureInstr? pc (.cbz .W64 true rt off) rb = some (pc + 4#64, rb) := by
  rw [stepper_evalPureInstr?_cbz]
  simp [MachineRegs.readReg, h0]

/-- Pure evaluation of `CBNZ Xrt, #off` when `rb.readReg64 rt ≠ 0#64` (branch taken). -/
theorem evalPureInstr_cbnz64_ne (pc off : BitVec 64) {rt : Arm64.Reg} {rb : MachineRegs}
    (hne : rb.readReg64 rt ≠ 0#64) :
    evalPureInstr? pc (.cbz .W64 true rt off) rb = some (pc + off, rb) := by
  rw [stepper_evalPureInstr?_cbz]
  have hf : (rb.readReg64 rt == 0#64) = false := by
    cases h : (rb.readReg64 rt == 0#64)
    · rfl
    · exact absurd (eq_of_beq h) hne
  simp [MachineRegs.readReg, hf]

/-- Pure evaluation of `RET` (`ret x30`). -/
theorem evalPureInstr_ret_x30 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureInstr? pc (.ret .x30) rb = some (rb.x30, rb) := by
  rw [evalPureInstr?_ret]; rfl

/-- Pure evaluation of `MOV X29, SP` (`add x29, sp, #0`). -/
theorem evalPureInstr_mov_x29_sp (pc : BitVec 64) (rb : MachineRegs) :
    evalPureInstr? pc (.addSubImm .W64 .ADD .x29 .sp 0#12 false) rb =
      some (pc + 4#64, { rb with x29 := rb.sp }) := by
  change some (pc + 4#64, { rb with x29 := rb.sp + 0#64 }) = _
  rw [BitVec.add_zero]

/-- `evalMemReadAddr?` for `LDP Xt1, Xt2, [Xrn, #off]` (offset mode). -/
theorem evalMemReadAddr?_ldp64_offset (pc : BitVec 64) (rt1 rt2 rn : Arm64.Reg)
    (off : BitVec 64) (rb : MachineRegs) :
    evalMemReadAddr? pc (.ldp .W64 false rt1 rt2 (.Offset rn off)) rb =
      some (rb.readReg64 rn + off, 16) := rfl

/-- `evalMemReadAddr?` for `LDP Xt1, Xt2, [Xrn], #off` (post-index mode). -/
theorem evalMemReadAddr?_ldp64_post (pc : BitVec 64) (rt1 rt2 rn : Arm64.Reg)
    (off : BitVec 64) (rb : MachineRegs) :
    evalMemReadAddr? pc (.ldp .W64 false rt1 rt2 (.PostIndex rn off)) rb =
      some (rb.readReg64 rn, 16) := rfl

/-- `evalMemReadFinish?` for `LDP Xt1, Xt2, [Xrn, #off]` on `leBytes64 v1 ++ leBytes64 v2`. -/
theorem evalMemReadFinish?_ldp64_offset (pc : BitVec 64) (rt1 rt2 rn : Arm64.Reg)
    (off v1 v2 : BitVec 64) (rb : MachineRegs) :
    evalMemReadFinish? pc (.ldp .W64 false rt1 rt2 (.Offset rn off)) rb
        (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) =
      some (pc + 4#64, (rb.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2) := by
  change some (pc + 4#64,
    (rb.writeReg .W64 rt1 (Arm64.word64OfBytesLE (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) 0)).writeReg
      .W64 rt2 (Arm64.word64OfBytesLE (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) 8)) = _
  rw [word64OfBytesLE_leBytes64_append_lo, word64OfBytesLE_leBytes64_append_hi]

/-- `evalMemReadFinish?` for `LDP Xt1, Xt2, [SP], #off` on `leBytes64 v1 ++ leBytes64 v2`. -/
theorem evalMemReadFinish?_ldp64_post_sp (pc : BitVec 64) (rt1 rt2 : Arm64.Reg)
    (off v1 v2 : BitVec 64) (rb : MachineRegs) :
    evalMemReadFinish? pc (.ldp .W64 false rt1 rt2 (.PostIndex .sp off)) rb
        (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) =
      some (pc + 4#64,
        (({ rb with sp := rb.sp + off }).writeReg .W64 rt1 v1).writeReg .W64 rt2 v2) := by
  change some (pc + 4#64,
    (({ rb with sp := rb.sp + off }).writeReg .W64 rt1
      (Arm64.word64OfBytesLE (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) 0)).writeReg
      .W64 rt2 (Arm64.word64OfBytesLE (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) 8)) = _
  rw [word64OfBytesLE_leBytes64_append_lo, word64OfBytesLE_leBytes64_append_hi]

/-- `evalMemWrite?` for `STP Xt1, Xt2, [SP, #off]!` (pre-index). -/
theorem evalMemWrite?_stp64_pre_sp (pc : BitVec 64) (rt1 rt2 : Arm64.Reg)
    (off : BitVec 64) (rb : MachineRegs) :
    evalMemWrite? pc (.stp .W64 rt1 rt2 (.PreIndex .sp off)) rb =
      some (rb.sp + off, Arm64.leBytes64 (rb.readReg64 rt1) ++ Arm64.leBytes64 (rb.readReg64 rt2),
        pc + 4#64, { rb with sp := rb.sp + off }) := by
  simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
    MachineRegs.readReg64, MachineRegs.writeReg64]

/-- `evalMemWrite?` for `STP Xt1, Xt2, [SP, #off]` (offset). -/
theorem evalMemWrite?_stp64_offset_sp (pc : BitVec 64) (rt1 rt2 : Arm64.Reg)
    (off : BitVec 64) (rb : MachineRegs) :
    evalMemWrite? pc (.stp .W64 rt1 rt2 (.Offset .sp off)) rb =
      some (rb.sp + off, Arm64.leBytes64 (rb.readReg64 rt1) ++ Arm64.leBytes64 (rb.readReg64 rt2),
        pc + 4#64, rb) := by
  simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
    MachineRegs.readReg64]

/-- `evalMemReadAddr?` for `LDR Xrt, [Xrn, #off]` (offset). -/
theorem evalMemReadAddr?_ldr64_offset (pc : BitVec 64) (rt rn : Arm64.Reg)
    (off : BitVec 64) (rb : MachineRegs) :
    evalMemReadAddr? pc (.ldr .W64 .X64 false rt (.Offset rn off)) rb =
      some (rb.readReg64 rn + off, 8) := by
  simp [evalMemReadAddr?_ldr, evalAddrModePure]

/-- `evalMemReadFinish?` for `LDR Xrt, [Xrn, #off]` on `leBytes64 v`. -/
theorem evalMemReadFinish?_ldr64_offset (pc : BitVec 64) (rt rn : Arm64.Reg)
    (off v : BitVec 64) (rb : MachineRegs) :
    evalMemReadFinish? pc (.ldr .W64 .X64 false rt (.Offset rn off)) rb (Arm64.leBytes64 v) =
      some (pc + 4#64, rb.writeReg .W64 rt v) := by
  simp [evalMemReadFinish?_ldr, evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure,
    word64OfBytesLE_leBytes64]

/-- `evalMemReadAddr?` for `LDR Xrt, [Xrn], #off` (post-index). -/
theorem evalMemReadAddr?_ldr64_post (pc : BitVec 64) (rt rn : Arm64.Reg)
    (off : BitVec 64) (rb : MachineRegs) :
    evalMemReadAddr? pc (.ldr .W64 .X64 false rt (.PostIndex rn off)) rb =
      some (rb.readReg64 rn, 8) := by
  simp [evalMemReadAddr?_ldr, evalAddrModePure]

/-- `evalMemReadFinish?` for `LDR Xrt, [Xrn], #off` on `leBytes64 v`. -/
theorem evalMemReadFinish?_ldr64_post (pc : BitVec 64) (rt rn : Arm64.Reg)
    (off v : BitVec 64) (rb : MachineRegs) :
    evalMemReadFinish? pc (.ldr .W64 .X64 false rt (.PostIndex rn off)) rb (Arm64.leBytes64 v) =
      some (pc + 4#64, (rb.writeReg64 rn (rb.readReg64 rn + off)).writeReg .W64 rt v) := by
  simp [evalMemReadFinish?_ldr, evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure,
    word64OfBytesLE_leBytes64]

/-- `evalMemWrite?` for `STR Xrt, [Xrn, #off]` (offset). -/
theorem evalMemWrite?_str64_offset (pc : BitVec 64) (rt rn : Arm64.Reg)
    (off : BitVec 64) (rb : MachineRegs) :
    evalMemWrite? pc (.str .X64 rt (.Offset rn off)) rb =
      some (rb.readReg64 rn + off, Arm64.leBytes64 (rb.readReg64 rt), pc + 4#64, rb) := by
  simp [evalMemWrite?_str, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure]

/-- Convert a 16-byte initialized pair `ptsTo addr .full (leBytes64 a ++ leBytes64 b)` into
    `ptsToUninit addr 16` via `|==>`. -/
theorem ptsTo_pair_to_uninit16 (addr a b : BitVec 64) :
    ptsTo addr .full (Arm64.leBytes64 a ++ Arm64.leBytes64 b) ⊢ |==> ptsToUninit addr 16 := by
  have hlen : (Arm64.leBytes64 a ++ Arm64.leBytes64 b).length = 16 := by simp [Arm64.leBytes64]
  simpa only [hlen] using
    (ptsTo_uninit_of_full addr (Arm64.leBytes64 a ++ Arm64.leBytes64 b))

/-- Merge `StackBelow (sp0 - frameSz) (cap - frameSz) ∗ ptsToUninit (sp0 - frameSz) frameSz`
    back into `StackBelow sp0 cap`. -/
theorem stackBelow_remerge {sp0 : BitVec 64} {frameSz cap : Nat}
    (hle : frameSz ≤ cap) (hf : frameSz ≤ sp0.toNat) :
    (StackBelow (sp0 - BitVec.ofNat 64 frameSz) (cap - frameSz) ∗
      ptsToUninit (sp0 - BitVec.ofNat 64 frameSz) frameSz) ⊢ StackBelow sp0 cap := by
  have hsum : (cap - frameSz) + frameSz = cap := by omega
  have heq := stackBelow_free_uninit (sp := sp0) (rem := cap - frameSz) (frame := frameSz) hf
  rw [hsum] at heq
  exact Entails.of_eq heq

/-- Split `StackBelow sp0 cap` (`32 ≤ cap`) into `⌜32 ≤ sp0.toNat⌝`, remaining stack,
    plus 16B and 16B slots. -/
theorem stackBelow_split32_16_16 {sp0 : BitVec 64} {cap : Nat} (hle : 32 ≤ cap) :
    StackBelow sp0 cap ⊢
      ⌜32 ≤ sp0.toNat⌝ ∗
      StackBelow (sp0 - 32#64) (cap - 32) ∗
      ptsToUninit (sp0 - 32#64) 16 ∗
      ptsToUninit (sp0 - 16#64) 16 := by
  ipm enter as hS
  ipm have [pure hf, hRem, h32] consuming hS by
    stackBelow_alloc (sp := sp0) (cap := cap) (frame := 32) hle
  ipm have [h16a, h16b] consuming h32 by
    spatial_ptsToUninit_carve_prefix (baseL := sp0 - 32#64) (addrR := sp0 - 32#64)
      (sufAddr := sp0 - 16#64) (capL := 32) (len := 16) (remCap := 16)
      rfl (by bv_omega) (by omega) rfl
  ipm frame!

/-- Split `StackBelow sp0 cap` (`32 ≤ cap`) into `⌜32 ≤ sp0.toNat⌝`, remaining stack,
    plus 16B, 8B, and 8B slots. -/
theorem stackBelow_split32_16_8_8 {sp0 : BitVec 64} {cap : Nat} (hle : 32 ≤ cap) :
    StackBelow sp0 cap ⊢
      ⌜32 ≤ sp0.toNat⌝ ∗
      StackBelow (sp0 - 32#64) (cap - 32) ∗
      ptsToUninit (sp0 - 32#64) 16 ∗
      ptsToUninit (sp0 - 16#64) 8 ∗
      ptsToUninit (sp0 - 8#64) 8 := by
  ipm enter as hS
  ipm have [pure hf, hRem, h16a, h16b] consuming hS by stackBelow_split32_16_16 hle
  ipm have [h8a, h8b] consuming h16b by
    spatial_ptsToUninit_carve_prefix (baseL := sp0 - 16#64) (addrR := sp0 - 16#64)
      (sufAddr := sp0 - 8#64) (capL := 16) (len := 8) (remCap := 8)
      rfl (by bv_omega) (by omega) rfl
  ipm frame!

/-- Split `StackBelow sp0 cap` (`48 ≤ cap`) into `⌜48 ≤ sp0.toNat⌝`, remaining stack,
    plus 16B, 8B, 8B, and 16B slots. -/
theorem stackBelow_split48_16_8_8_16 {sp0 : BitVec 64} {cap : Nat} (hle : 48 ≤ cap) :
    StackBelow sp0 cap ⊢
      ⌜48 ≤ sp0.toNat⌝ ∗
      StackBelow (sp0 - 48#64) (cap - 48) ∗
      ptsToUninit (sp0 - 48#64) 16 ∗
      ptsToUninit (sp0 - 32#64) 8 ∗
      ptsToUninit (sp0 - 24#64) 8 ∗
      ptsToUninit (sp0 - 16#64) 16 := by
  ipm enter as hS
  ipm have [pure hf, hRem, h48] consuming hS by
    stackBelow_alloc (sp := sp0) (cap := cap) (frame := 48) hle
  ipm have [h16a, h32] consuming h48 by
    spatial_ptsToUninit_carve_prefix (baseL := sp0 - 48#64) (addrR := sp0 - 48#64)
      (sufAddr := sp0 - 32#64) (capL := 48) (len := 16) (remCap := 32)
      rfl (by bv_omega) (by omega) rfl
  ipm have [h8a, h24] consuming h32 by
    spatial_ptsToUninit_carve_prefix (baseL := sp0 - 32#64) (addrR := sp0 - 32#64)
      (sufAddr := sp0 - 24#64) (capL := 32) (len := 8) (remCap := 24)
      rfl (by bv_omega) (by omega) rfl
  ipm have [h8b, h16b] consuming h24 by
    spatial_ptsToUninit_carve_prefix (baseL := sp0 - 24#64) (addrR := sp0 - 24#64)
      (sufAddr := sp0 - 16#64) (capL := 24) (len := 8) (remCap := 16)
      rfl (by bv_omega) (by omega) rfl
  ipm frame!

end

/-! ## 4. Canonical Proof: POD `__deallocate_node_list` (`52` B, `13` insns) -/

private theorem deallocPod_align (nodeSize : Nat) :
    Nat.max (hashTableDeallocNodeListPodCanonAtom nodeSize).align 4 % 4 = 0 := by
  simp [hashTableDeallocNodeListPodCanonAtom]

private theorem deallocPod_id (nodeSize : Nat) :
    (hashTableDeallocNodeListPodCanonAtom nodeSize).id = canonHashTableDeallocNodeListPodId := rfl

private theorem deallocPod_word_prefix (nodeSize off : Nat) (h : off + 4 ≤ 24) :
    Arm64.word32OfBytesLE (hashTableDeallocNodeListPodCanonAtom nodeSize).bytes off =
      Arm64.word32OfBytesLE hashTableDeallocNodeListPodPrefixBytes off := by
  unfold hashTableDeallocNodeListPodCanonAtom
  simp only [List.append_assoc]
  exact word32OfBytesLE_append_left hashTableDeallocNodeListPodPrefixBytes _ off
    (by simp [hashTableDeallocNodeListPodPrefixBytes]; omega)

private theorem deallocPod_word_mov (nodeSize : Nat) :
    Arm64.word32OfBytesLE (hashTableDeallocNodeListPodCanonAtom nodeSize).bytes 0x18 =
      hashTableMovW1Word nodeSize := by
  unfold hashTableDeallocNodeListPodCanonAtom
  rw [List.append_assoc, word32OfBytesLE_append_right _ _ 0x18
    (by simp [hashTableDeallocNodeListPodPrefixBytes])]
  simp only [hashTableDeallocNodeListPodPrefixBytes, List.length_cons, List.length_nil]
  exact word32OfBytesLE_leBytes32_append _ _

private theorem deallocPod_word_suffix (nodeSize off : Nat) (h : 0x1c ≤ off) :
    Arm64.word32OfBytesLE (hashTableDeallocNodeListPodCanonAtom nodeSize).bytes off =
      Arm64.word32OfBytesLE hashTableDeallocNodeListPodSuffixBytes (off - 0x1c) := by
  unfold hashTableDeallocNodeListPodCanonAtom
  have hlen : (hashTableDeallocNodeListPodPrefixBytes ++
      Arm64.leBytes32 (hashTableMovW1Word nodeSize)).length = 0x1c := by
    simp [hashTableDeallocNodeListPodPrefixBytes, Arm64.leBytes32]
  rw [word32OfBytesLE_append_right _ _ off (by omega), hlen]

/-- Single-iteration step (`+0x14..+0x24`) of POD `__deallocate_node_list`. -/
private theorem deallocPod_iter_canon {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {nodeSize deleteStack : Nat} (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDeallocNodeListPodCanonAtom nodeSize) pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListPodLiveVeneersLoaded
      (hashTableDeallocNodeListPodCanonAtom nodeSize) pl)
    (hDel : ∀ (p : BitVec 64) (k : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k) (allocState (k + 1)) p nodeSize deleteStack))
    {rb0 rb : MachineRegs} {cap : Nat} {n0 : CxxHashEntry α} {nextPtr : BitVec 64} {k : Nat}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 32 + deleteStack ≤ cap)
    (hne0 : n0.ptr ≠ 0#64) (hx0 : rb.x0 = n0.ptr) (hsp : rb.sp = rb0.sp - 32#64)
    (hcont : ∀ rb1 : MachineRegs,
      CalleeSavedPreserved { rb with x19 := nextPtr, x1 := BitVec.ofNat 64 nodeSize } rb1 →
      Reaches onExit
        (if nextPtr = 0#64 then pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x28
         else pl.atomAddr canonHashTableDeallocNodeListPodId + 0x14#64)
        (ctx ∗ regsOwn { rb1 with x0 := nextPtr } ∗
          StackBelow (rb0.sp - 32#64) (cap - 32) ∗
          allocState (k + 1) ∗ Frame)
        post) :
    Reaches onExit (pl.atomAddr canonHashTableDeallocNodeListPodId + 0x14#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 32#64) (cap - 32) ∗
        ptsToU64 n0.ptr .full nextPtr ∗
        ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
        pay n0.ptr n0.val ∗
        allocState k ∗ Frame)
      post := by
  -- +0x14: ldr x19, [x0]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ctx ∗ regsOwn rb ∗ ptsTo n0.ptr .full (leBytes64 nextPtr) ∗
      (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗ pay n0.ptr n0.val ∗ allocState k ∗ Frame)) ?_
  refine step_atom_memRead_noReloc hCode
    (off := 0x14) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
    (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
    (inst := .ldr .W64 .X64 false .x19 (.Offset .x0 0#64))
    (by rw [deallocPod_word_prefix nodeSize 0x14 (by omega)]; decide)
    rfl
    (width := 8)
    (by rw [evalMemReadAddr?_ldr64_offset]; change some (rb.x0 + 0#64, 8) = _; rw [hx0, BitVec.add_zero])
    (by simp [leBytes64])
    (rb' := { rb with x19 := nextPtr })
    (by rw [evalMemReadFinish?_ldr64_offset]; rfl)
    ?_
  -- +0x18: mov w1, #nodeSize
  have hpc18 : (pl.atomAddr canonHashTableDeallocNodeListPodId + 0x14#64) + 4#64 =
      pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x18 := by bv_omega
  rw [deallocPod_id, hpc18]
  refine step_atom_pure_noReloc hCode
    (off := 0x18) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
    (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
    (by rw [deallocPod_word_mov]; exact decode_hashTableMovW1Word hlt)
    (evalPureInstr_movz_w1 _ hlt _)
    ?_
  -- +0x1c: bl _ZdlPvm
  have hpc1c : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x18) + 4#64 =
      pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x1c := by bv_omega
  rw [deallocPod_id, hpc1c]
  let delSpec := hashDeleteSizedCallSpec nodeBlock (allocState k) (allocState (k + 1))
    n0.ptr nodeSize deleteStack
  let rbDel : MachineRegs := { rb with x19 := nextPtr, x1 := BitVec.ofNat 64 nodeSize }
  refine Reaches.bupd_left (Q :=
    ctx ∗ regsOwn rbDel ∗ StackBelow (rb0.sp - 32#64) (cap - 32) ∗
      delSpec.toAbiSpec.pre rbDel ∗ Frame) ?_ ?_
  · ipm enter as [hC, hR, hN0, hS, hN8, hPay, hAlloc, hF]
    ipm update [hTail, hBlk] consuming hPay by hpay n0.ptr n0.val hne0
    ipm update hU consuming [hN0, hN8, hTail] by
      hashNodePod_to_uninit (p := n0.ptr) (next := nextPtr) (hash := n0.hash) hge
    ipm update intro
    dsimp only [delSpec]
    rw [hashDeleteSizedCallSpec, callSpec_fn2_void_pre]
    simp only [rbDel, hx0]
    ipm frame!
  have hsp32 : (rb0.sp - 32#64).toNat % 16 = 0 := by bv_omega
  let rDel : RelocSite :=
    { offset := 0x1c, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
  have hDelCall : AbiCallOk onExit
      (pl.callTarget canonHashTableDeallocNodeListPodId 0x1c rDel.target) ctx
      delSpec.toAbiSpec delSpec.sig.flavor :=
    abiCallOk_callTarget_of_liveVeneer (r := rDel) rfl (hDel n0.ptr k)
      (fun v hv => Entails.trans hVenLive (HashTableDeallocNodeListPodLiveVeneersLoaded.get
        (by simp [hashTableDeallocNodeListPodCanonAtom, rDel]) (Or.inl rfl) rfl hv))
  have hSpCur : rbDel.sp = rb0.sp - 32#64 := hsp
  rw [← hSpCur]
  refine step_atom_call26_frameX30 delSpec.toAbiSpec_frameX30 hCode
    (off := 0x1c) (r := rDel)
    (by dsimp only [hashTableDeallocNodeListPodCanonAtom, rDel]; decide)
    rfl rfl rfl
    (by rw [deallocPod_word_suffix nodeSize 0x1c (by omega)]; decide)
    (deallocPod_align nodeSize)
    (by rw [hSpCur]; exact hsp32)
    (by dsimp only [delSpec, CallSpec.toAbiSpec, hashDeleteSizedCallSpec, CallSpec.fn2_void,
          CallSig.c]; omega)
    hDelCall
    (fun rb1 hcs1 => ?_)
  -- +0x20: mov x0, x19
  have hpc20 : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x1c) + 4#64 =
      pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x20 := by bv_omega
  rw [deallocPod_id, hpc20]
  have h19_eq : rb1.x19 = nextPtr := hcs1.x19_eq
  refine step_atom_pure_noReloc hCode
    (off := 0x20) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
    (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
    (inst := .logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0)
    (by rw [deallocPod_word_suffix nodeSize 0x20 (by omega)]; decide)
    (rb' := { rb1 with x0 := nextPtr })
    (by rw [evalPureInstr_mov64_reg]; change some (_, { rb1 with x0 := rb1.x19 }) = _; rw [h19_eq])
    ?_
  -- +0x24: cbnz x19, #-16
  have hpc24 : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x20) + 4#64 =
      pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x24 := by bv_omega
  rw [deallocPod_id, hpc24]
  by_cases hNext0 : nextPtr = 0#64
  · refine step_atom_pure_noReloc hCode
      (off := 0x24) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .cbz .W64 true .x19 (-16#64))
      (by rw [deallocPod_word_suffix nodeSize 0x24 (by omega)]; decide)
      (evalPureInstr_cbnz64_eq _ _ (show rb1.x19 = 0#64 by rw [h19_eq, hNext0]))
      ?_
    have hpc28 : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x24) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x28 := by bv_omega
    rw [deallocPod_id, hpc28]
    have hc := hcont rb1 hcs1
    simp only [hNext0, ↓reduceIte] at hc
    exact Reaches.mono_pre
      (by dsimp only [delSpec]; rw [hashDeleteSizedCallSpec, callSpec_fn2_void_post, hSpCur, hNext0]; sep_perm) hc
  · refine step_atom_pure_noReloc hCode
      (off := 0x24) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .cbz .W64 true .x19 (-16#64))
      (by rw [deallocPod_word_suffix nodeSize 0x24 (by omega)]; decide)
      (evalPureInstr_cbnz64_ne _ _ (show rb1.x19 ≠ 0#64 by rw [h19_eq]; exact hNext0))
      ?_
    have hpcBack : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x24) + (-16#64) =
        pl.atomAddr canonHashTableDeallocNodeListPodId + 0x14#64 := by bv_omega
    rw [deallocPod_id, hpcBack]
    have hc := hcont rb1 hcs1
    simp only [hNext0, ↓reduceIte] at hc
    exact Reaches.mono_pre
      (by dsimp only [delSpec]; rw [hashDeleteSizedCallSpec, callSpec_fn2_void_post, hSpCur]; sep_perm) hc

private theorem deallocPod_loop_canon {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {nodeSize deleteStack : Nat} (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDeallocNodeListPodCanonAtom nodeSize) pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListPodLiveVeneersLoaded
      (hashTableDeallocNodeListPodCanonAtom nodeSize) pl)
    (hDel : ∀ (p : BitVec 64) (k : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k) (allocState (k + 1)) p nodeSize deleteStack))
    (rb0 : MachineRegs) (cap : Nat) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 32 + deleteStack ≤ cap) (hf32 : 32 ≤ rb0.sp.toNat) :
    ∀ (ns : List (CxxHashEntry α)) (n0 : CxxHashEntry α) (k : Nat) (rb : MachineRegs)
      (R : SepProp),
      rb.x0 = n0.ptr →
      rb.sp = rb0.sp - 32#64 →
      rb.x29 = rb0.sp - 32#64 →
      CalleeSavedPreserved rb0 { rb with sp := rb0.sp, x19 := rb0.x19, x29 := rb0.x29 } →
      Reaches onExit (pl.atomAddr canonHashTableDeallocNodeListPodId + 0x14#64)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - 32#64) (cap - 32) ∗
          ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗
          ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
          ptsToU64 (rb0.sp - 16#64) .full rb0.x19 ∗
          ptsToUninit (rb0.sp - 8#64) 8 ∗
          HashNodeListAt pay n0.ptr (n0 :: ns) ∗
          allocState k ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp cap ∗ allocState (k + (n0 :: ns).length) ∗ R) := by
  intro ns
  induction ns with
  | nil =>
    intro n0 k rb R hx0 hsp hx29 hcs
    simp only [hashNodeListAt_cons, hashHeadPtr_nil]
    refine Reaches.mono_pre (P' := ⌜n0.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 n0.ptr .full 0#64 ∗ ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
       pay n0.ptr n0.val ∗ allocState k ∗
       (ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
        ptsToU64 (rb0.sp - 16#64) .full rb0.x19 ∗ ptsToUninit (rb0.sp - 8#64) 8 ∗ R)))
      (by
        ipm enter as [hC, hR, hSb, h29, h30, h19, hPad, [pure hP, hN0, hN8, hPay, pure _], hAl, hRest]
        rcases hP with ⟨_, hne⟩
        ipm frame!) ?_
    refine Reaches.pure_left fun hne => ?_
    refine deallocPod_iter_canon hge hlt pay nodeBlock allocState hpay hCode hVenLive hDel
      hsp0 hcap hne hx0 hsp fun rb1 hcs1 => ?_
    simp only [↓reduceIte]
    have hsp32 : (rb0.sp - 32#64).toNat % 16 = 0 := by bv_omega
    have hsp1_eq : rb1.sp = rb0.sp - 32#64 := by rw [hcs1.sp_eq]; exact hsp
    -- +0x28: ldr x19, [sp, #16]
    have haddr16 : rb1.sp + 16#64 = rb0.sp - 16#64 := by rw [hsp1_eq]; bv_omega
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ctx ∗ regsOwn { rb1 with x0 := 0#64 } ∗ ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x19) ∗
        (StackBelow (rb0.sp - 32#64) (cap - 32) ∗ allocState (k + 1) ∗
         ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
         ptsToUninit (rb0.sp - 8#64) 8 ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x28) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .ldr .W64 .X64 false .x19 (.Offset .sp 16#64))
      (by rw [deallocPod_word_suffix nodeSize 0x28 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp1_eq] using hsp32))
      (width := 8)
      (by rw [evalMemReadAddr?_ldr64_offset]; simp [MachineRegs.readReg64, haddr16])
      (by simp [leBytes64])
      (rb' := { rb1 with x0 := 0#64, x19 := rb0.x19 })
      (by rw [evalMemReadFinish?_ldr64_offset]; rfl)
      ?_
    -- +0x2c: ldp x29, x30, [sp], #32
    have hpc2c : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x28) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x2c := by bv_omega
    rw [deallocPod_id, hpc2c]
    have hspBack : rb1.sp + 32#64 = rb0.sp := by rw [hsp1_eq]; bv_omega
    have hPair2930 : (ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗
        ptsToU64 (rb0.sp - 24#64) .full rb0.x30) =
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) := by
      have h24 : (rb0.sp - 32#64) + 8#64 = rb0.sp - 24#64 := by bv_omega
      rw [← h24]; exact (ptsToU64_pair_eq (rb0.sp - 32#64) .full rb0.x29 rb0.x30).symm
    refine Reaches.mono_pre (by
      rw [← hPair2930]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb1 with x0 := 0#64, x19 := rb0.x19 } ∗
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        (StackBelow (rb0.sp - 32#64) (cap - 32) ∗ allocState (k + 1) ∗
         ptsToU64 (rb0.sp - 16#64) .full rb0.x19 ∗ ptsToUninit (rb0.sp - 8#64) 8 ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x2c) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .ldp .W64 false .x29 .x30 (.PostIndex .sp 32#64))
      (by rw [deallocPod_word_suffix nodeSize 0x2c (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp1_eq] using hsp32))
      (width := 16)
      (by rw [evalMemReadAddr?_ldp64_post]; simp [MachineRegs.readReg64, hsp1_eq])
      (by simp [leBytes64])
      (rb' := { rb1 with x0 := 0#64, x19 := rb0.x19, sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 })
      (by rw [evalMemReadFinish?_ldp64_post_sp, hspBack]; rfl)
      ?_
    -- +0x30: ret
    have hpc30 : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x2c) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x30 := by bv_omega
    rw [deallocPod_id, hpc30]
    refine step_atom_pure_noReloc hCode
      (off := 0x30) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .ret .x30)
      (by rw [deallocPod_word_suffix nodeSize 0x30 (by omega)]; decide)
      (evalPureInstr_ret_x30 _ _)
      ?_
    let rbEnd : MachineRegs :=
      { rb1 with x0 := 0#64, x19 := rb0.x19, sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 }
    refine Reaches.bupd_left (Q :=
      ctx ∗ regsOwn rbEnd ∗ StackBelow rb0.sp cap ∗ allocState (k + 1) ∗ R) ?_ ?_
    · ipm enter as [hC, hR, hPair, hSb, hAl, h19, hPad, hRest]
      ipm update hU16 consuming hPair by ptsTo_pair_to_uninit16 (rb0.sp - 32#64) rb0.x29 rb0.x30
      ipm update hU8 consuming h19 by AtomSep.ptsToU64_to_uninit (rb0.sp - 16#64) rb0.x19
      ipm update intro
      ipm have hU24 consuming [hU16, hU8] by
        ptsToUninit_coalesce_entails (addr1 := rb0.sp - 32#64) (addr2 := rb0.sp - 16#64)
          (m := 16) (n := 8) (by bv_omega)
      ipm have hU32 consuming [hU24, hPad] by
        (show (ptsToUninit (rb0.sp - 32#64) 24 ∗ ptsToUninit (rb0.sp - 8#64) 8) ⊢
            ptsToUninit (rb0.sp - 32#64) 32 from
          ptsToUninit_coalesce_entails (addr1 := rb0.sp - 32#64) (addr2 := rb0.sp - 8#64)
            (m := 24) (n := 8) (by bv_omega))
      ipm have hStk consuming [hSb, hU32] by
        stackBelow_remerge (cap := cap) (frameSz := 32) (by omega) hf32
      ipm frame!
    · refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb0.x30 _)
      ipm enter as [_, hR, hStk, hAl, hRest]
      ipm goal split; · ipm goal pure; rfl
      ipm goal exists rbEnd
      ipm goal split
      · ipm goal pure
        exact {
          x19_eq := rfl, x20_eq := hcs1.x20_eq.trans hcs.x20_eq,
          x21_eq := hcs1.x21_eq.trans hcs.x21_eq,
          x22_eq := hcs1.x22_eq.trans hcs.x22_eq,
          x23_eq := hcs1.x23_eq.trans hcs.x23_eq,
          x24_eq := hcs1.x24_eq.trans hcs.x24_eq,
          x25_eq := hcs1.x25_eq.trans hcs.x25_eq,
          x26_eq := hcs1.x26_eq.trans hcs.x26_eq,
          x27_eq := hcs1.x27_eq.trans hcs.x27_eq,
          x28_eq := hcs1.x28_eq.trans hcs.x28_eq,
          x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcs1.d8_eq.trans hcs.d8_eq,
          d9_eq := hcs1.d9_eq.trans hcs.d9_eq,
          d10_eq := hcs1.d10_eq.trans hcs.d10_eq,
          d11_eq := hcs1.d11_eq.trans hcs.d11_eq,
          d12_eq := hcs1.d12_eq.trans hcs.d12_eq,
          d13_eq := hcs1.d13_eq.trans hcs.d13_eq,
          d14_eq := hcs1.d14_eq.trans hcs.d14_eq,
          d15_eq := hcs1.d15_eq.trans hcs.d15_eq
        }
      · ipm frame!
  | cons n1 rest ih =>
    intro n0 k rb R hx0 hsp hx29 hcs
    simp only [hashNodeListAt_cons, hashHeadPtr_cons]
    refine Reaches.mono_pre (P' := ⌜n0.ptr ≠ 0#64 ∧ n1.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 n0.ptr .full n1.ptr ∗ ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
       pay n0.ptr n0.val ∗ allocState k ∗
       (ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
        ptsToU64 (rb0.sp - 16#64) .full rb0.x19 ∗ ptsToUninit (rb0.sp - 8#64) 8 ∗
        HashNodeListAt pay n1.ptr (n1 :: rest) ∗ R)))
      (by
        ipm enter as [hC, hR, hSb, h29, h30, h19, hPad,
          [pure hP0, hN0, hN8, hPay, [pure hP1, hT1, hT2, hT3, hT4]], hAl, hRest]
        rcases hP0 with ⟨_, hne0⟩
        rcases hP1 with ⟨_, hne1⟩
        simp only [hashNodeListAt_cons]
        ipm frame!) ?_
    refine Reaches.pure_left fun ⟨hne0, hne1⟩ => ?_
    refine deallocPod_iter_canon hge hlt pay nodeBlock allocState hpay hCode hVenLive hDel
      hsp0 hcap hne0 hx0 hsp fun rb1 hcs1 => ?_
    simp only [hne1, ↓reduceIte]
    have hRec := ih n1 (k + 1) { rb1 with x0 := n1.ptr } R rfl
      (by rw [hcs1.sp_eq]; exact hsp)
      (by rw [hcs1.x29_eq]; exact hx29)
      { x19_eq := rfl,
        x20_eq := hcs1.x20_eq.trans hcs.x20_eq,
        x21_eq := hcs1.x21_eq.trans hcs.x21_eq,
        x22_eq := hcs1.x22_eq.trans hcs.x22_eq,
        x23_eq := hcs1.x23_eq.trans hcs.x23_eq,
        x24_eq := hcs1.x24_eq.trans hcs.x24_eq,
        x25_eq := hcs1.x25_eq.trans hcs.x25_eq,
        x26_eq := hcs1.x26_eq.trans hcs.x26_eq,
        x27_eq := hcs1.x27_eq.trans hcs.x27_eq,
        x28_eq := hcs1.x28_eq.trans hcs.x28_eq,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs1.d8_eq.trans hcs.d8_eq,
        d9_eq := hcs1.d9_eq.trans hcs.d9_eq,
        d10_eq := hcs1.d10_eq.trans hcs.d10_eq,
        d11_eq := hcs1.d11_eq.trans hcs.d11_eq,
        d12_eq := hcs1.d12_eq.trans hcs.d12_eq,
        d13_eq := hcs1.d13_eq.trans hcs.d13_eq,
        d14_eq := hcs1.d14_eq.trans hcs.d14_eq,
        d15_eq := hcs1.d15_eq.trans hcs.d15_eq }
    have hlenEq : k + 1 + (n1 :: rest).length = k + (n0 :: n1 :: rest).length := by
      simp only [List.length_cons]; omega
    rw [hlenEq] at hRec
    exact Reaches.mono_pre (by sep_perm) hRec

private theorem deallocPod_canon_abiCallOk {α : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {nodeSize deleteStack : Nat} (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (ns : List (CxxHashEntry α)) (k : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDeallocNodeListPodCanonAtom nodeSize) pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListPodLiveVeneersLoaded
      (hashTableDeallocNodeListPodCanonAtom nodeSize) pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1)) p nodeSize deleteStack)) :
    AbiCallOk onExit (pl.atomAddr canonHashTableDeallocNodeListPodId) ctx
      (hashTableDeallocNodeListPodSpec pay allocState ns k deleteStack) .sysv := by
  intro rb0 cap hsp0 hcap
  rw [hashTableDeallocNodeListPodSpec, hashTableDeallocNodeListPodCallSpec, callSpec_fn2_void_pre]
  simp only [
    callSpec_fn2_void_post]
  have hcap' : 32 + deleteStack ≤ cap := hcap
  have hpc0 : pl.atomAddr canonHashTableDeallocNodeListPodId =
      pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0 := by bv_omega
  rw [hpc0]
  cases ns with
  | nil =>
    simp only [hashNodeListAt_nil, List.length_nil, Nat.add_zero]
    refine Reaches.mono_pre (P' := ⌜rb0.x1 = 0#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ allocState k)) (by sep_perm) ?_
    refine Reaches.pure_left fun hx1 => ?_
    -- +0x00: cbz x1, #48 -> +0x30
    refine step_atom_pure_noReloc hCode
      (off := 0x00) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .cbz .W64 false .x1 48#64)
      (by rw [deallocPod_word_prefix nodeSize 0x00 (by omega)]; decide)
      (evalPureInstr_cbz64_eq _ _ hx1)
      ?_
    have hpc30 : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0) + 48#64 =
        pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x30 := by bv_omega
    rw [deallocPod_id, hpc30]
    -- +0x30: ret
    refine step_atom_pure_noReloc hCode
      (off := 0x30) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .ret .x30)
      (by rw [deallocPod_word_suffix nodeSize 0x30 (by omega)]; decide)
      (evalPureInstr_ret_x30 _ _)
      ?_
    refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb0.x30 _)
    ipm enter as [_, hR, hSb, hAl]
    ipm goal split; · ipm goal pure; rfl
    ipm goal exists rb0
    ipm goal split; · ipm goal pure; exact CalleeSavedPreserved.refl rb0
    ipm frame!
  | cons n0 rest =>
    refine Reaches.mono_pre (P' := ⌜rb0.x1 = n0.ptr ∧ n0.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        HashNodeListAt pay n0.ptr (n0 :: rest) ∗ allocState k))
      (by
        simp only [hashNodeListAt_cons]
        ipm enter as [hC, hR, hSb, [pure hP, hN0, hN8, hPay, hRest], hAl]
        rcases hP with ⟨hx1, hne⟩
        ipm frame!) ?_
    refine Reaches.pure_left fun ⟨hx1, hne⟩ => ?_
    -- +0x00: cbz x1, #48 (not taken)
    refine step_atom_pure_noReloc hCode
      (off := 0x00) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .cbz .W64 false .x1 48#64)
      (by rw [deallocPod_word_prefix nodeSize 0x00 (by omega)]; decide)
      (evalPureInstr_cbz64_ne _ _ (show rb0.x1 ≠ 0#64 by rw [hx1]; exact hne))
      ?_
    have hStkSplit := stackBelow_split32_16_8_8 (sp0 := rb0.sp) (cap := cap) (by omega)
    -- +0x04: stp x29, x30, [sp, #-32]!
    have hpc04 : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x04 := by bv_omega
    rw [deallocPod_id, hpc04]
    refine Reaches.mono_pre (P' := ⌜32 ≤ rb0.sp.toNat⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 32#64) (leBytes64 rb0.x29 ++ leBytes64 rb0.x30).length ∗
        (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsToUninit (rb0.sp - 16#64) 8 ∗ ptsToUninit (rb0.sp - 8#64) 8 ∗
         HashNodeListAt pay n0.ptr (n0 :: rest) ∗ allocState k))) (by
      ipm enter as [hC, hR, hSb, hList, hAl]
      ipm have [pure hf32, hRem, h16, h8a, h8b] consuming hSb by hStkSplit
      have hl16 : (leBytes64 rb0.x29 ++ leBytes64 rb0.x30).length = 16 := by simp [leBytes64]
      rw [hl16]
      ipm frame!) ?_
    refine Reaches.pure_left fun hf32 => ?_
    refine step_atom_memWrite_uninit_noReloc hCode
      (off := 0x04) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .stp .W64 .x29 .x30 (.PreIndex .sp (-32#64)))
      (by rw [deallocPod_word_prefix nodeSize 0x04 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 hsp0)
      (rb' := { rb0 with sp := rb0.sp - 32#64 })
      (by rw [evalMemWrite?_stp64_pre_sp, show rb0.sp + (-32#64) = rb0.sp - 32#64 by bv_omega]; rfl)
      ?_
    -- +0x08: mov x0, x1
    have hpc08 : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x04) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x08 := by bv_omega
    rw [deallocPod_id, hpc08]
    refine step_atom_pure_noReloc hCode
      (off := 0x08) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .logicalShift .W64 .ORR .x0 .xzr .x1 .LSL 0)
      (by rw [deallocPod_word_prefix nodeSize 0x08 (by omega)]; decide)
      (rb' := { rb0 with sp := rb0.sp - 32#64, x0 := n0.ptr })
      (by rw [evalPureInstr_mov64_reg]; change some (_, { rb0 with sp := rb0.sp - 32#64, x0 := rb0.x1 }) = _; rw [hx1])
      ?_
    -- +0x0c: str x19, [sp, #16]
    have hpc0c : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x08) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x0c := by bv_omega
    rw [deallocPod_id, hpc0c]
    have hsp32 : (rb0.sp - 32#64).toNat % 16 = 0 := by bv_omega
    have haddr16 : (rb0.sp - 32#64) + 16#64 = rb0.sp - 16#64 := by bv_omega
    refine Reaches.mono_pre (by
      have hlen8 : (leBytes64 rb0.x19).length = 8 := by simp [leBytes64]
      rw [hlen8]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb0 with sp := rb0.sp - 32#64, x0 := n0.ptr } ∗
        ptsToUninit (rb0.sp - 16#64) (leBytes64 rb0.x19).length ∗
        (ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         StackBelow (rb0.sp - 32#64) (cap - 32) ∗ ptsToUninit (rb0.sp - 8#64) 8 ∗
         HashNodeListAt pay n0.ptr (n0 :: rest) ∗ allocState k)) ?_
    refine step_atom_memWrite_uninit_noReloc hCode
      (off := 0x0c) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .str .X64 .x19 (.Offset .sp 16#64))
      (by rw [deallocPod_word_prefix nodeSize 0x0c (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 hsp32)
      (rb' := { rb0 with sp := rb0.sp - 32#64, x0 := n0.ptr })
      (by rw [evalMemWrite?_str64_offset]; simp only [MachineRegs.readReg64, haddr16]; rfl)
      ?_
    -- +0x10: mov x29, sp
    have hpc10 : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x0c) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x10 := by bv_omega
    rw [deallocPod_id, hpc10]
    refine step_atom_pure_noReloc hCode
      (off := 0x10) (by decide) (by rw [hashTableDeallocNodeListPodCanonAtom_bytes_length]; omega)
      (by dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide) (deallocPod_align nodeSize)
      (inst := .addSubImm .W64 .ADD .x29 .sp 0#12 false)
      (by rw [deallocPod_word_prefix nodeSize 0x10 (by omega)]; decide)
      (evalPureInstr_mov_x29_sp _ _)
      ?_
    have hpc14 : (pl.atomAddr canonHashTableDeallocNodeListPodId + BitVec.ofNat 64 0x10) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListPodId + 0x14#64 := by bv_omega
    rw [deallocPod_id, hpc14]
    have hLoop := deallocPod_loop_canon hge hlt pay nodeBlock allocState hpay hCode hVenLive hDel
      rb0 cap hsp0 hcap' hf32 rest n0 k
      { rb0 with sp := rb0.sp - 32#64, x0 := n0.ptr, x29 := rb0.sp - 32#64 } emp
      rfl rfl rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
        x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
        x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl,
        d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hLoop)
    · have h24 : (rb0.sp - 32#64) + 8#64 = rb0.sp - 24#64 := by bv_omega
      rw [ptsToU64_pair_eq, h24]
      sep_perm
    · intro pc'
      simp only [sepConj_emp]
      exact Entails.rfl

/-! ## 5. Canonical Proof: Non-Trivial Element `__deallocate_node_list` (`64` B, `16` insns) -/

private theorem deallocElem_word_prefix (dtorOff nodeSize : Nat) (dtorWeak : Bool) (off : Nat)
    (h : off + 4 ≤ 24) :
    Arm64.word32OfBytesLE (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak).bytes off =
      Arm64.word32OfBytesLE hashTableDeallocNodeListElemPrefixBytes off := by
  unfold hashTableDeallocNodeListElemCanonAtom
  simp only [List.append_assoc]
  exact word32OfBytesLE_append_left hashTableDeallocNodeListElemPrefixBytes _ off
    (by simp [hashTableDeallocNodeListElemPrefixBytes]; omega)

private theorem deallocElem_word_ldr (dtorOff nodeSize : Nat) (dtorWeak : Bool) :
    Arm64.word32OfBytesLE (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak).bytes 0x18 =
      hashTableLdrX20PostWord dtorOff := by
  unfold hashTableDeallocNodeListElemCanonAtom
  simp only [List.append_assoc]
  rw [word32OfBytesLE_append_right _ _ 0x18 (by simp [hashTableDeallocNodeListElemPrefixBytes])]
  simp only [hashTableDeallocNodeListElemPrefixBytes, List.length_cons, List.length_nil]
  exact word32OfBytesLE_leBytes32_append _ _

private theorem deallocElem_word_mid (dtorOff nodeSize : Nat) (dtorWeak : Bool) (off : Nat)
    (hlo : 0x1c ≤ off) (hhi : off + 4 ≤ 0x24) :
    Arm64.word32OfBytesLE (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak).bytes off =
      Arm64.word32OfBytesLE hashTableDeallocNodeListElemMidBytes (off - 0x1c) := by
  unfold hashTableDeallocNodeListElemCanonAtom
  have h1 : (hashTableDeallocNodeListElemPrefixBytes ++
      Arm64.leBytes32 (hashTableLdrX20PostWord dtorOff)).length = 0x1c := by
    simp [hashTableDeallocNodeListElemPrefixBytes, Arm64.leBytes32]
  have hrew : (hashTableDeallocNodeListElemPrefixBytes ++
      Arm64.leBytes32 (hashTableLdrX20PostWord dtorOff) ++
      hashTableDeallocNodeListElemMidBytes ++
      Arm64.leBytes32 (hashTableMovW1Word nodeSize) ++
      hashTableDeallocNodeListElemSuffixBytes) =
      (hashTableDeallocNodeListElemPrefixBytes ++
        Arm64.leBytes32 (hashTableLdrX20PostWord dtorOff)) ++
      (hashTableDeallocNodeListElemMidBytes ++
        (Arm64.leBytes32 (hashTableMovW1Word nodeSize) ++
          hashTableDeallocNodeListElemSuffixBytes)) := by simp [List.append_assoc]
  rw [hrew, word32OfBytesLE_append_right _ _ off (by omega), h1]
  exact word32OfBytesLE_append_left hashTableDeallocNodeListElemMidBytes _ (off - 0x1c)
    (by simp [hashTableDeallocNodeListElemMidBytes]; omega)

private theorem deallocElem_word_mov (dtorOff nodeSize : Nat) (dtorWeak : Bool) :
    Arm64.word32OfBytesLE (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak).bytes 0x24 =
      hashTableMovW1Word nodeSize := by
  unfold hashTableDeallocNodeListElemCanonAtom
  have h1 : (hashTableDeallocNodeListElemPrefixBytes ++
      Arm64.leBytes32 (hashTableLdrX20PostWord dtorOff) ++
      hashTableDeallocNodeListElemMidBytes).length = 0x24 := by
    simp [hashTableDeallocNodeListElemPrefixBytes, hashTableDeallocNodeListElemMidBytes,
      Arm64.leBytes32]
  have hrew : (hashTableDeallocNodeListElemPrefixBytes ++
      Arm64.leBytes32 (hashTableLdrX20PostWord dtorOff) ++
      hashTableDeallocNodeListElemMidBytes ++
      Arm64.leBytes32 (hashTableMovW1Word nodeSize) ++
      hashTableDeallocNodeListElemSuffixBytes) =
      (hashTableDeallocNodeListElemPrefixBytes ++
        Arm64.leBytes32 (hashTableLdrX20PostWord dtorOff) ++
        hashTableDeallocNodeListElemMidBytes) ++
      (Arm64.leBytes32 (hashTableMovW1Word nodeSize) ++
        hashTableDeallocNodeListElemSuffixBytes) := by simp [List.append_assoc]
  rw [hrew, word32OfBytesLE_append_right _ _ 0x24 (by omega), h1]
  exact word32OfBytesLE_leBytes32_append _ _

private theorem deallocElem_word_suffix (dtorOff nodeSize : Nat) (dtorWeak : Bool) (off : Nat)
    (hlo : 0x28 ≤ off) :
    Arm64.word32OfBytesLE (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak).bytes off =
      Arm64.word32OfBytesLE hashTableDeallocNodeListElemSuffixBytes (off - 0x28) := by
  unfold hashTableDeallocNodeListElemCanonAtom
  have h1 : (hashTableDeallocNodeListElemPrefixBytes ++
      Arm64.leBytes32 (hashTableLdrX20PostWord dtorOff) ++
      hashTableDeallocNodeListElemMidBytes ++
      Arm64.leBytes32 (hashTableMovW1Word nodeSize)).length = 0x28 := by
    simp [hashTableDeallocNodeListElemPrefixBytes, hashTableDeallocNodeListElemMidBytes,
      Arm64.leBytes32]
  rw [word32OfBytesLE_append_right _ _ off (by omega), h1]

private theorem deallocElem_reloc_none (dtorOff nodeSize : Nat) (dtorWeak : Bool) (off : Nat)
    (h1c : off ≠ 0x1c) (h28 : off ≠ 0x28) :
    relocSiteAt (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak).relocs off = none := by
  have h1 : (0x1c == off) = false := by
    cases heq : (0x1c == off)
    · rfl
    · exact absurd (eq_of_beq heq).symm h1c
  have h2 : (0x28 == off) = false := by
    cases heq : (0x28 == off)
    · rfl
    · exact absurd (eq_of_beq heq).symm h28
  simp [hashTableDeallocNodeListElemCanonAtom, relocSiteAt, h1, h2]

private theorem deallocElem_align (dtorOff nodeSize : Nat) (dtorWeak : Bool) :
    Nat.max (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak).align 4 % 4 = 0 := by
  simp [hashTableDeallocNodeListElemCanonAtom]

private theorem deallocElem_id (dtorOff nodeSize : Nat) (dtorWeak : Bool) :
    (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak).id =
      canonHashTableDeallocNodeListElemId := rfl

/-- Single-iteration step (`+0x14..+0x30`) for non-trivial element `__deallocate_node_list`. -/
private theorem deallocElem_iter_canon {α S : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp) (allocState : S → SepProp)
    (dtorStep : S → α → S) (delStep : S → S)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListElemLiveVeneersLoaded
      (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym stdHashTableElemDtorSym dtorWeak) = false)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdHashTableElemDtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack))
    {rb0 rb : MachineRegs} {cap : Nat} {n0 : CxxHashEntry α} {nextPtr : BitVec 64} {s : S}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 32 + max dtorStack deleteStack ≤ cap)
    (hne0 : n0.ptr ≠ 0#64) (hx19 : rb.x19 = n0.ptr) (hsp : rb.sp = rb0.sp - 32#64)
    (hcont : ∀ rb2 : MachineRegs,
      CalleeSavedPreserved { rb with x0 := n0.ptr + BitVec.ofNat 64 dtorOff, x20 := nextPtr } rb2 →
      Reaches onExit
        (if nextPtr = 0#64 then pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x34
         else pl.atomAddr canonHashTableDeallocNodeListElemId + 0x14#64)
        (ctx ∗ regsOwn { rb2 with x19 := nextPtr } ∗
          StackBelow (rb0.sp - 32#64) (cap - 32) ∗
          allocState (delStep (dtorStep s n0.val)) ∗ Frame)
        post) :
    Reaches onExit (pl.atomAddr canonHashTableDeallocNodeListElemId + 0x14#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 32#64) (cap - 32) ∗
        ptsToU64 n0.ptr .full nextPtr ∗
        ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
        pay n0.ptr n0.val ∗
        allocState s ∗ Frame)
      post := by
  have hlen := hashTableDeallocNodeListElemCanonAtom_bytes_length dtorOff nodeSize dtorWeak
  -- +0x14: mov x0, x19
  refine step_atom_pure_noReloc hCode
    (off := 0x14) (by decide) (by omega)
    (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x14 (by decide) (by decide))
    (deallocElem_align dtorOff nodeSize dtorWeak)
    (inst := .logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0)
    (by rw [deallocElem_word_prefix dtorOff nodeSize dtorWeak 0x14 (by omega)]; decide)
    (rb' := { rb with x0 := n0.ptr })
    (by rw [evalPureInstr_mov64_reg]; change some (_, { rb with x0 := rb.x19 }) = _; rw [hx19])
    ?_
  -- +0x18: ldr x20, [x0], #dtorOff
  have hpc18 : (pl.atomAddr canonHashTableDeallocNodeListElemId + 0x14#64) + 4#64 =
      pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x18 := by bv_omega
  rw [deallocElem_id, hpc18]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ctx ∗ regsOwn { rb with x0 := n0.ptr } ∗ ptsTo n0.ptr .full (leBytes64 nextPtr) ∗
      (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗ pay n0.ptr n0.val ∗ allocState s ∗ Frame)) ?_
  refine step_atom_memRead_noReloc hCode
    (off := 0x18) (by decide) (by omega)
    (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x18 (by decide) (by decide))
    (deallocElem_align dtorOff nodeSize dtorWeak)
    (by rw [deallocElem_word_ldr]; exact decode_hashTableLdrX20PostWord hOffLt)
    rfl
    (width := 8)
    (by rw [evalMemReadAddr?_ldr64_post]; rfl)
    (by simp [leBytes64])
    (rb' := { rb with x0 := n0.ptr + BitVec.ofNat 64 dtorOff, x20 := nextPtr })
    (by rw [evalMemReadFinish?_ldr64_post]; rfl)
    ?_
  -- +0x1c: bl elemDtor
  have hpc1c : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x18) + 4#64 =
      pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x1c := by bv_omega
  rw [deallocElem_id, hpc1c]
  let dtorSpec := hashElemDtorCallSpec elemRep dtorSize (allocState s)
    (allocState (dtorStep s n0.val)) (n0.ptr + BitVec.ofNat 64 dtorOff) n0.val dtorStack
  let rbAfterLdr : MachineRegs :=
    { rb with x0 := n0.ptr + BitVec.ofNat 64 dtorOff, x20 := nextPtr }
  refine Reaches.bupd_left (Q :=
    ctx ∗ regsOwn rbAfterLdr ∗ StackBelow (rb0.sp - 32#64) (cap - 32) ∗
      dtorSpec.toAbiSpec.pre rbAfterLdr ∗
      (ptsToU64 n0.ptr .full nextPtr ∗ ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
       ptsToUninit (n0.ptr + 16#64) (dtorOff - 16) ∗
       ptsToUninit (n0.ptr + BitVec.ofNat 64 (dtorOff + dtorSize))
         (nodeSize - (dtorOff + dtorSize)) ∗
       nodeBlock n0.ptr nodeSize ∗ Frame)) ?_ ?_
  · ipm enter as [hC, hR, hN0, hSb, hN8, hPay, hAl, hF]
    ipm update [hElem, hPre, hSuf, hBlk] consuming hPay by hpay n0.ptr n0.val hne0
    ipm update intro
    dsimp only [dtorSpec]
    rw [hashElemDtorCallSpec, callSpec_fn1_void_pre]
    simp only [rbAfterLdr]
    ipm frame!
  have hsp32 : (rb0.sp - 32#64).toNat % 16 = 0 := by bv_omega
  let rDtor : RelocSite :=
    { offset := 0x1c, kind := .call26, target := .sym stdHashTableElemDtorSym dtorWeak, addend := 0 }
  have hDtorCall : AbiCallOk onExit
      (pl.callTarget canonHashTableDeallocNodeListElemId 0x1c rDtor.target) ctx
      dtorSpec.toAbiSpec dtorSpec.sig.flavor :=
    abiCallOk_callTarget_of_liveVeneer (r := rDtor) rfl
      (hDtor (n0.ptr + BitVec.ofNat 64 dtorOff) n0.val s)
      (fun v hv => Entails.trans hVenLive (HashTableDeallocNodeListElemLiveVeneersLoaded.get
        (by simp [hashTableDeallocNodeListElemCanonAtom, rDtor]) (Or.inl rfl) (Or.inl rfl) hv))
  have hSpCur : rbAfterLdr.sp = rb0.sp - 32#64 := hsp
  rw [← hSpCur]
  refine step_atom_call26_frameX30 dtorSpec.toAbiSpec_frameX30 hCode
    (off := 0x1c) (r := rDtor)
    (by simp [hashTableDeallocNodeListElemCanonAtom, relocSiteAt, rDtor])
    rfl rfl hDtorDef
    (by rw [deallocElem_word_mid dtorOff nodeSize dtorWeak 0x1c (by omega) (by omega)]; decide)
    (deallocElem_align dtorOff nodeSize dtorWeak)
    (by rw [hSpCur]; exact hsp32)
    (by dsimp only [dtorSpec, CallSpec.toAbiSpec, hashElemDtorCallSpec, CallSpec.fn1_void,
          CallSig.c]; omega)
    hDtorCall
    (fun rb1 hcs1 => ?_)
  -- +0x20: mov x0, x19
  have hpc20 : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x1c) + 4#64 =
      pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x20 := by bv_omega
  rw [deallocElem_id, hpc20]
  have h19_1 : rb1.x19 = n0.ptr := by rw [hcs1.x19_eq]; exact hx19
  have h20_1 : rb1.x20 = nextPtr := hcs1.x20_eq
  have hsp_1 : rb1.sp = rb0.sp - 32#64 := by rw [hcs1.sp_eq, hSpCur]
  refine step_atom_pure_noReloc hCode
    (off := 0x20) (by decide) (by omega)
    (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x20 (by decide) (by decide))
    (deallocElem_align dtorOff nodeSize dtorWeak)
    (inst := .logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0)
    (by rw [deallocElem_word_mid dtorOff nodeSize dtorWeak 0x20 (by omega) (by omega)]; decide)
    (rb' := { rb1 with x0 := n0.ptr })
    (by rw [evalPureInstr_mov64_reg]; change some (_, { rb1 with x0 := rb1.x19 }) = _; rw [h19_1])
    ?_
  -- +0x24: mov w1, #nodeSize
  have hpc24 : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x20) + 4#64 =
      pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x24 := by bv_omega
  rw [deallocElem_id, hpc24]
  refine step_atom_pure_noReloc hCode
    (off := 0x24) (by decide) (by omega)
    (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x24 (by decide) (by decide))
    (deallocElem_align dtorOff nodeSize dtorWeak)
    (by rw [deallocElem_word_mov]; exact decode_hashTableMovW1Word hSizeLt)
    (evalPureInstr_movz_w1 _ hSizeLt _)
    ?_
  -- +0x28: bl _ZdlPvm
  have hpc28 : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x24) + 4#64 =
      pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x28 := by bv_omega
  rw [deallocElem_id, hpc28]
  let delSpec := hashDeleteSizedCallSpec nodeBlock (allocState (dtorStep s n0.val))
    (allocState (delStep (dtorStep s n0.val))) n0.ptr nodeSize deleteStack
  let rbDel : MachineRegs := { rb1 with x0 := n0.ptr, x1 := BitVec.ofNat 64 nodeSize }
  refine Reaches.bupd_left (Q :=
    ctx ∗ regsOwn rbDel ∗ StackBelow (rb0.sp - 32#64) (cap - 32) ∗
      delSpec.toAbiSpec.pre rbDel ∗ Frame) ?_ ?_
  · dsimp only [dtorSpec]
    rw [hashElemDtorCallSpec, callSpec_fn1_void_post, hSpCur]
    ipm enter as [hC, hR, hSb, [hUmid, hAl], hN0, hN8, hPre, hSuf, hBlk, hF]
    ipm update hU consuming [hN0, hN8, hPre, hUmid, hSuf] by
      hashNodeElem_to_uninit (p := n0.ptr) (next := nextPtr) (hash := n0.hash) hOffGe hEnd
    ipm update intro
    dsimp only [delSpec]
    rw [hashDeleteSizedCallSpec, callSpec_fn2_void_pre]
    simp only [rbDel]
    ipm frame!
  let rDel : RelocSite :=
    { offset := 0x28, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
  have hDelCall : AbiCallOk onExit
      (pl.callTarget canonHashTableDeallocNodeListElemId 0x28 rDel.target) ctx
      delSpec.toAbiSpec delSpec.sig.flavor :=
    abiCallOk_callTarget_of_liveVeneer (r := rDel) rfl
      (hDel n0.ptr (dtorStep s n0.val))
      (fun v hv => Entails.trans hVenLive (HashTableDeallocNodeListElemLiveVeneersLoaded.get
        (by simp [hashTableDeallocNodeListElemCanonAtom, rDel]) (Or.inl rfl) (Or.inr rfl) hv))
  have hSpDel : rbDel.sp = rb0.sp - 32#64 := hsp_1
  rw [← hSpDel]
  refine step_atom_call26_frameX30 delSpec.toAbiSpec_frameX30 hCode
    (off := 0x28) (r := rDel)
    (by simp [hashTableDeallocNodeListElemCanonAtom, relocSiteAt, rDel])
    rfl rfl rfl
    (by rw [deallocElem_word_suffix dtorOff nodeSize dtorWeak 0x28 (by omega)]; decide)
    (deallocElem_align dtorOff nodeSize dtorWeak)
    (by rw [hSpDel]; exact hsp32)
    (by dsimp only [delSpec, CallSpec.toAbiSpec, hashDeleteSizedCallSpec, CallSpec.fn2_void,
          CallSig.c]; omega)
    hDelCall
    (fun rb2 hcs2 => ?_)
  -- +0x2c: mov x19, x20
  have hpc2c : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x28) + 4#64 =
      pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x2c := by bv_omega
  rw [deallocElem_id, hpc2c]
  have h20_2 : rb2.x20 = nextPtr := by rw [hcs2.x20_eq]; exact h20_1
  refine step_atom_pure_noReloc hCode
    (off := 0x2c) (by decide) (by omega)
    (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x2c (by decide) (by decide))
    (deallocElem_align dtorOff nodeSize dtorWeak)
    (inst := .logicalShift .W64 .ORR .x19 .xzr .x20 .LSL 0)
    (by rw [deallocElem_word_suffix dtorOff nodeSize dtorWeak 0x2c (by omega)]; decide)
    (rb' := { rb2 with x19 := nextPtr })
    (by rw [evalPureInstr_mov64_reg]; change some (_, { rb2 with x19 := rb2.x20 }) = _; rw [h20_2])
    ?_
  -- +0x30: cbnz x20, #-28
  have hpc30 : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x2c) + 4#64 =
      pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x30 := by bv_omega
  rw [deallocElem_id, hpc30]
  have hcs12 : CalleeSavedPreserved rbAfterLdr rb2 :=
    { x19_eq := hcs2.x19_eq.trans hcs1.x19_eq,
      x20_eq := hcs2.x20_eq.trans hcs1.x20_eq,
      x21_eq := hcs2.x21_eq.trans hcs1.x21_eq,
      x22_eq := hcs2.x22_eq.trans hcs1.x22_eq,
      x23_eq := hcs2.x23_eq.trans hcs1.x23_eq,
      x24_eq := hcs2.x24_eq.trans hcs1.x24_eq,
      x25_eq := hcs2.x25_eq.trans hcs1.x25_eq,
      x26_eq := hcs2.x26_eq.trans hcs1.x26_eq,
      x27_eq := hcs2.x27_eq.trans hcs1.x27_eq,
      x28_eq := hcs2.x28_eq.trans hcs1.x28_eq,
      x29_eq := hcs2.x29_eq.trans hcs1.x29_eq,
      sp_eq := hcs2.sp_eq.trans hcs1.sp_eq,
      d8_eq := hcs2.d8_eq.trans hcs1.d8_eq,
      d9_eq := hcs2.d9_eq.trans hcs1.d9_eq,
      d10_eq := hcs2.d10_eq.trans hcs1.d10_eq,
      d11_eq := hcs2.d11_eq.trans hcs1.d11_eq,
      d12_eq := hcs2.d12_eq.trans hcs1.d12_eq,
      d13_eq := hcs2.d13_eq.trans hcs1.d13_eq,
      d14_eq := hcs2.d14_eq.trans hcs1.d14_eq,
      d15_eq := hcs2.d15_eq.trans hcs1.d15_eq }
  by_cases hNext0 : nextPtr = 0#64
  · refine step_atom_pure_noReloc hCode
      (off := 0x30) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x30 (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .cbz .W64 true .x20 (-28#64))
      (by rw [deallocElem_word_suffix dtorOff nodeSize dtorWeak 0x30 (by omega)]; decide)
      (evalPureInstr_cbnz64_eq _ _ (show rb2.x20 = 0#64 by rw [h20_2, hNext0]))
      ?_
    have hpc34 : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x30) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x34 := by bv_omega
    rw [deallocElem_id, hpc34]
    have hc := hcont rb2 hcs12
    simp only [hNext0, ↓reduceIte] at hc
    exact Reaches.mono_pre
      (by dsimp only [delSpec]; rw [hashDeleteSizedCallSpec, callSpec_fn2_void_post, hSpDel, hNext0]; sep_perm) hc
  · refine step_atom_pure_noReloc hCode
      (off := 0x30) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x30 (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .cbz .W64 true .x20 (-28#64))
      (by rw [deallocElem_word_suffix dtorOff nodeSize dtorWeak 0x30 (by omega)]; decide)
      (evalPureInstr_cbnz64_ne _ _ (show rb2.x20 ≠ 0#64 by rw [h20_2]; exact hNext0))
      ?_
    have hpcBack : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x30) + (-28#64) =
        pl.atomAddr canonHashTableDeallocNodeListElemId + 0x14#64 := by bv_omega
    rw [deallocElem_id, hpcBack]
    have hc := hcont rb2 hcs12
    simp only [hNext0, ↓reduceIte] at hc
    exact Reaches.mono_pre
      (by dsimp only [delSpec]; rw [hashDeleteSizedCallSpec, callSpec_fn2_void_post, hSpDel]; sep_perm) hc

private theorem deallocElem_loop_canon {α S : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp) (allocState : S → SepProp)
    (dtorStep : S → α → S) (delStep : S → S)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListElemLiveVeneersLoaded
      (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym stdHashTableElemDtorSym dtorWeak) = false)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdHashTableElemDtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack))
    (rb0 : MachineRegs) (cap : Nat) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 32 + max dtorStack deleteStack ≤ cap) (hf32 : 32 ≤ rb0.sp.toNat) :
    ∀ (ns : List (CxxHashEntry α)) (n0 : CxxHashEntry α) (s : S) (rb : MachineRegs)
      (R : SepProp),
      rb.x19 = n0.ptr →
      rb.sp = rb0.sp - 32#64 →
      rb.x29 = rb0.sp - 32#64 →
      CalleeSavedPreserved rb0 { rb with sp := rb0.sp, x19 := rb0.x19, x20 := rb0.x20, x29 := rb0.x29 } →
      Reaches onExit (pl.atomAddr canonHashTableDeallocNodeListElemId + 0x14#64)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - 32#64) (cap - 32) ∗
          ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗
          ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
          ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗
          ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
          HashNodeListAt pay n0.ptr (n0 :: ns) ∗
          allocState s ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp cap ∗
            allocState (hashDtorFoldState dtorStep delStep s (n0 :: ns)) ∗ R) := by
  have hlen := hashTableDeallocNodeListElemCanonAtom_bytes_length dtorOff nodeSize dtorWeak
  intro ns
  induction ns with
  | nil =>
    intro n0 s rb R hx19 hsp hx29 hcs
    simp only [hashNodeListAt_cons, hashHeadPtr_nil]
    refine Reaches.mono_pre (P' := ⌜n0.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 n0.ptr .full 0#64 ∗ ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
       pay n0.ptr n0.val ∗ allocState s ∗
       (ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
        ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗ R)))
      (by
        ipm enter as [hC, hR, hSb, h29, h30, h20, h19, [pure hP, hN0, hN8, hPay, pure _], hAl, hRest]
        rcases hP with ⟨_, hne⟩
        ipm frame!) ?_
    refine Reaches.pure_left fun hne0 => ?_
    refine deallocElem_iter_canon hOffGe hOffLt hEnd hSizeLt pay elemRep nodeBlock allocState
      dtorStep delStep hpay hCode hVenLive hDtorDef hDtor hDel hsp0 hcap hne0 hx19 hsp
      fun rb2 hcs12 => ?_
    simp only [↓reduceIte]
    have hsp32 : (rb0.sp - 32#64).toNat % 16 = 0 := by bv_omega
    have hsp_2 : rb2.sp = rb0.sp - 32#64 := by rw [hcs12.sp_eq]; exact hsp
    -- +0x34: ldp x20, x19, [sp, #16]
    have haddr16 : rb2.sp + 16#64 = rb0.sp - 16#64 := by rw [hsp_2]; bv_omega
    have hPair2019 : (ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗
        ptsToU64 (rb0.sp - 8#64) .full rb0.x19) =
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) := by
      have h8 : (rb0.sp - 16#64) + 8#64 = rb0.sp - 8#64 := by bv_omega
      rw [← h8]; exact (ptsToU64_pair_eq (rb0.sp - 16#64) .full rb0.x20 rb0.x19).symm
    refine Reaches.mono_pre (by
      rw [← hPair2019]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb2 with x19 := 0#64 } ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        (StackBelow (rb0.sp - 32#64) (cap - 32) ∗ allocState (delStep (dtorStep s n0.val)) ∗
         ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x34) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x34 (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .ldp .W64 false .x20 .x19 (.Offset .sp 16#64))
      (by rw [deallocElem_word_suffix dtorOff nodeSize dtorWeak 0x34 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp_2] using hsp32))
      (width := 16)
      (by rw [evalMemReadAddr?_ldp64_offset]; simp [MachineRegs.readReg64, haddr16])
      (by simp [leBytes64])
      (rb' := { rb2 with x19 := rb0.x19, x20 := rb0.x20 })
      (by rw [evalMemReadFinish?_ldp64_offset]; rfl)
      ?_
    -- +0x38: ldp x29, x30, [sp], #32
    have hpc38 : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x34) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x38 := by bv_omega
    rw [deallocElem_id, hpc38]
    have hspBack : rb2.sp + 32#64 = rb0.sp := by rw [hsp_2]; bv_omega
    have hPair2930 : (ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗
        ptsToU64 (rb0.sp - 24#64) .full rb0.x30) =
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) := by
      have h24 : (rb0.sp - 32#64) + 8#64 = rb0.sp - 24#64 := by bv_omega
      rw [← h24]; exact (ptsToU64_pair_eq (rb0.sp - 32#64) .full rb0.x29 rb0.x30).symm
    refine Reaches.mono_pre (by
      rw [← hPair2930]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb2 with x19 := rb0.x19, x20 := rb0.x20 } ∗
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        (StackBelow (rb0.sp - 32#64) (cap - 32) ∗ allocState (delStep (dtorStep s n0.val)) ∗
         ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗ R)) ?_
    refine step_atom_memRead_noReloc hCode
      (off := 0x38) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x38 (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .ldp .W64 false .x29 .x30 (.PostIndex .sp 32#64))
      (by rw [deallocElem_word_suffix dtorOff nodeSize dtorWeak 0x38 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 (by simpa [hsp_2] using hsp32))
      (width := 16)
      (by rw [evalMemReadAddr?_ldp64_post]; simp [MachineRegs.readReg64, hsp_2])
      (by simp [leBytes64])
      (rb' := { rb2 with x19 := rb0.x19, x20 := rb0.x20, sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 })
      (by rw [evalMemReadFinish?_ldp64_post_sp, hspBack]; rfl)
      ?_
    -- +0x3c: ret
    have hpc3c : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x38) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x3c := by bv_omega
    rw [deallocElem_id, hpc3c]
    refine step_atom_pure_noReloc hCode
      (off := 0x3c) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x3c (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .ret .x30)
      (by rw [deallocElem_word_suffix dtorOff nodeSize dtorWeak 0x3c (by omega)]; decide)
      (evalPureInstr_ret_x30 _ _)
      ?_
    let rbEnd : MachineRegs :=
      { rb2 with x19 := rb0.x19, x20 := rb0.x20, sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 }
    refine Reaches.bupd_left (Q :=
      ctx ∗ regsOwn rbEnd ∗ StackBelow rb0.sp cap ∗
        allocState (delStep (dtorStep s n0.val)) ∗ R) ?_ ?_
    · ipm enter as [hC, hR, hP1, hSb, hAl, hP2, hRest]
      ipm update hU1 consuming hP1 by ptsTo_pair_to_uninit16 (rb0.sp - 32#64) rb0.x29 rb0.x30
      ipm update hU2 consuming hP2 by ptsTo_pair_to_uninit16 (rb0.sp - 16#64) rb0.x20 rb0.x19
      ipm update intro
      ipm have hU32 consuming [hU1, hU2] by
        (show (ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 16#64) 16) ⊢
            ptsToUninit (rb0.sp - 32#64) 32 from
          ptsToUninit_coalesce_entails (addr1 := rb0.sp - 32#64) (addr2 := rb0.sp - 16#64)
            (m := 16) (n := 16) (by bv_omega))
      ipm have hStk consuming [hSb, hU32] by
        stackBelow_remerge (cap := cap) (frameSz := 32) (by omega) hf32
      ipm frame!
    · refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb0.x30 _)
      ipm enter as [_, hR, hStk, hAl, hRest]
      ipm goal split; · ipm goal pure; rfl
      ipm goal exists rbEnd
      ipm goal split
      · ipm goal pure
        exact {
          x19_eq := rfl, x20_eq := rfl,
          x21_eq := hcs12.x21_eq.trans hcs.x21_eq,
          x22_eq := hcs12.x22_eq.trans hcs.x22_eq,
          x23_eq := hcs12.x23_eq.trans hcs.x23_eq,
          x24_eq := hcs12.x24_eq.trans hcs.x24_eq,
          x25_eq := hcs12.x25_eq.trans hcs.x25_eq,
          x26_eq := hcs12.x26_eq.trans hcs.x26_eq,
          x27_eq := hcs12.x27_eq.trans hcs.x27_eq,
          x28_eq := hcs12.x28_eq.trans hcs.x28_eq,
          x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcs12.d8_eq.trans hcs.d8_eq,
          d9_eq := hcs12.d9_eq.trans hcs.d9_eq,
          d10_eq := hcs12.d10_eq.trans hcs.d10_eq,
          d11_eq := hcs12.d11_eq.trans hcs.d11_eq,
          d12_eq := hcs12.d12_eq.trans hcs.d12_eq,
          d13_eq := hcs12.d13_eq.trans hcs.d13_eq,
          d14_eq := hcs12.d14_eq.trans hcs.d14_eq,
          d15_eq := hcs12.d15_eq.trans hcs.d15_eq
        }
      · ipm frame!
  | cons n1 rest ih =>
    intro n0 s rb R hx19 hsp hx29 hcs
    simp only [hashNodeListAt_cons, hashHeadPtr_cons]
    refine Reaches.mono_pre (P' := ⌜n0.ptr ≠ 0#64 ∧ n1.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 32#64) (cap - 32) ∗
       ptsToU64 n0.ptr .full n1.ptr ∗ ptsToU64 (n0.ptr + 8#64) .full n0.hash ∗
       pay n0.ptr n0.val ∗ allocState s ∗
       (ptsToU64 (rb0.sp - 32#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 24#64) .full rb0.x30 ∗
        ptsToU64 (rb0.sp - 16#64) .full rb0.x20 ∗ ptsToU64 (rb0.sp - 8#64) .full rb0.x19 ∗
        HashNodeListAt pay n1.ptr (n1 :: rest) ∗ R)))
      (by
        ipm enter as [hC, hR, hSb, h29, h30, h20, h19,
          [pure hP0, hN0, hN8, hPay, [pure hP1, hT1, hT2, hT3, hT4]], hAl, hRest]
        rcases hP0 with ⟨_, hne0⟩
        rcases hP1 with ⟨_, hne1⟩
        simp only [hashNodeListAt_cons]
        ipm frame!) ?_
    refine Reaches.pure_left fun ⟨hne0, hne1⟩ => ?_
    refine deallocElem_iter_canon hOffGe hOffLt hEnd hSizeLt pay elemRep nodeBlock allocState
      dtorStep delStep hpay hCode hVenLive hDtorDef hDtor hDel hsp0 hcap hne0 hx19 hsp
      fun rb2 hcs12 => ?_
    simp only [hne1, ↓reduceIte]
    have hRec := ih n1 (delStep (dtorStep s n0.val)) { rb2 with x19 := n1.ptr } R rfl
      (by rw [hcs12.sp_eq]; exact hsp)
      (by rw [hcs12.x29_eq]; exact hx29)
      { x19_eq := rfl, x20_eq := rfl,
        x21_eq := hcs12.x21_eq.trans hcs.x21_eq,
        x22_eq := hcs12.x22_eq.trans hcs.x22_eq,
        x23_eq := hcs12.x23_eq.trans hcs.x23_eq,
        x24_eq := hcs12.x24_eq.trans hcs.x24_eq,
        x25_eq := hcs12.x25_eq.trans hcs.x25_eq,
        x26_eq := hcs12.x26_eq.trans hcs.x26_eq,
        x27_eq := hcs12.x27_eq.trans hcs.x27_eq,
        x28_eq := hcs12.x28_eq.trans hcs.x28_eq,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs12.d8_eq.trans hcs.d8_eq,
        d9_eq := hcs12.d9_eq.trans hcs.d9_eq,
        d10_eq := hcs12.d10_eq.trans hcs.d10_eq,
        d11_eq := hcs12.d11_eq.trans hcs.d11_eq,
        d12_eq := hcs12.d12_eq.trans hcs.d12_eq,
        d13_eq := hcs12.d13_eq.trans hcs.d13_eq,
        d14_eq := hcs12.d14_eq.trans hcs.d14_eq,
        d15_eq := hcs12.d15_eq.trans hcs.d15_eq }
    exact Reaches.mono_pre (by sep_perm) hRec

private theorem deallocElem_canon_abiCallOk {α S : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp) (allocState : S → SepProp)
    (dtorStep : S → α → S) (delStep : S → S)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (ns : List (CxxHashEntry α)) (s0 : S)
    (hCode : ctx ⊢ CodeAtomLoaded (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListElemLiveVeneersLoaded
      (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak) pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym stdHashTableElemDtorSym dtorWeak) = false)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdHashTableElemDtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack)) :
    AbiCallOk onExit (pl.atomAddr canonHashTableDeallocNodeListElemId) ctx
      (hashTableDeallocNodeListElemSpec pay allocState dtorStep delStep ns s0
        dtorStack deleteStack) .sysv := by
  have hlen := hashTableDeallocNodeListElemCanonAtom_bytes_length dtorOff nodeSize dtorWeak
  intro rb0 cap hsp0 hcap
  rw [hashTableDeallocNodeListElemSpec, hashTableDeallocNodeListElemCallSpec, callSpec_fn2_void_pre]
  simp only [
    callSpec_fn2_void_post]
  have hcap' : 32 + max dtorStack deleteStack ≤ cap := hcap
  have hpc0 : pl.atomAddr canonHashTableDeallocNodeListElemId =
      pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0 := by bv_omega
  rw [hpc0]
  cases ns with
  | nil =>
    simp only [hashNodeListAt_nil, hashDtorFoldState_nil]
    refine Reaches.mono_pre (P' := ⌜rb0.x1 = 0#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ allocState s0)) (by sep_perm) ?_
    refine Reaches.pure_left fun hx1 => ?_
    -- +0x00: cbz x1, #60 -> +0x3c
    refine step_atom_pure_noReloc hCode
      (off := 0x00) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x00 (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .cbz .W64 false .x1 60#64)
      (by rw [deallocElem_word_prefix dtorOff nodeSize dtorWeak 0x00 (by omega)]; decide)
      (evalPureInstr_cbz64_eq _ _ hx1)
      ?_
    have hpc3c : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0) + 60#64 =
        pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x3c := by bv_omega
    rw [deallocElem_id, hpc3c]
    -- +0x3c: ret
    refine step_atom_pure_noReloc hCode
      (off := 0x3c) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x3c (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .ret .x30)
      (by rw [deallocElem_word_suffix dtorOff nodeSize dtorWeak 0x3c (by omega)]; decide)
      (evalPureInstr_ret_x30 _ _)
      ?_
    refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb0.x30 _)
    ipm enter as [_, hR, hSb, hAl]
    ipm goal split; · ipm goal pure; rfl
    ipm goal exists rb0
    ipm goal split; · ipm goal pure; exact CalleeSavedPreserved.refl rb0
    ipm frame!
  | cons n0 rest =>
    refine Reaches.mono_pre (P' := ⌜rb0.x1 = n0.ptr ∧ n0.ptr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        HashNodeListAt pay n0.ptr (n0 :: rest) ∗ allocState s0))
      (by
        simp only [hashNodeListAt_cons]
        ipm enter as [hC, hR, hSb, [pure hP, hN0, hN8, hPay, hRest], hAl]
        rcases hP with ⟨hx1, hne⟩
        ipm frame!) ?_
    refine Reaches.pure_left fun ⟨hx1, hne⟩ => ?_
    -- +0x00: cbz x1, #60 (not taken)
    refine step_atom_pure_noReloc hCode
      (off := 0x00) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x00 (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .cbz .W64 false .x1 60#64)
      (by rw [deallocElem_word_prefix dtorOff nodeSize dtorWeak 0x00 (by omega)]; decide)
      (evalPureInstr_cbz64_ne _ _ (show rb0.x1 ≠ 0#64 by rw [hx1]; exact hne))
      ?_
    have hStkSplit := stackBelow_split32_16_16 (sp0 := rb0.sp) (cap := cap) (by omega)
    -- +0x04: stp x29, x30, [sp, #-32]!
    have hpc04 : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x04 := by bv_omega
    rw [deallocElem_id, hpc04]
    refine Reaches.mono_pre (P' := ⌜32 ≤ rb0.sp.toNat⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 32#64) (leBytes64 rb0.x29 ++ leBytes64 rb0.x30).length ∗
        (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         ptsToUninit (rb0.sp - 16#64) 16 ∗
         HashNodeListAt pay n0.ptr (n0 :: rest) ∗ allocState s0))) (by
      ipm enter as [hC, hR, hSb, hList, hAl]
      ipm have [pure hf32, hRem, h16a, h16b] consuming hSb by hStkSplit
      have hl16 : (leBytes64 rb0.x29 ++ leBytes64 rb0.x30).length = 16 := by simp [leBytes64]
      rw [hl16]
      ipm frame!) ?_
    refine Reaches.pure_left fun hf32 => ?_
    refine step_atom_memWrite_uninit_noReloc hCode
      (off := 0x04) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x04 (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .stp .W64 .x29 .x30 (.PreIndex .sp (-32#64)))
      (by rw [deallocElem_word_prefix dtorOff nodeSize dtorWeak 0x04 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 hsp0)
      (rb' := { rb0 with sp := rb0.sp - 32#64 })
      (by rw [evalMemWrite?_stp64_pre_sp, show rb0.sp + (-32#64) = rb0.sp - 32#64 by bv_omega]; rfl)
      ?_
    -- +0x08: stp x20, x19, [sp, #16]
    have hpc08 : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x04) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x08 := by bv_omega
    rw [deallocElem_id, hpc08]
    have hsp32 : (rb0.sp - 32#64).toNat % 16 = 0 := by bv_omega
    have haddr16 : (rb0.sp - 32#64) + 16#64 = rb0.sp - 16#64 := by bv_omega
    refine Reaches.mono_pre (by
      have hl16 : (leBytes64 rb0.x20 ++ leBytes64 rb0.x19).length = 16 := by simp [leBytes64]
      rw [hl16]; sep_perm : _ ⊢
      ctx ∗ regsOwn { rb0 with sp := rb0.sp - 32#64 } ∗
        ptsToUninit (rb0.sp - 16#64) (leBytes64 rb0.x20 ++ leBytes64 rb0.x19).length ∗
        (ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         StackBelow (rb0.sp - 32#64) (cap - 32) ∗
         HashNodeListAt pay n0.ptr (n0 :: rest) ∗ allocState s0)) ?_
    refine step_atom_memWrite_uninit_noReloc hCode
      (off := 0x08) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x08 (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .stp .W64 .x20 .x19 (.Offset .sp 16#64))
      (by rw [deallocElem_word_prefix dtorOff nodeSize dtorWeak 0x08 (by omega)]; decide)
      (checkRegSPAlignedPure_sp_of_mod16 hsp32)
      (rb' := { rb0 with sp := rb0.sp - 32#64 })
      (by rw [evalMemWrite?_stp64_offset_sp]; simp only [haddr16]; rfl)
      ?_
    -- +0x0c: mov x19, x1
    have hpc0c : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x08) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x0c := by bv_omega
    rw [deallocElem_id, hpc0c]
    refine step_atom_pure_noReloc hCode
      (off := 0x0c) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x0c (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0)
      (by rw [deallocElem_word_prefix dtorOff nodeSize dtorWeak 0x0c (by omega)]; decide)
      (rb' := { rb0 with sp := rb0.sp - 32#64, x19 := n0.ptr })
      (by rw [evalPureInstr_mov64_reg]; change some (_, { rb0 with sp := rb0.sp - 32#64, x19 := rb0.x1 }) = _; rw [hx1])
      ?_
    -- +0x10: mov x29, sp
    have hpc10 : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x0c) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x10 := by bv_omega
    rw [deallocElem_id, hpc10]
    refine step_atom_pure_noReloc hCode
      (off := 0x10) (by decide) (by omega)
      (deallocElem_reloc_none dtorOff nodeSize dtorWeak 0x10 (by decide) (by decide))
      (deallocElem_align dtorOff nodeSize dtorWeak)
      (inst := .addSubImm .W64 .ADD .x29 .sp 0#12 false)
      (by rw [deallocElem_word_prefix dtorOff nodeSize dtorWeak 0x10 (by omega)]; decide)
      (evalPureInstr_mov_x29_sp _ _)
      ?_
    have hpc14 : (pl.atomAddr canonHashTableDeallocNodeListElemId + BitVec.ofNat 64 0x10) + 4#64 =
        pl.atomAddr canonHashTableDeallocNodeListElemId + 0x14#64 := by bv_omega
    rw [deallocElem_id, hpc14]
    have hLoop := deallocElem_loop_canon hOffGe hOffLt hEnd hSizeLt pay elemRep nodeBlock
      allocState dtorStep delStep hpay hCode hVenLive hDtorDef hDtor hDel rb0 cap hsp0 hcap' hf32
      rest n0 s0
      { rb0 with sp := rb0.sp - 32#64, x19 := n0.ptr, x29 := rb0.sp - 32#64 } emp
      rfl rfl rfl (CalleeSavedPreserved.refl rb0)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hLoop)
    · have h24 : (rb0.sp - 32#64) + 8#64 = rb0.sp - 24#64 := by bv_omega
      have h8 : (rb0.sp - 16#64) + 8#64 = rb0.sp - 8#64 := by bv_omega
      rw [ptsToU64_pair_eq (rb0.sp - 32#64), ptsToU64_pair_eq (rb0.sp - 16#64), h24, h8]
      sep_perm
    · intro pc'
      simp only [sepConj_emp]
      exact Entails.rfl

/-! ## 6. Public Exported `__deallocate_node_list` Theorems (POD & Non-Trivial Element) -/

public section

/-- Placement-generic `AbiCallOk` for immediate-parametric POD
    `std::__1::__hash_table::__deallocate_node_list(__next_pointer __np)` over any matching
    `CodeAtom` (`isHashTableDeallocNodeListPodAtom nodeSize real = true`), requiring only the
    live-site veneer (`0x1c` `_ZdlPvm`). -/
theorem libcxx_hashTable_deallocNodeList_pod_liveVeneers_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize deleteStack : Nat}
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (_halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (ns : List (CxxHashEntry α)) (k : Nat)
    (hMatch : isHashTableDeallocNodeListPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListPodLiveVeneersLoaded real pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1)) p nodeSize deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDeallocNodeListPodSpec pay allocState ns k deleteStack) .sysv := by
  let pl' := pullPlacement0 pl (hashAtomIdMap1 canonHashTableDeallocNodeListPodId real.id) id
  have hCode' : ctx ⊢ CodeAtomLoaded (hashTableDeallocNodeListPodCanonAtom nodeSize) pl' :=
    Entails.trans hCode (codeAtomLoaded_of_hashTableDeallocNodeListPod_match hMatch)
  have hVen' : ctx ⊢ HashTableDeallocNodeListPodLiveVeneersLoaded
      (hashTableDeallocNodeListPodCanonAtom nodeSize) pl' :=
    Entails.trans hVenLive
      (hashTableDeallocNodeListPodLiveVeneersLoaded_of_match hMatch)
  have hAddr : pl'.atomAddr canonHashTableDeallocNodeListPodId = pl.atomAddr real.id := by
    simp [pl', pullPlacement0, hashAtomIdMap1]
  have hDel' : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl'.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1)) p nodeSize deleteStack) := by
    intro p k'; simpa [pl', pullPlacement0] using hDel p k'
  rw [← hAddr]
  exact deallocPod_canon_abiCallOk hge hlt pay nodeBlock allocState hpay ns k hCode' hVen' hDel'

/-- `FnSpecAt` form of `libcxx_hashTable_deallocNodeList_pod_liveVeneers_abi_ok`. -/
theorem libcxx_hashTable_deallocNodeList_pod_liveVeneers_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize deleteStack : Nat}
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (ns : List (CxxHashEntry α)) (k : Nat)
    (hMatch : isHashTableDeallocNodeListPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListPodLiveVeneersLoaded real pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1)) p nodeSize deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDeallocNodeListPodCallSpec pay allocState ns k deleteStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_deallocNodeList_pod_liveVeneers_abi_ok hge hlt halign8
    pay nodeBlock allocState hpay ns k hMatch hCode hVenLive hDel)

/-- Full-`AtomVeneersLoaded` `AbiCallOk` for POD `__deallocate_node_list`. -/
theorem libcxx_hashTable_deallocNodeList_pod_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize deleteStack : Nat}
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (ns : List (CxxHashEntry α)) (k : Nat)
    (hMatch : isHashTableDeallocNodeListPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1)) p nodeSize deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDeallocNodeListPodSpec pay allocState ns k deleteStack) .sysv :=
  libcxx_hashTable_deallocNodeList_pod_liveVeneers_abi_ok hge hlt halign8 pay nodeBlock allocState
    hpay ns k hMatch hCode
    (Entails.trans hVen hashTableDeallocNodeListPod_liveVeneers_of_atomVeneersLoaded) hDel

/-- Full-`AtomVeneersLoaded` `FnSpecAt` for POD `__deallocate_node_list`. -/
theorem libcxx_hashTable_deallocNodeList_pod_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize deleteStack : Nat}
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ nodeBlock p nodeSize))
    (ns : List (CxxHashEntry α)) (k : Nat)
    (hMatch : isHashTableDeallocNodeListPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState k') (allocState (k' + 1)) p nodeSize deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDeallocNodeListPodCallSpec pay allocState ns k deleteStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_deallocNodeList_pod_abi_ok hge hlt halign8 pay nodeBlock
    allocState hpay ns k hMatch hCode hVen hDel)

/-- `CxxAbiIface`-specialized `AbiCallOk` for POD `__deallocate_node_list` (live-site veneers). -/
theorem libcxx_hashTable_deallocNodeList_pod_cxxAbi_liveVeneers_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ cxx.Block p nodeSize))
    (ns : List (CxxHashEntry α)) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDeallocNodeListPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListPodLiveVeneersLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDeallocNodeListPodCxxAbiSpec cxx nodeSize pay ns physAvail slotsAvail) .sysv := by
  let allocState : Nat → SepProp :=
    fun k => cxx.Heap (physAvail + k * Mallocng.Pure.freePhysRefund nodeSize) slotsAvail
  have hDel : ∀ (p : BitVec 64) (k' : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec cxx.Block (allocState k') (allocState (k' + 1))
          p nodeSize cxx.deleteStackNeed) := by
    intro p k'
    have hstep : physAvail + k' * Mallocng.Pure.freePhysRefund nodeSize +
        Mallocng.Pure.freePhysRefund nodeSize =
        physAvail + (k' + 1) * Mallocng.Pure.freePhysRefund nodeSize := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    simpa only [allocState, hstep] using
      fnSpecAt_hashDeleteSized_of_cxxAbi cxx hCxx p nodeSize
        (physAvail + k' * Mallocng.Pure.freePhysRefund nodeSize) slotsAvail
  have hOk := libcxx_hashTable_deallocNodeList_pod_liveVeneers_abi_ok hge hlt halign8 pay cxx.Block
    allocState hpay ns 0 hMatch hCode hVenLive hDel
  simpa only [hashTableDeallocNodeListPodSpec, hashTableDeallocNodeListPodCxxAbiSpec,
    hashTableDeallocNodeListPodCallSpec, hashTableDeallocNodeListPodCxxAbiCallSpec,
    allocState, Nat.zero_mul, Nat.add_zero, Nat.zero_add] using hOk

/-- `CxxAbiIface`-specialized `FnSpecAt` for POD `__deallocate_node_list` (live-site veneers). -/
theorem libcxx_hashTable_deallocNodeList_pod_cxxAbi_liveVeneers_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ cxx.Block p nodeSize))
    (ns : List (CxxHashEntry α)) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDeallocNodeListPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListPodLiveVeneersLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDeallocNodeListPodCxxAbiCallSpec cxx nodeSize pay ns physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_deallocNodeList_pod_cxxAbi_liveVeneers_abi_ok cxx hCxx
    hge hlt halign8 pay hpay ns physAvail slotsAvail hMatch hCode hVenLive)

/-- `CxxAbiIface`-specialized `AbiCallOk` for POD `__deallocate_node_list` (`AtomVeneersLoaded`). -/
theorem libcxx_hashTable_deallocNodeList_pod_cxxAbi_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ cxx.Block p nodeSize))
    (ns : List (CxxHashEntry α)) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDeallocNodeListPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDeallocNodeListPodCxxAbiSpec cxx nodeSize pay ns physAvail slotsAvail) .sysv :=
  libcxx_hashTable_deallocNodeList_pod_cxxAbi_liveVeneers_abi_ok cxx hCxx hge hlt halign8 pay hpay
    ns physAvail slotsAvail hMatch hCode
    (Entails.trans hVen hashTableDeallocNodeListPod_liveVeneers_of_atomVeneersLoaded)

/-- `CxxAbiIface`-specialized `FnSpecAt` for POD `__deallocate_node_list` (`AtomVeneersLoaded`). -/
theorem libcxx_hashTable_deallocNodeList_pod_cxxAbi_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {nodeSize : Nat}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hge : 16 ≤ nodeSize) (hlt : nodeSize < 65536) (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (ptsToUninit (p + 16#64) (nodeSize - 16) ∗ cxx.Block p nodeSize))
    (ns : List (CxxHashEntry α)) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDeallocNodeListPodAtom nodeSize real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDeallocNodeListPodCxxAbiCallSpec cxx nodeSize pay ns physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_deallocNodeList_pod_cxxAbi_abi_ok cxx hCxx hge hlt halign8
    pay hpay ns physAvail slotsAvail hMatch hCode hVen)

/-- Placement-generic `AbiCallOk` for immediate-parametric non-trivial element
    `std::__1::__hash_table::__deallocate_node_list(__next_pointer __np)` over any matching
    `CodeAtom` (`isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true`),
    requiring only live-site veneers (`0x1c` element dtor, `0x28` `_ZdlPvm`). -/
theorem libcxx_hashTable_deallocNodeList_elem_liveVeneers_abi_ok {α S : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (_halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp) (allocState : S → SepProp)
    (dtorStep : S → α → S) (delStep : S → S)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (ns : List (CxxHashEntry α)) (s0 : S)
    (hMatch : isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDeallocNodeListElemSpec pay allocState dtorStep delStep ns s0
        dtorStack deleteStack) .sysv := by
  let pl' := pullPlacement0 pl (hashAtomIdMap1 canonHashTableDeallocNodeListElemId real.id)
    (hashElemDtorSymMap dtorSym)
  have hCode' : ctx ⊢ CodeAtomLoaded
      (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak) pl' :=
    Entails.trans hCode (codeAtomLoaded_of_hashTableDeallocNodeListElem_match hMatch)
  have hVen' : ctx ⊢ HashTableDeallocNodeListElemLiveVeneersLoaded
      (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak) pl' :=
    Entails.trans hVenLive
      (hashTableDeallocNodeListElemLiveVeneersLoaded_of_match hMatch)
  have hAddr : pl'.atomAddr canonHashTableDeallocNodeListElemId = pl.atomAddr real.id := by
    simp [pl', pullPlacement0, hashAtomIdMap1]
  have hDef' : pl'.isUndefWeakTarget (.sym stdHashTableElemDtorSym dtorWeak) = false := by
    simpa [pl', pullPlacement0_isUndefWeakTarget, remapTarget, hashElemDtorSymMap] using hDtorDef
  have hDtor' : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl'.symAddr stdHashTableElemDtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack) := by
    intro p v s; simpa [pl', pullPlacement0, hashElemDtorSymMap] using hDtor p v s
  have hDel' : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl'.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack) := by
    intro p s
    have hne : "_ZdlPvm" ≠ stdHashTableElemDtorSym := by decide
    simpa [pl', pullPlacement0, hashElemDtorSymMap, hne] using hDel p s
  rw [← hAddr]
  exact deallocElem_canon_abiCallOk hOffGe hOffLt hEnd hSizeLt pay elemRep nodeBlock allocState
    dtorStep delStep hpay ns s0 hCode' hVen' hDef' hDtor' hDel'

/-- `FnSpecAt` form of `libcxx_hashTable_deallocNodeList_elem_liveVeneers_abi_ok`. -/
theorem libcxx_hashTable_deallocNodeList_elem_liveVeneers_fnSpecAt {α S : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp) (allocState : S → SepProp)
    (dtorStep : S → α → S) (delStep : S → S)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (ns : List (CxxHashEntry α)) (s0 : S)
    (hMatch : isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDeallocNodeListElemCallSpec pay allocState dtorStep delStep ns s0
        dtorStack deleteStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_deallocNodeList_elem_liveVeneers_abi_ok hOffGe hOffLt
    hEnd hSizeLt halign8 pay elemRep nodeBlock allocState dtorStep delStep hpay ns s0 hMatch
    hCode hVenLive hDtorDef hDtor hDel)

/-- Full-`AtomVeneersLoaded` `AbiCallOk` for non-trivial element `__deallocate_node_list`. -/
theorem libcxx_hashTable_deallocNodeList_elem_abi_ok {α S : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp) (allocState : S → SepProp)
    (dtorStep : S → α → S) (delStep : S → S)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (ns : List (CxxHashEntry α)) (s0 : S)
    (hMatch : isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDeallocNodeListElemSpec pay allocState dtorStep delStep ns s0
        dtorStack deleteStack) .sysv :=
  libcxx_hashTable_deallocNodeList_elem_liveVeneers_abi_ok hOffGe hOffLt hEnd hSizeLt halign8
    pay elemRep nodeBlock allocState dtorStep delStep hpay ns s0 hMatch hCode
    (Entails.trans hVen hashTableDeallocNodeListElem_liveVeneers_of_atomVeneersLoaded)
    hDtorDef hDtor hDel

/-- Full-`AtomVeneersLoaded` `FnSpecAt` for non-trivial element `__deallocate_node_list`. -/
theorem libcxx_hashTable_deallocNodeList_elem_fnSpecAt {α S : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack deleteStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (nodeBlock : BitVec 64 → Nat → SepProp) (allocState : S → SepProp)
    (dtorStep : S → α → S) (delStep : S → S)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        nodeBlock p nodeSize))
    (ns : List (CxxHashEntry α)) (s0 : S)
    (hMatch : isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState s) (allocState (dtorStep s v))
          p v dtorStack))
    (hDel : ∀ (p : BitVec 64) (s : S),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec nodeBlock (allocState s) (allocState (delStep s))
          p nodeSize deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDeallocNodeListElemCallSpec pay allocState dtorStep delStep ns s0
        dtorStack deleteStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_deallocNodeList_elem_abi_ok hOffGe hOffLt hEnd hSizeLt
    halign8 pay elemRep nodeBlock allocState dtorStep delStep hpay ns s0 hMatch hCode hVen
    hDtorDef hDtor hDel)

/-- `CxxAbiIface`-specialized `AbiCallOk` for non-trivial element `__deallocate_node_list`
    (live-site veneers). -/
theorem libcxx_hashTable_deallocNodeList_elem_cxxAbi_liveVeneers_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        cxx.Block p nodeSize))
    (ns : List (CxxHashEntry α)) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx elemRep dtorSize p v phys slotsAvail dtorStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDeallocNodeListElemCxxAbiSpec cxx nodeSize pay ns physAvail slotsAvail dtorStack)
      .sysv := by
  let allocState : Nat → SepProp := fun k =>
    ∃ₛ phys', ⌜physAvail + k * Mallocng.Pure.freePhysRefund nodeSize ≤ phys'⌝ ∗
      cxx.Heap phys' slotsAvail
  have hDtor' : ∀ (p : BitVec 64) (v : α) (k : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCallSpec elemRep dtorSize (allocState k) (allocState k) p v dtorStack) :=
    fun p v k => fnSpecAt_hashElemDtor_of_cxxAbi_exists cxx (pl.symAddr dtorSym) elemRep dtorSize
      p v physAvail (physAvail + k * Mallocng.Pure.freePhysRefund nodeSize) slotsAvail dtorStack
      (Nat.le_add_right _ _) (hDtor p v)
  have hDel' : ∀ (p : BitVec 64) (k : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
        (hashDeleteSizedCallSpec cxx.Block (allocState k) (allocState (k + 1))
          p nodeSize cxx.deleteStackNeed) := by
    intro p k
    have hstep : physAvail + k * Mallocng.Pure.freePhysRefund nodeSize +
        Mallocng.Pure.freePhysRefund nodeSize =
        physAvail + (k + 1) * Mallocng.Pure.freePhysRefund nodeSize := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    simpa only [allocState, hstep] using
      fnSpecAt_hashDeleteSized_of_cxxAbi_exists cxx hCxx p nodeSize
        (physAvail + k * Mallocng.Pure.freePhysRefund nodeSize) slotsAvail
  have hOk := libcxx_hashTable_deallocNodeList_elem_liveVeneers_abi_ok hOffGe hOffLt hEnd hSizeLt
    halign8 pay elemRep cxx.Block allocState (fun k _ => k) (fun k => k + 1) hpay ns 0 hMatch
    hCode hVenLive hDtorDef hDtor' hDel'
  refine hOk.conseq
    (hneed := by
      dsimp only [hashTableDeallocNodeListElemSpec, hashTableDeallocNodeListElemCallSpec,
        hashTableDeallocNodeListElemCxxAbiSpec, hashTableDeallocNodeListElemCxxAbiCallSpec,
        CallSpec.fn2_void, CallSpec.toAbiSpec, CallSig.c]
      exact Nat.le_refl _) ?_ ?_
  · intro rb
    rw [hashTableDeallocNodeListElemCxxAbiSpec, hashTableDeallocNodeListElemCxxAbiCallSpec,
      hashTableDeallocNodeListElemSpec, hashTableDeallocNodeListElemCallSpec,
      callSpec_fn2_void_pre, callSpec_fn2_void_pre]
    simp only [allocState, Nat.zero_mul, Nat.add_zero]
    ipm enter as [hL, hH]
    ipm frame [hL]
    ipm goal exists physAvail
    ipm frame!
  · intro rb rb'
    rw [hashTableDeallocNodeListElemCxxAbiSpec, hashTableDeallocNodeListElemCxxAbiCallSpec,
      hashTableDeallocNodeListElemSpec, hashTableDeallocNodeListElemCallSpec,
      callSpec_fn2_void_post, callSpec_fn2_void_post, hashDtorFoldState_succ, Nat.zero_add]
    exact Entails.rfl

/-- `CxxAbiIface`-specialized `FnSpecAt` for non-trivial element `__deallocate_node_list`
    (live-site veneers). -/
theorem libcxx_hashTable_deallocNodeList_elem_cxxAbi_liveVeneers_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        cxx.Block p nodeSize))
    (ns : List (CxxHashEntry α)) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableDeallocNodeListElemLiveVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx elemRep dtorSize p v phys slotsAvail dtorStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDeallocNodeListElemCxxAbiCallSpec cxx nodeSize pay ns physAvail slotsAvail dtorStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_deallocNodeList_elem_cxxAbi_liveVeneers_abi_ok cxx hCxx
    hOffGe hOffLt hEnd hSizeLt halign8 pay elemRep hpay ns physAvail slotsAvail hMatch hCode
    hVenLive hDtorDef hDtor)

/-- `CxxAbiIface`-specialized `AbiCallOk` for non-trivial element `__deallocate_node_list`
    (`AtomVeneersLoaded`). -/
theorem libcxx_hashTable_deallocNodeList_elem_cxxAbi_abi_ok {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        cxx.Block p nodeSize))
    (ns : List (CxxHashEntry α)) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx elemRep dtorSize p v phys slotsAvail dtorStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableDeallocNodeListElemCxxAbiSpec cxx nodeSize pay ns physAvail slotsAvail dtorStack)
      .sysv :=
  libcxx_hashTable_deallocNodeList_elem_cxxAbi_liveVeneers_abi_ok cxx hCxx hOffGe hOffLt hEnd
    hSizeLt halign8 pay elemRep hpay ns physAvail slotsAvail hMatch hCode
    (Entails.trans hVen hashTableDeallocNodeListElem_liveVeneers_of_atomVeneersLoaded)
    hDtorDef hDtor

/-- `CxxAbiIface`-specialized `FnSpecAt` for non-trivial element `__deallocate_node_list`
    (`AtomVeneersLoaded`). -/
theorem libcxx_hashTable_deallocNodeList_elem_cxxAbi_fnSpecAt {α : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {dtorOff dtorSize nodeSize dtorStack : Nat}
    {dtorSym : String} {dtorWeak : Bool}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (hOffGe : 16 ≤ dtorOff) (hOffLt : dtorOff < 256)
    (hEnd : dtorOff + dtorSize ≤ nodeSize) (hSizeLt : nodeSize < 65536)
    (halign8 : nodeSize % 8 = 0)
    (pay : BitVec 64 → α → SepProp) (elemRep : BitVec 64 → α → SepProp)
    (hpay : ∀ p a, p ≠ 0#64 →
      pay p a ⊢ |==> (elemRep (p + BitVec.ofNat 64 dtorOff) a ∗
        ptsToUninit (p + 16#64) (dtorOff - 16) ∗
        ptsToUninit (p + BitVec.ofNat 64 (dtorOff + dtorSize)) (nodeSize - (dtorOff + dtorSize)) ∗
        cxx.Block p nodeSize))
    (ns : List (CxxHashEntry α)) (physAvail slotsAvail : Nat)
    (hMatch : isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDtorDef : pl.isUndefWeakTarget (.sym dtorSym dtorWeak) = false := by decide)
    (hDtor : ∀ (p : BitVec 64) (v : α) (phys : Nat), physAvail ≤ phys →
      ctx ⊢ FnSpecAt onExit (pl.symAddr dtorSym)
        (hashElemDtorCxxAbiCallSpec cxx elemRep dtorSize p v phys slotsAvail dtorStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableDeallocNodeListElemCxxAbiCallSpec cxx nodeSize pay ns physAvail slotsAvail dtorStack) :=
  fnSpecAt_of_abiCallOk (libcxx_hashTable_deallocNodeList_elem_cxxAbi_abi_ok cxx hCxx hOffGe hOffLt
    hEnd hSizeLt halign8 pay elemRep hpay ns physAvail slotsAvail hMatch hCode hVen hDtorDef hDtor)

end

end VerifiedLibraries.Libcxx.Hash
