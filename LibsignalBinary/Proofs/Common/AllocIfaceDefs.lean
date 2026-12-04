/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd

/-!
# Parametric Allocator Hoare Interface (`LibsignalBinary.Proofs.Common.AllocIfaceDefs`)

Unifies AArch64 `AbiCallOk` proofs across worst-case `MallocngIface` and amortized pooled heap
models (`DeserHeap0`, `CodecPoolHeap`, `CodecCloneHeap`, `RatchetPoolHeap`, `SmallDeserPool`).

A subroutine verified once against `(A : AllocIface onExit pl ctx)` instantiates directly to:
1. Standard `MallocngIface` via `AllocIface.ofMallocng` (`rfl`-aligned with `rdlAllocSpec`,
   `rdlReallocGrowSpec`, and `freeBlockBudgetSpec`);
2. Amortized `.gib2` pool heaps via custom `AllocIface` instances (e.g. `tightPoolPhys` /
   `tightPoolSlots6400` on `DeserHeap0` or `poolAllocPhys` / `poolAllocSlots6400`), eliminating
   duplicate `sym_steps` / `sym_call` machine proofs across the `MallocngIface × PoolAlloc` matrix.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Common.AllocIfaceDefs

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails
  ptsTo ptsToUninit sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono bupd_frame_r ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustDeallocSym rdlAllocSpec rdlReallocGrowSpec
)

/-! ## 1. Parametric Rust Allocator `AbiSpec` Contracts -/

/-- Parametric non-OOM contract for `__rust_alloc(size, align)` on the `align ≤ 16 ∧ align ≤ size`
fast path. Definitionally (`rfl`) equal to `rdlAllocSpec` at `(MAX_MALLOC_REQ, mallocPhysCost,
mallocSlotsCost)`. -/
@[expose] def unifiedRdlAllocSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜1 ≤ req ∧
      req ≤ maxReq ∧
      align ≤ 16 ∧
      align ≤ req ∧
      allocPhys req ≤ physAvail ∧
      allocSlots req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (physAvail - allocPhys req) (slotsAvail - allocSlots req)

theorem unifiedRdlAllocSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (physAvail slotsAvail stackNeed : Nat) :
    (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots
      physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem unifiedRdlAllocSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (physAvail slotsAvail stackNeed : Nat) :
    (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots
      physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem unifiedRdlAllocSpec_eq_rdlAllocSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) :
    unifiedRdlAllocSpec heap block MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
      physAvail slotsAvail stackNeed =
    rdlAllocSpec heap block physAvail slotsAvail stackNeed :=
  rfl

/-- Parametric non-OOM growth contract for `__rust_realloc(ptr, old_size, align, new_size)`.
Definitionally (`rfl`) equal to `rdlReallocGrowSpec` at `(MAX_MALLOC_REQ, reallocPhysCost,
reallocSlotsCost, freePhysRefund)`. -/
@[expose] def unifiedRdlReallocSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x2.toNat
    let newReq := rb.x3.toNat
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ maxReq ∧
      reallocPhys newReq ≤ physAvail ∧
      reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - reallocPhys newReq + freeRefund oldReq)
      (slotsAvail - reallocSlots newReq)

theorem unifiedRdlReallocSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail stackNeed : Nat) :
    (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
      ptr bs oldReq physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem unifiedRdlReallocSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail stackNeed : Nat) :
    (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
      ptr bs oldReq physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem unifiedRdlReallocSpec_eq_rdlReallocGrowSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail stackNeed : Nat) :
    unifiedRdlReallocSpec heap block MAX_MALLOC_REQ reallocPhysCost reallocSlotsCost freePhysRefund
      ptr bs oldReq physAvail slotsAvail stackNeed =
    rdlReallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail stackNeed :=
  rfl

/-- Refund-free variant of `unifiedRdlReallocSpec` for callers that do not claim `freeRefund oldReq`. -/
@[expose] def unifiedRdlReallocNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots : Nat → Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots (fun _ => 0)
    ptr bs oldReq physAvail slotsAvail stackNeed).pre
  post := fun rb rb' =>
    let newReq := rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - reallocPhys newReq) (slotsAvail - reallocSlots newReq)

theorem unifiedRdlReallocNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots : Nat → Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail stackNeed : Nat) :
    (unifiedRdlReallocNoRefundSpec heap block maxReq reallocPhys reallocSlots
      ptr bs oldReq physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem unifiedRdlReallocNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots : Nat → Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail stackNeed : Nat) :
    (unifiedRdlReallocNoRefundSpec heap block maxReq reallocPhys reallocSlots
      ptr bs oldReq physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parametric deallocation contract for `__rust_dealloc(ptr, size, align)`.
Definitionally (`rfl`) equal to `freeBlockBudgetSpec` at `freeRefund := freePhysRefund`. -/
@[expose] def unifiedRdlDeallocSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (freeRefund : Nat → Nat)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap physAvail slotsAvail
  post := fun _rb _rb' =>
    heap (physAvail + freeRefund req) slotsAvail

theorem unifiedRdlDeallocSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (freeRefund : Nat → Nat)
    (ptr : BitVec 64) (req physAvail slotsAvail stackNeed : Nat) :
    (unifiedRdlDeallocSpec heap block freeRefund ptr req physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem unifiedRdlDeallocSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (freeRefund : Nat → Nat)
    (ptr : BitVec 64) (req physAvail slotsAvail stackNeed : Nat) :
    (unifiedRdlDeallocSpec heap block freeRefund ptr req physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem unifiedRdlDeallocSpec_eq_freeBlockBudgetSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail stackNeed : Nat) :
    unifiedRdlDeallocSpec heap block freePhysRefund ptr req physAvail slotsAvail stackNeed =
    freeBlockBudgetSpec heap block ptr req physAvail slotsAvail stackNeed :=
  rfl

/-- Refund-free deallocation contract preserving `(physAvail, slotsAvail)`. -/
@[expose] def unifiedRdlDeallocNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap physAvail slotsAvail
  post := fun _rb _rb' =>
    heap physAvail slotsAvail

theorem unifiedRdlDeallocNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail stackNeed : Nat) :
    (unifiedRdlDeallocNoRefundSpec heap block ptr req physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem unifiedRdlDeallocNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail stackNeed : Nat) :
    (unifiedRdlDeallocNoRefundSpec heap block ptr req physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Parametric `AllocIface` Structure & Derived Combinators -/

/-- Parametric allocator Hoare interface abstracting over both worst-case `MallocngIface` and
amortized pool heaps (`DeserHeap0`, `CodecPoolHeap`, `RatchetPoolHeap`, `SmallDeserPool`). -/
structure AllocIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) where
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  maxReq : Nat
  maxReq_le : maxReq ≤ MAX_MALLOC_REQ
  allocPhys : Nat → Nat
  allocSlots : Nat → Nat
  reallocPhys : Nat → Nat
  reallocSlots : Nat → Nat
  freeRefund : Nat → Nat := fun _ => 0
  allocStackNeed : Nat
  reallocStackNeed : Nat
  freeStackNeed : Nat
  Heap_mono : ∀ {pa pa' sa sa' : Nat}, pa' ≤ pa → sa' ≤ sa → Heap pa sa ⊢ Heap pa' sa'
  alloc_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots
        physAvail slotsAvail allocStackNeed)
  realloc_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec Heap Block maxReq reallocPhys reallocSlots freeRefund
        ptr bs oldReq physAvail slotsAvail reallocStackNeed)
  dealloc_ok : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (unifiedRdlDeallocSpec Heap Block freeRefund
        ptr req physAvail slotsAvail freeStackNeed)

/-- Net physical bytes retained after allocating and later freeing a block of `req` bytes. -/
@[expose] def AllocIface.retainedPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (req : Nat) : Nat :=
  A.allocPhys req - A.freeRefund req

/-- Weakened `__rust_dealloc` contract discarding `A.freeRefund req` via `A.Heap_mono`. -/
theorem AllocIface.dealloc_noRefund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (unifiedRdlDeallocNoRefundSpec A.Heap A.Block ptr req physAvail slotsAvail A.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := unifiedRdlDeallocSpec A.Heap A.Block A.freeRefund
      ptr req physAvail slotsAvail A.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (A.dealloc_ok ptr req physAvail slotsAvail)
  exact A.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

/-- Weakened `__rust_realloc` contract discarding `A.freeRefund oldReq` via `A.Heap_mono`. -/
theorem AllocIface.realloc_noRefund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocNoRefundSpec A.Heap A.Block A.maxReq A.reallocPhys A.reallocSlots
        ptr bs oldReq physAvail slotsAvail A.reallocStackNeed) := by
  refine AbiCallOk.conseq
    (spec := unifiedRdlReallocSpec A.Heap A.Block A.maxReq A.reallocPhys A.reallocSlots A.freeRefund
      ptr bs oldReq physAvail slotsAvail A.reallocStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (A.realloc_ok ptr bs oldReq physAvail slotsAvail)
  dsimp only [unifiedRdlReallocSpec, unifiedRdlReallocNoRefundSpec]
  refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left h ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (A.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))))

/-- Canonical `AllocIface` instance for any standard `MallocngIface` (`rfl`-aligned with
`rdlAllocSpec`, `rdlReallocGrowSpec`, and `freeBlockBudgetSpec`). -/
@[expose] def AllocIface.ofMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (allocSN reallocSN freeSN : Nat)
    (halloc : ∀ physAvail slotsAvail : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocSN))
    (hrealloc : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail reallocSN))
    (hdealloc : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail freeSN)) :
    AllocIface onExit pl ctx where
  Heap := m.Heap
  Block := m.Block
  maxReq := MAX_MALLOC_REQ
  maxReq_le := Nat.le_refl _
  allocPhys := mallocPhysCost
  allocSlots := mallocSlotsCost
  reallocPhys := reallocPhysCost
  reallocSlots := reallocSlotsCost
  freeRefund := freePhysRefund
  allocStackNeed := allocSN
  reallocStackNeed := reallocSN
  freeStackNeed := freeSN
  Heap_mono := m.Heap_mono
  alloc_ok := halloc
  realloc_ok := hrealloc
  dealloc_ok := hdealloc

/-- Transport an `AllocIface` to any stronger persistent code/data context `ctx' ⊢ ctx`. -/
@[expose] def AllocIface.mono_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx ctx' : SepProp} (hctx : ctx' ⊢ ctx) (A : AllocIface onExit pl ctx) :
    AllocIface onExit pl ctx' where
  Heap := A.Heap
  Block := A.Block
  maxReq := A.maxReq
  maxReq_le := A.maxReq_le
  allocPhys := A.allocPhys
  allocSlots := A.allocSlots
  reallocPhys := A.reallocPhys
  reallocSlots := A.reallocSlots
  freeRefund := A.freeRefund
  allocStackNeed := A.allocStackNeed
  reallocStackNeed := A.reallocStackNeed
  freeStackNeed := A.freeStackNeed
  Heap_mono := A.Heap_mono
  alloc_ok pa sa := AbiCallOk.mono_ctx hctx (A.alloc_ok pa sa)
  realloc_ok ptr bs oldReq pa sa := AbiCallOk.mono_ctx hctx (A.realloc_ok ptr bs oldReq pa sa)
  dealloc_ok ptr req pa sa := AbiCallOk.mono_ctx hctx (A.dealloc_ok ptr req pa sa)

/-! ## 3. Block-Polymorphic Buffer Reclamation -/

/-- Reclaim a fully initialized buffer `(ptr, bs)` (`bs.length = req`) into `ptsToUninit` + `block`
for any abstract block predicate `block`. -/
theorem reclaim_ptsTo_gen (block : BitVec 64 → Nat → SepProp)
    {ptr : BitVec 64} {bs : List (BitVec 8)} {req : Nat} (hlen : bs.length = req) :
    (ptsTo ptr .full bs ∗ block ptr req) ⊢ |==> (ptsToUninit ptr req ∗ block ptr req) := by
  subst hlen
  exact Entails.trans
    (sepConj_mono_left (block ptr bs.length) (ptsTo_uninit_of_full ptr bs))
    (bupd_frame_r (ptsToUninit ptr bs.length) (block ptr bs.length))

/-- Reclaim a `Vec`-shaped buffer (initialized prefix `bs` + uninit tail `req - bs.length`) into
`ptsToUninit ptr req ∗ block ptr req` for any abstract block predicate `block`. -/
theorem reclaim_vec_prefix_gen (block : BitVec 64 → Nat → SepProp)
    {ptr : BitVec 64} {bs : List (BitVec 8)} {req : Nat}
    (hle : bs.length ≤ req) (hbound : req ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length) ∗
      block ptr req) ⊢
      |==> (ptsToUninit ptr req ∗ block ptr req) := by
  have h1 :
      (ptsTo ptr .full bs ∗
        (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length) ∗
          block ptr req)) ⊢
      |==> (ptsToUninit ptr bs.length ∗
        (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (req - bs.length) ∗
          block ptr req)) :=
    Entails.trans
      (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs))
      (bupd_frame_r (ptsToUninit ptr bs.length) _)
  refine Entails.trans h1 (bupd_mono ?_)
  rw [← sepConj_assoc]
  have hadd_le : bs.length + (req - bs.length) ≤ 2 ^ 64 := by omega
  rw [← ptsToUninit_add hadd_le]
  have heq : bs.length + (req - bs.length) = req := by omega
  rw [heq]
  exact Entails.rfl

/-! ## 4. Generic Cost Accumulators -/

/-- Zero-guarded per-allocation cost (`0` when `req = 0`, `cost req` otherwise). -/
@[expose] def optAllocCost (cost : Nat → Nat) (req : Nat) : Nat :=
  if req = 0 then 0 else cost req

/-- Sum of `optAllocCost cost r` across a list of byte-request sizes. -/
@[expose] def listAllocCost (cost : Nat → Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => optAllocCost cost r + listAllocCost cost rs

theorem listAllocCost_nil (cost : Nat → Nat) : listAllocCost cost [] = 0 := rfl

theorem listAllocCost_cons (cost : Nat → Nat) (r : Nat) (rs : List Nat) :
    listAllocCost cost (r :: rs) = optAllocCost cost r + listAllocCost cost rs := rfl

theorem listAllocCost_append (cost : Nat → Nat) :
    ∀ xs ys : List Nat, listAllocCost cost (xs ++ ys) = listAllocCost cost xs + listAllocCost cost ys
  | [], _ => by simp [listAllocCost]
  | r :: xs, ys => by simp [listAllocCost, listAllocCost_append cost xs ys, Nat.add_assoc]

theorem listAllocCost_mono {c1 c2 : Nat → Nat} (h : ∀ r, 1 ≤ r → c1 r ≤ c2 r) :
    ∀ rs : List Nat, listAllocCost c1 rs ≤ listAllocCost c2 rs
  | [] => Nat.le_refl 0
  | r :: rs => by
    simp only [listAllocCost, optAllocCost]
    have hrest := listAllocCost_mono h rs
    by_cases hr : r = 0
    · simp only [hr, ↓reduceIte]; omega
    · simp only [hr, ↓reduceIte]; have := h r (by omega); omega

end LibsignalBinary.Proofs.Common.AllocIfaceDefs
