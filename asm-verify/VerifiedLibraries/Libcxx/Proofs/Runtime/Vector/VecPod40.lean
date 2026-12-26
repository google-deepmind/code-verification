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
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.Atoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import VerifiedLibraries.Libcxx.Generated.VecPod40EmplaceBackDecomp
import VerifiedLibraries.Libcxx.Generated.VecPod40EmplaceBackEhDecomp

/-!
# LLVM 22 `libc++` 40-Byte POD `std::__1::vector<T>::emplace_back` Slow-Path Proofs

Placement-generic and allocator-parametric ProofLib V5 Tier 0 (`MidProg`) proofs for arbitrary
40-byte trivially-copyable POD element types `α` over `CxxVecAtPtr` + `CxxElemsAt`, covering both
`-fno-exceptions` (`vecPod40EmplaceBackCanonAtom`) and `-fexceptions`
(`vecPod40EmplaceBackEhCanonAtom`, including section-local `__throw_length_error` relocations via
`isVecPod40EmplaceBackEhLocalThrowAtom`):

- Both variants (`256` B / `64` insns, `frameSize = 80`) share identical L2 IR from block 1 onward
  (`vecPod40EmplaceBack_l2.blocks.drop 1 = vecPod40EmplaceBackEh_l2.blocks.drop 1`), so the main
  `MidProg` proof (allocation via `_Znwm`, 40-byte SIMD/scalar element copy, `memcpy`, header
  update, conditional `_ZdlPvm`, and output-end store) is verified once and shared across both
  templates.
- Exports live-site veneer predicates (`0x90`, `0xbc`, `0xd4`; dead throw sites `0xf8`, `0xfc`
  unconstrained), `FnSpecAt` / `AbiCallOk` theorems for both live-only veneers and full
  `AtomVeneersLoaded`, and budgeted `CxxAbiIface` specializations.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Generated.VecPod40EmplaceBackDecomp
open VerifiedLibraries.Libcxx.Generated.VecPod40EmplaceBackEhDecomp

/-! ## 1. Growth Capacity, Flat-POD Element Representation, & Live Veneers -/

public section

/-- Half-max capacity threshold (`0x0333333333333333`) for 40-byte POD `std::__1::vector<T>`
    doubling without saturating to `max_size()` or overflowing signed byte offsets. -/
@[expose] def vecPod40HalfCap : Nat := 0x0333333333333333

/-- New element capacity chosen by LLVM 22 `libc++` 40-byte POD `std::vector<T>::emplace_back`
    slow-path growth (`max (2 * cap) (len + 1)`). -/
@[expose] def vecPod40NewCap (cap len : Nat) : Nat :=
  Nat.max (2 * cap) (len + 1)

/-- Canonical 40-byte flat-POD element representation backed by `elemBytes : α → List (BitVec 8)`. -/
@[expose] def pod40ElemRep {α : Type} (elemBytes : α → List (BitVec 8))
    (p : BitVec 64) (a : α) : SepProp :=
  ptsTo p .full (elemBytes a)

theorem flatMap_length_pod40 {α : Type} {elemBytes : α → List (BitVec 8)}
    {xs : List α} (hLen : ∀ a ∈ xs, (elemBytes a).length = 40) :
    (xs.flatMap elemBytes).length = 40 * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hx : (elemBytes x).length = 40 := hLen x (List.mem_cons_self ..)
      have hrest : ∀ a ∈ rest, (elemBytes a).length = 40 :=
        fun a ha => hLen a (List.mem_cons_of_mem x ha)
      simp only [List.flatMap_cons, List.length_append, hx, ih hrest, List.length_cons]
      omega

/-- Collapse a 40-byte POD `CxxElemsAt 40 elemRep` array into a single contiguous `ptsTo` slice. -/
theorem cxxElemsAt_pod40_to_ptsTo {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    {xs : List α} (hLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (ptr : BitVec 64) (hbnd : ptr.toNat + 40 * xs.length ≤ 2 ^ 64) :
    CxxElemsAt 40 elemRep ptr xs ⊢ ptsTo ptr .full (xs.flatMap elemBytes) := by
  induction xs generalizing ptr with
  | nil =>
      simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]
      exact Entails.rfl
  | cons x rest ih =>
      simp only [List.length_cons] at hbnd
      simp only [CxxElemsAt, List.flatMap_cons]
      have hxLen : (elemBytes x).length = 40 := hLen x (List.mem_cons_self ..)
      have hRestLen : ∀ a ∈ rest, (elemBytes a).length = 40 :=
        fun a ha => hLen a (List.mem_cons_of_mem x ha)
      have hRestTo : ∀ p a, a ∈ rest → p.toNat + 40 ≤ 2 ^ 64 →
          elemRep p a ⊢ ptsTo p .full (elemBytes a) :=
        fun p a ha h => hTo p a (List.mem_cons_of_mem x ha) h
      have hRest : CxxElemsAt 40 elemRep (ptr + BitVec.ofNat 64 40) rest ⊢
          ptsTo (ptr + BitVec.ofNat 64 40) .full (rest.flatMap elemBytes) := by
        cases rest with
        | nil => simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]; exact Entails.rfl
        | cons y ys =>
            refine ih hRestLen hRestTo (ptr + BitVec.ofNat 64 40) ?_
            simp only [List.length_cons] at hbnd ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 40 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            omega
      refine Entails.trans (sepConj_mono (hTo ptr x (List.mem_cons_self ..) (by omega)) hRest) ?_
      have hApp := ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := elemBytes x) (bs2 := rest.flatMap elemBytes)
        (by rw [hxLen, flatMap_length_pod40 hRestLen]; omega)
      rw [hxLen] at hApp
      exact Entails.of_eq hApp.symm

/-- Expand a contiguous `ptsTo` byte slice into a 40-byte POD `CxxElemsAt 40 elemRep` array. -/
theorem ptsTo_to_cxxElemsAt_pod40 {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    {xs : List α} (hLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hFrom : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (ptr : BitVec 64) (hbnd : ptr.toNat + 40 * xs.length ≤ 2 ^ 64) :
    ptsTo ptr .full (xs.flatMap elemBytes) ⊢ CxxElemsAt 40 elemRep ptr xs := by
  induction xs generalizing ptr with
  | nil =>
      simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]
      exact Entails.rfl
  | cons x rest ih =>
      simp only [List.length_cons] at hbnd
      simp only [CxxElemsAt, List.flatMap_cons]
      have hxLen : (elemBytes x).length = 40 := hLen x (List.mem_cons_self ..)
      have hRestLen : ∀ a ∈ rest, (elemBytes a).length = 40 :=
        fun a ha => hLen a (List.mem_cons_of_mem x ha)
      have hRestFrom : ∀ p a, a ∈ rest → p.toNat + 40 ≤ 2 ^ 64 →
          ptsTo p .full (elemBytes a) ⊢ elemRep p a :=
        fun p a ha h => hFrom p a (List.mem_cons_of_mem x ha) h
      have hApp := ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := elemBytes x) (bs2 := rest.flatMap elemBytes)
        (by rw [hxLen, flatMap_length_pod40 hRestLen]; omega)
      rw [hxLen] at hApp
      have hRest : ptsTo (ptr + BitVec.ofNat 64 40) .full (rest.flatMap elemBytes) ⊢
          CxxElemsAt 40 elemRep (ptr + BitVec.ofNat 64 40) rest := by
        cases rest with
        | nil => simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]; exact Entails.rfl
        | cons y ys =>
            refine ih hRestLen hRestFrom (ptr + BitVec.ofNat 64 40) ?_
            simp only [List.length_cons] at hbnd ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 40 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            omega
      exact Entails.trans (Entails.of_eq hApp)
        (sepConj_mono (hFrom ptr x (List.mem_cons_self ..) (by omega)) hRest)

/-- Persistent bundle asserting that any linker range-extension veneers at the live call sites
    (`0x90` `_Znwm`, `0xbc` `memcpy`, `0xd4` `_ZdlPvm`) of a `vecPod40EmplaceBack` atom `real`
    are 4-byte aligned and loaded in executable memory. Dead throw sites (`0xf8`, `0xfc`) are
    unconstrained. -/
@[expose] def VecPod40EmplaceBackLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x90 ∨ r.offset = 0xbc ∨ r.offset = 0xd4) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecPod40EmplaceBackLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecPod40EmplaceBackLiveVeneersLoaded real pl) := by
  unfold VecPod40EmplaceBackLiveVeneersLoaded
  infer_instance

/-- Discharge `VecPod40EmplaceBackLiveVeneersLoaded` from `veneerAt = none` at the 3 live sites
    (`0x90`, `0xbc`, `0xd4`), leaving dead throw offsets (`0xf8`, `0xfc`) unconstrained. -/
theorem vecPod40EmplaceBackLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h90 : pl.veneerAt real.id 0x90 = none)
    (hbc : pl.veneerAt real.id 0xbc = none)
    (hd4 : pl.veneerAt real.id 0xd4 = none) :
    emp ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl := by
  unfold VecPod40EmplaceBackLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h | h
  · rw [h, h90] at hVen; cases hVen
  · rw [h, hbc] at hVen; cases hVen
  · rw [h, hd4] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `VecPod40EmplaceBackLiveVeneersLoaded real pl`. -/
theorem vecPod40EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl := by
  unfold AtomVeneersLoaded VecPod40EmplaceBackLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, _, hVen⟩ => ?_
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       pl.veneerAt real.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
       pl.veneerAt real.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) :=
    Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hVen⟩)) (sepImp_mp _ _)))

/-! ## 2. Parametric Callee & `emplace_back` Specifications -/

/-- Abstract allocator `_Znwm(reqBytes)` contract parameterized over arbitrary allocator states
    `(allocPre, allocMid)` and ownership predicate `block`. -/
@[expose] def vecPod40NewSpec (allocPre allocMid : SepProp)
    (block : BitVec 64 → Nat → SepProp) (reqBytes newStack : Nat) : AbiSpec where
  stackNeed := newStack
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 reqBytes⌝ ∗ allocPre
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat + reqBytes < 2 ^ 63⌝ ∗
    ptsToUninit ptr reqBytes ∗
    block ptr reqBytes ∗
    allocMid

#derive_abi_frames vecPod40NewSpec

/-- Abstract allocator `_ZdlPvm(oldBuf, oldBytes)` contract parameterized over arbitrary allocator
    states `(allocMid, allocPost)` and ownership predicate `block`. -/
@[expose] def vecPod40DeleteSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64)
    (oldBytes deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = oldBuf ∧ rb.x1 = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
    ptsToUninit oldBuf oldBytes ∗
    block oldBuf oldBytes ∗
    allocMid
  post := fun _ _ => allocPost

#derive_abi_frames vecPod40DeleteSpec

/-- Parametric AAPCS64 `AbiSpec` for LLVM 22 40-byte POD `std::__1::vector<T>::emplace_back`
    slow-path growth lambda (`vecPod40EmplaceBackCanonAtom` / `vecPod40EmplaceBackEhCanonAtom`,
    `64` insns, `stackNeed := 80 + max newStack deleteStack`).
    The closure at `closurePtr` holds `{ T** __end_slot; const T* __arg; vector<T>* __this; }`. -/
@[expose] def vecPod40EmplaceBackSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧ cap < vecPod40HalfCap⌝ ∗
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsToU64 endSlotPtr .full oldEndVal ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    CxxVecAtPtr block 40 elemRep vecPtr cap oldBuf xs ∗
    allocPre
  post := fun _ _ =>
    let newCap := vecPod40NewCap cap xs.length
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    (∃ₛ newBuf : BitVec 64,
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1))) ∗
      CxxVecAtPtr block 40 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
    (if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod40EmplaceBackSpec

/-- V2 `CallSpec` (1 GPR arg, void return) corresponding to `vecPod40EmplaceBackSpec`. -/
@[expose] def vecPod40EmplaceBackCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (vecPod40EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      newStack deleteStack)

end -- public section

/-! ## 3. Private V5 Environment, NoEh/Eh Block-1 Sharing, & `MidProg` Proof -/

private def emplace40Prog : MidProg :=
  MidProg.add MidProg.empty 3 { fn := vecPod40EmplaceBack_l2, cc := 0 }

private def emplace40EhProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := vecPod40EmplaceBackEh_l2, cc := 0 }

private def emplace40SymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr "_Znwm"
  else if s == 1 then pl.symAddr "memcpy"
  else if s == 2 then pl.symAddr "_ZdlPvm"
  else entry

private def emplace40StackOf (newStack deleteStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then newStack
  else if s == 1 then 0
  else if s == 2 then deleteStack
  else 80 + Nat.max newStack deleteStack

private theorem emplace40_ccEntries_eq_eh :
    vecPod40EmplaceBack_ccEntries = vecPod40EmplaceBackEh_ccEntries := by decide

private theorem emplace40_ccTable_eq_eh :
    vecPod40EmplaceBack_ccTable = vecPod40EmplaceBackEh_ccTable := by
  unfold vecPod40EmplaceBack_ccTable vecPod40EmplaceBackEh_ccTable
  rw [emplace40_ccEntries_eq_eh]

private theorem emplace40_l2_blocks_drop1 :
    vecPod40EmplaceBack_l2.blocks.drop 1 = vecPod40EmplaceBackEh_l2.blocks.drop 1 := by
  decide +kernel

private theorem emplace40_cc0 :
    vecPod40EmplaceBack_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem emplace40_cc1 :
    vecPod40EmplaceBack_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem emplace40_cc2 :
    vecPod40EmplaceBack_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem emplace40_cc3 :
    vecPod40EmplaceBack_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem emplace40_cc_eq :
    vecPod40EmplaceBack_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem emplace40Eh_cc_eq :
    vecPod40EmplaceBackEh_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem emplace40_frame_eq :
    vecPod40EmplaceBack_hints.frameSize = 80 := by decide

private theorem emplace40Eh_frame_eq :
    vecPod40EmplaceBackEh_hints.frameSize = 80 := by decide

private theorem emplace40_noTls :
    fnUsesTlsBase vecPod40EmplaceBack_l1 = false := by decide

private theorem emplace40Eh_noTls :
    fnUsesTlsBase vecPod40EmplaceBackEh_l1 = false := by decide

private def termTargetsNonZero : Term → Bool
  | .br t _ => t != 0
  | .condBr _ t _ f _ => t != 0 && f != 0
  | .switch _ _ _ => false
  | .ret _ | .tailCall _ _ _ | .tailCallInd _ _ _ | .unreachable => true

private theorem emplace40_drop1_targets_nonzero :
    (vecPod40EmplaceBack_l2.blocks.drop 1).all (fun blk => termTargetsNonZero blk.term) = true := by
  decide

private theorem wpTerm_mono_nonzero
    {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {blkId : BlockId} {Φ Ψ : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp}
    (hJump : ∀ b vs, b ≠ 0 → Φ b vs ⊢ Ψ b vs)
    {t : Term} (ht : termTargetsNonZero t = true) (env : List Val) :
    wpTerm (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased
      ext blkId Φ post tailPost t env ⊢
      wpTerm (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased
        ext blkId Ψ post tailPost t env := by
  cases t with
  | br tgt args =>
      simp only [termTargetsNonZero, bne_iff_ne] at ht
      exact hJump tgt _ ht
  | condBr c t1 a1 t2 a2 =>
      simp only [termTargetsNonZero, Bool.and_eq_true, bne_iff_ne] at ht
      simp only [wpTerm]
      refine sepConj_mono_right _ ?_
      split
      · exact hJump t1 _ ht.1
      · exact hJump t2 _ ht.2
  | switch _ _ _ => simp [termTargetsNonZero] at ht
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable =>
      exact Entails.rfl

private theorem wpBlockTerm_noeh_to_eh
    {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {b : BlockId} {args : List Val} (hb : b ≠ 0) :
    wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg
      vecPod40EmplaceBack_l2 ab post tailPost (fun o _ => onExit o) b args ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)) .erased ext cfg
      vecPod40EmplaceBackEh_l2 ab post tailPost (fun o _ => onExit o) b args := by
  let A := progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o)
  let Φ : BlockId → List Val → SepProp := fun b' vs =>
    if b' = 0 then ⌜True⌝
    else wpBlockTerm A .erased ext cfg vecPod40EmplaceBackEh_l2 ab post tailPost
      (fun o _ => onExit o) b' vs
  have hInd : wpBlockTerm A .erased ext cfg vecPod40EmplaceBack_l2 ab post tailPost
      (fun o _ => onExit o) b args ⊢ Φ b args := by
    refine wpBlockTerm_ind A .erased ext cfg vecPod40EmplaceBack_l2 ab post tailPost
      (fun o _ => onExit o) Φ ?_ b args
    intro b' vs
    by_cases h0 : b' = 0
    · simp only [Φ, h0, ↓reduceIte]
      exact Entails.trans (affine_elim _) (pure_intro trivial)
    · simp only [Φ, h0, ↓reduceIte]
      obtain ⟨k, rfl⟩ : ∃ k, b' = k + 1 := Nat.exists_eq_succ_of_ne_zero h0
      have hBlkEq : vecPod40EmplaceBack_l2.blocks[k + 1]? =
          vecPod40EmplaceBackEh_l2.blocks[k + 1]? := by
        have h1 : (vecPod40EmplaceBack_l2.blocks.drop 1)[k]? =
            (vecPod40EmplaceBackEh_l2.blocks.drop 1)[k]? := by
          rw [emplace40_l2_blocks_drop1]
        simpa [List.getElem?_drop, Nat.add_comm] using h1
      refine Entails.trans ?_ (wpBlockTerm_unfold A .erased ext cfg vecPod40EmplaceBackEh_l2
        ab post tailPost (fun o _ => onExit o) (k + 1) vs)
      unfold wpBlockStep
      rw [← hBlkEq]
      cases hBlk : vecPod40EmplaceBack_l2.blocks[k + 1]? with
      | none => exact Entails.rfl
      | some blk =>
          have hMemDrop : blk ∈ vecPod40EmplaceBack_l2.blocks.drop 1 := by
            have hGet : (vecPod40EmplaceBack_l2.blocks.drop 1)[k]? = some blk := by
              simpa [List.getElem?_drop, Nat.add_comm] using hBlk
            exact List.mem_of_getElem? hGet
          have hNz : termTargetsNonZero blk.term = true :=
            List.all_eq_true.mp emplace40_drop1_targets_nonzero blk hMemDrop
          refine sepConj_mono_right _ (wpOps_mono A .erased ext cfg ab (fun _ _ h => h) blk.ops
            vs.reverse fun env' => wpTerm_mono_nonzero (fun t vs' ht => ?_) hNz env')
          simp only [ht, ↓reduceIte]
          exact Entails.rfl
  simpa only [Φ, hb, ↓reduceIte] using hInd

private def newV4Spec40 (allocPre allocMid : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun
      | [reqBv] => ⌜reqBv = BitVec.ofNat 64 reqBytes⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat + reqBytes < 2 ^ 63⌝ ∗
        ptsToUninit ptr reqBytes ∗
        block ptr reqBytes ∗
        allocMid
      | _ => ⌜False⌝)

private def memcpyV4Spec40 (slice : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun
      | [dst, src, len] =>
        ⌜slice.length = len.toNat ∧
          dst.toNat + len.toNat ≤ 2 ^ 64 ∧
          src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst len.toNat ∗
        ptsTo src .full slice
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dst, src, _], [ret] =>
        ptsTo dst .full slice ∗
        ptsTo src .full slice ∗
        ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private def delV4Spec40 (allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (oldBuf : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun
      | [p, sz] =>
        ⌜cap ≠ 0 ∧ p = oldBuf ∧ sz = BitVec.ofNat 64 (40 * cap) ∧ oldBuf ≠ 0#64⌝ ∗
        ptsToUninit oldBuf (40 * cap) ∗
        block oldBuf (40 * cap) ∗
        allocMid
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [] => allocPost
      | _ => ⌜False⌝)

private def emplace40Ext (pl : LinkPlacement) (entry : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (emplace40SymAddr pl entry) vecPod40EmplaceBack_ccTable
  let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1 (newV4Spec40 allocPre allocMid block reqBytes)
  let e2 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e1 1 2 (memcpyV4Spec40 slice)
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall e2 2 3 (delV4Spec40 allocMid allocPost block cap oldBuf)

/-! ### 3a. Private 40-Byte Arithmetic & Split/Join Helpers -/

private theorem bv64_add_sub_cancel40 (a b : BitVec 64) : a + b - a = b := by bv_omega

private theorem bv64_newBuf_add40 (newBuf : BitVec 64) (len : Nat) :
    newBuf + BitVec.ofNat 64 (40 * len) + 40#64 =
      newBuf + BitVec.ofNat 64 (40 * (len + 1)) := by
  bv_omega

private theorem ptsTo_split_16_16_8 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : bs.length = 40) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take 16) ∗
       ptsTo (p + 16#64) dq ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) dq (bs.drop 32)) := by
  have h1 : bs = bs.take 16 ++ ((bs.drop 16).take 16 ++ bs.drop 32) := by
    have ha := List.take_append_drop 16 (bs.drop 16); rw [List.drop_drop] at ha; simp [ha]
  have hl1 : (bs.take 16).length = 16 := by simp [h]
  have hl2 : ((bs.drop 16).take 16).length = 16 := by simp [h]
  have hl3 : (bs.drop 32).length = 8 := by simp [h]
  have hp1 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16)
    (bs2 := (bs.drop 16).take 16 ++ bs.drop 32) (by simp [hl1, hl2, hl3])
  have hp2 := ptsTo_append (addr := p + 16#64) (dq := dq) (bs1 := (bs.drop 16).take 16)
    (bs2 := bs.drop 32) (by simp [hl2, hl3])
  rw [← h1, hl1] at hp1
  rw [hl2, show p + 16#64 + 16#64 = p + 32#64 by bv_omega] at hp2
  rw [hp1, hp2]

private theorem ptsToUninit_split_16_16_8 (p : BitVec 64) :
    ptsToUninit p 40 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 16) (n := 24) (by omega)
  have h2 := ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 8) (by omega)
  rw [show p + 16#64 + 16#64 = p + 32#64 by bv_omega] at h2
  rw [h1, h2]

private theorem asr3_mul40_eq_mul5 (n : Nat) (hn : 40 * n < 2 ^ 63) :
    (BitVec.ofNat 64 (40 * n)).sshiftRight 3 = BitVec.ofNat 64 (5 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight, BitVec.msb_eq_decide]
  have hmod : (BitVec.ofNat 64 (40 * n)).toNat = 40 * n := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 40 * n < 2 ^ 64 by omega)]
  have hmsb : decide (2 ^ (64 - 1) ≤ (BitVec.ofNat 64 (40 * n)).toNat) = false := by
    rw [hmod, decide_eq_false_iff_not]; omega
  rw [hmsb, hmod]
  simp [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show 5 * n < 2 ^ 64 by omega)]
  omega

private theorem mul5_inv_mod64 (n : Nat) :
    BitVec.ofNat 64 (5 * n) * 0xcccccccccccccccd#64 = BitVec.ofNat 64 n := by
  have h5 : (5#64 : BitVec 64) * 0xcccccccccccccccd#64 = 1#64 := by decide
  have hmul : BitVec.ofNat 64 (5 * n) = BitVec.ofNat 64 n * 5#64 := by
    rw [Nat.mul_comm, BitVec.ofNat_mul]
  rw [hmul, BitVec.mul_assoc, h5, BitVec.mul_one]

private theorem add_lsl2_lsl3_eq_mul40 (n : Nat) :
    ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 2)) <<< 3) = BitVec.ofNat 64 (40 * n) := by
  have h1 : (BitVec.ofNat 64 n <<< 2) = BitVec.ofNat 64 (4 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mul_comm]
  have h2 : BitVec.ofNat 64 n + BitVec.ofNat 64 (4 * n) = BitVec.ofNat 64 (5 * n) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have h3 : (BitVec.ofNat 64 (5 * n) <<< 3) = BitVec.ofNat 64 (40 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [show 5 * n * 8 = 40 * n by omega]
  rw [h1, h2, h3]

/-! ### 3b. Shared MidProg WP Proof (B1–B4) & NoEh/Eh Entry Points -/

private theorem emplace40_wp_b1
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {prog : MidProg} {ab : AllocaId → BitVec 64}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hVec : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hLenLe : xs.length ≤ cap)
    (hCap0 : cap = 0 → xs = [] ∧ oldBuf = 0#64)
    (hCapNz : cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 40 * cap < 2 ^ 63)
    (hCapLt : cap < vecPod40HalfCap)
    (hProg0 : prog.fns 0 = none) (hProg1 : prog.fns 1 = none) (hProg2 : prog.fns 2 = none) :
    let post : List Val → SepProp := fun rets =>
      match rets with
      | [] =>
        ptsToU64 closurePtr dqClos endSlotPtr ∗
        ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
        ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
        ptsTo argPtr dqArg (elemBytes newElem) ∗
        (∃ₛ newBuf : BitVec 64,
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1))) ∗
          CxxVecAtPtr block 40 elemRep vecPtr (vecPod40NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
        (if cap = 0 then allocMid else allocPost)
      | _ => ⌜False⌝
    (ptsToU64 closurePtr dqClos endSlotPtr ∗
      ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
      ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
      ptsToU64 endSlotPtr .full oldEndVal ∗
      ptsTo argPtr dqArg (elemBytes newElem) ∗
      ptsToU64 vecPtr .full oldBuf ∗
      ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (40 * xs.length)) ∗
      ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (40 * cap)) ∗
      allocPre ∗
      ptsTo oldBuf .full (xs.flatMap elemBytes) ∗
      (if cap = 0 then emp
       else ptsToUninit (oldBuf + BitVec.ofNat 64 (40 * xs.length)) (40 * (cap - xs.length)) ∗
         block oldBuf (40 * cap))) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased prog
          (emplace40Ext pl entry allocPre allocMid allocPost block
            (40 * vecPod40NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased
        (emplace40Ext pl entry allocPre allocMid allocPost block
          (40 * vecPod40NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf)
        { tlsBase := 0#64 } vecPod40EmplaceBack_l2 ab post post (fun o _ => onExit o) 1
        [.int .w64 closurePtr, .int .w64 0x0666666666666666#64,
         .int .w64 (BitVec.ofNat 64 (xs.length + 1)),
         .int .w64 0xcccccccccccccccd#64, .int .w64 oldBuf,
         .int .w64 (BitVec.ofNat 64 (40 * xs.length)), .int .w64 vecPtr] := by
  intro post
  have hCapHalf : cap < 0x0333333333333333 := hCapLt
  have h40Cap63 : 40 * cap < 2 ^ 63 := by omega
  let newCap := vecPod40NewCap cap xs.length
  have hNewCapGe : xs.length + 1 ≤ newCap := Nat.le_max_right _ _
  have hNewCapLt : newCap < 0x0666666666666666 :=
    Nat.max_lt.mpr ⟨by omega, by omega⟩
  have hSubCap : oldBuf + BitVec.ofNat 64 (40 * cap) - oldBuf = BitVec.ofNat 64 (40 * cap) :=
    bv64_add_sub_cancel40 _ _
  have hCapDec : (BitVec.ofNat 64 (40 * cap)).sshiftRight 3 * 0xcccccccccccccccd#64 =
      BitVec.ofNat 64 cap := by
    rw [asr3_mul40_eq_mul5 cap h40Cap63, mul5_inv_mod64 cap]
  have h2Cap : BitVec.ofNat 64 cap <<< 1 = BitVec.ofNat 64 (2 * cap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 * cap < 2 ^ 64 by omega)]
    rw [show cap * 2 ^ 1 = 2 * cap by omega, Nat.mod_eq_of_lt (by omega)]
  have hCapUltHalf : (BitVec.ofNat 64 cap).ult 0x0333333333333333#64 = true := by
    rw [BitVec.ult]; simp only [decide_eq_true_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega)]
    change cap < 0x0333333333333333; omega
  have hCapSel :
      (if (BitVec.ofNat 64 (xs.length + 1)).ult (BitVec.ofNat 64 (2 * cap)) = true
       then BitVec.ofNat 64 (2 * cap) else BitVec.ofNat 64 (xs.length + 1)) =
      BitVec.ofNat 64 newCap := by
    unfold newCap vecPod40NewCap
    by_cases hlt : xs.length + 1 < 2 * cap
    · have hbv : (BitVec.ofNat 64 (xs.length + 1)).ult (BitVec.ofNat 64 (2 * cap)) = true := by
        rw [BitVec.ult]; simp only [decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show xs.length + 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 2 * cap < 2 ^ 64 by omega)]; exact hlt
      rw [hbv]; simp only [↓reduceIte, Nat.max_eq_left (by omega : xs.length + 1 ≤ 2 * cap)]
    · have hbv : (BitVec.ofNat 64 (xs.length + 1)).ult (BitVec.ofNat 64 (2 * cap)) = false := by
        rw [BitVec.ult]; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show xs.length + 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 2 * cap < 2 ^ 64 by omega)]; exact hlt
      rw [hbv]; simp only [Bool.false_eq_true, ↓reduceIte,
        Nat.max_eq_right (by omega : 2 * cap ≤ xs.length + 1)]
  have hNewNotGt : (0x0666666666666666#64 : BitVec 64).ult (BitVec.ofNat 64 newCap) = false := by
    rw [BitVec.ult]; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show newCap < 2 ^ 64 by omega)]
    change ¬ (0x0666666666666666 < newCap); omega
  -- B1: load vec[16], compute newCap = max (2*cap) (len+1), branch to B2
  prog_steps_block
  rw [hSubCap, hCapDec, h2Cap, hCapSel, hCapUltHalf]
  simp only [↓reduceIte]
  rw [hNewNotGt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- B2: load argPtr from closurePtr+8, compute 40 * newCap, call _Znwm
  prog_steps_block
  rw [add_lsl2_lsl3_eq_mul40]
  prog_ext_call! => newBuf
  ipm enter as [[pure hNewBnd, hNewUninit, hNewBlk, hAllocMid], hRest]
  rcases hNewBnd with ⟨hNewNe, hNewLt63⟩
  have hLenToNat : (BitVec.ofNat 64 (40 * xs.length)).toNat = 40 * xs.length := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hSplitNew : ptsToUninit newBuf (40 * newCap) =
      (ptsToUninit newBuf (BitVec.ofNat 64 (40 * xs.length)).toNat ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (40 * xs.length)) 16 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (40 * xs.length) + 16#64) 16 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (40 * xs.length) + 32#64) 8 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1))) (40 * (newCap - (xs.length + 1)))) := by
    rw [hLenToNat]
    have h1 := ptsToUninit_add (addr := newBuf) (m := 40 * xs.length)
      (n := 40 + 40 * (newCap - (xs.length + 1))) (by omega)
    have h2 := ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (40 * xs.length))
      (m := 40) (n := 40 * (newCap - (xs.length + 1))) (by omega)
    have hSum : 40 * xs.length + (40 + 40 * (newCap - (xs.length + 1))) = 40 * newCap := by omega
    rw [hSum] at h1
    rw [bv64_newBuf_add40] at h2
    rw [h1, h2, ptsToUninit_split_16_16_8]
    sep_perm
  ipm have [hNewPre, hNewS0, hNewS16, hNewS32, hNewSpare] consuming hNewUninit by (Entails.of_eq hSplitNew)
  ipm exit
  -- Split argPtr's 40 bytes into 16 + 16 + 8 for ldp q0,q1 + ldr x9
  sep_rw [ptsTo_split_16_16_8 hNewLen]
  have hNewLen0 : ((elemBytes newElem).take 16).length = 16 := by simp [hNewLen]
  have hNewLen16 : (((elemBytes newElem).drop 16).take 16).length = 16 := by simp [hNewLen]
  have hNewLen32 : ((elemBytes newElem).drop 32).length = 8 := by simp [hNewLen]
  prog_steps_block
  have hTake0 : (((elemBytes newElem).take 16).drop 0).take MemW.w128.bytes =
      (elemBytes newElem).take 16 := by
    rw [List.drop_zero]; exact List.take_of_length_le (by simp [MemW.bytes, hNewLen0])
  have hTake16 : ((((elemBytes newElem).drop 16).take 16).drop 0).take MemW.w128.bytes =
      ((elemBytes newElem).drop 16).take 16 := by
    rw [List.drop_zero]; exact List.take_of_length_le (by simp [MemW.bytes, hNewLen16])
  have hTake32 : (((elemBytes newElem).drop 32).drop 0).take MemW.w64.bytes =
      (elemBytes newElem).drop 32 := by
    rw [List.drop_zero]; exact List.take_of_length_le (by simp [MemW.bytes, hNewLen32])
  rw [hTake0, hTake16, hTake32,
    Val.encodeLE_decodeLE .w128 hNewLen0,
    Val.encodeLE_decodeLE .w128 hNewLen16,
    Val.encodeLE_decodeLE .w64 hNewLen32,
    bv64_newBuf_add40 newBuf xs.length]
  have hJoinArg :
      (ptsTo argPtr dqArg ((elemBytes newElem).take 16) ∗
       ptsTo (argPtr + 16#64) dqArg (((elemBytes newElem).drop 16).take 16) ∗
       ptsTo (argPtr + 32#64) dqArg ((elemBytes newElem).drop 32)) =
      ptsTo argPtr dqArg (elemBytes newElem) :=
    (ptsTo_split_16_16_8 (p := argPtr) (dq := dqArg) hNewLen).symm
  have hJoinNewVal :
      (ptsTo (newBuf + BitVec.ofNat 64 (40 * xs.length)) .full ((elemBytes newElem).take 16) ∗
       ptsTo (newBuf + BitVec.ofNat 64 (40 * xs.length) + 16#64) .full (((elemBytes newElem).drop 16).take 16) ∗
       ptsTo (newBuf + BitVec.ofNat 64 (40 * xs.length) + 32#64) .full ((elemBytes newElem).drop 32)) =
      ptsTo (newBuf + BitVec.ofNat 64 (40 * xs.length)) .full (elemBytes newElem) :=
    (ptsTo_split_16_16_8 (p := newBuf + BitVec.ofNat 64 (40 * xs.length)) (dq := .full) hNewLen).symm
  have hOldBnd : oldBuf.toNat + 40 * xs.length ≤ 2 ^ 64 := by
    by_cases h0 : cap = 0
    · obtain ⟨hxs0, hbuf0⟩ := hCap0 h0
      subst hxs0; subst hbuf0; simp
    · obtain ⟨_, hlt63⟩ := hCapNz h0
      have : 40 * xs.length ≤ 40 * cap := Nat.mul_le_mul_left 40 hLenLe
      omega
  have hMcPre :
      (xs.flatMap elemBytes).length = (BitVec.ofNat 64 (40 * xs.length)).toNat ∧
      newBuf.toNat + (BitVec.ofNat 64 (40 * xs.length)).toNat ≤ 2 ^ 64 ∧
      oldBuf.toNat + (BitVec.ofNat 64 (40 * xs.length)).toNat ≤ 2 ^ 64 := by
    rw [hLenToNat, flatMap_length_pod40 hXsLen]
    exact ⟨rfl, by omega, hOldBnd⟩
  prog_ext_call! => _mcRet
  prog_steps_block
  by_cases h0 : cap = 0
  · obtain ⟨hxs0, hbuf0⟩ := hCap0 h0
    subst h0; subst hxs0; subst hbuf0
    simp only [beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    have hNewElems :
        ptsTo newBuf .full (elemBytes newElem) ⊢
        CxxElemsAt 40 elemRep newBuf [newElem] := by
      rw [cxxElemsAt_singleton]
      exact hElemFrom newBuf newElem (List.mem_cons_self ..) (by omega)
    change _ ⊢ _
    dsimp only [post, Val.encodeLE, Val.as64, newCap]
    unfold CxxVecAtPtr CxxVecBufOwn
    simp only [List.nil_append, List.length_singleton, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.flatMap_nil, ptsTo_nil, Nat.zero_add]
    have hCap1 : vecPod40NewCap 0 0 = 1 := rfl
    simp only [hCap1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, Nat.mul_zero,
      Nat.mul_one]
    have hEndEq : ptsTo endSlotPtr .full (leBytes64 (newBuf + BitVec.ofNat 64 40)) =
        ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 40) := rfl
    have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
    have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 40)) =
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 40) := rfl
    have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 40)) =
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 40) := rfl
    have hPureNew : (1 : Nat) ≤ 1 ∧ newBuf ≠ 0#64 ∧ newBuf.toNat + 40 < 2 ^ 63 := by
      simp only [List.length_nil, hCap1, Nat.mul_one] at hNewLt63
      exact ⟨Nat.le_refl 1, hNewNe, hNewLt63⟩
    have hJoinNewVal0 :
        (ptsTo newBuf .full ((elemBytes newElem).take 16) ∗
         ptsTo (newBuf + 16#64) .full (((elemBytes newElem).drop 16).take 16) ∗
         ptsTo (newBuf + 32#64) .full ((elemBytes newElem).drop 32)) =
        ptsTo newBuf .full (elemBytes newElem) :=
      (ptsTo_split_16_16_8 (p := newBuf) (dq := .full) hNewLen).symm
    rw [hEndEq, hB0Eq, hE0Eq, hC0Eq]
    refine Entails.trans (by
      rw [← hJoinArg, ← hJoinNewVal0]
      sep_perm :
      _ ⊢ ptsTo newBuf .full (elemBytes newElem) ∗
          ptsTo argPtr dqArg (elemBytes newElem) ∗
          ptsToU64 closurePtr dqClos endSlotPtr ∗
          ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
          ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 40) ∗
          ptsToU64 vecPtr .full newBuf ∗
          ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 40) ∗
          ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 40) ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 40) 0 ∗
          block newBuf 40 ∗
          allocMid) ?_
    refine Entails.trans (sepConj_mono_left _ hNewElems) ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ newBuf))))))
    ipm enter
    ipm frame!
  · obtain ⟨hOldNe, hOldLt63⟩ := hCapNz h0
    have hBeqFalse : (oldBuf == 0#64) = false := beq_false_of_ne hOldNe
    rw [hBeqFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    simp only [h0, ↓reduceIte]
    have hOldPreLen : (xs.flatMap elemBytes).length = 40 * xs.length :=
      flatMap_length_pod40 hXsLen
    have hMergeOldEq :
        (ptsToUninit oldBuf (40 * xs.length) ∗
          ptsToUninit (oldBuf + BitVec.ofNat 64 (40 * xs.length)) (40 * (cap - xs.length))) =
        ptsToUninit oldBuf (40 * cap) := by
      have h1 := ptsToUninit_add (addr := oldBuf) (m := 40 * xs.length)
        (n := 40 * (cap - xs.length)) (by omega)
      have hSum : 40 * xs.length + 40 * (cap - xs.length) = 40 * cap := by omega
      rw [hSum] at h1
      exact h1.symm
    refine Entails.trans (by sep_frame; exact Entails.rfl :
      _ ⊢ ptsTo oldBuf .full (xs.flatMap elemBytes) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (stackFrame_ptsTo_to_uninit_len (addr := oldBuf) hOldPreLen)) ?_
    refine Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono ?_) (instElimBupdArm64WpOpsProgCall ..).elim_bupd)
    sep_rw [hMergeOldEq]
    prog_ext_call! => _
    prog_steps_block
    have hNewCapNe : vecPod40NewCap cap xs.length ≠ 0 := by omega
    have hNewElems :
        (ptsTo newBuf .full (xs.flatMap elemBytes) ∗
          ptsTo (newBuf + BitVec.ofNat 64 (40 * xs.length)) .full (elemBytes newElem)) ⊢
        CxxElemsAt 40 elemRep newBuf (xs ++ [newElem]) := by
      rw [cxxElemsAt_snoc]
      refine sepConj_mono
        (ptsTo_to_cxxElemsAt_pod40 hXsLen
          (fun p a ha h => hElemFrom p a (List.mem_cons_of_mem newElem ha) h)
          newBuf (by omega))
        (hElemFrom _ newElem (List.mem_cons_self ..) ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 40 * xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    change _ ⊢ _
    dsimp only [post, Val.encodeLE, Val.as64, newCap]
    unfold CxxVecAtPtr CxxVecBufOwn
    simp only [h0, hNewCapNe, ↓reduceIte, List.length_append, List.length_singleton]
    have hPureNew : xs.length + 1 ≤ vecPod40NewCap cap xs.length ∧ newBuf ≠ 0#64 ∧
        newBuf.toNat + 40 * vecPod40NewCap cap xs.length < 2 ^ 63 :=
      ⟨hNewCapGe, hNewNe, hNewLt63⟩
    have hEndEq : ptsTo endSlotPtr .full (leBytes64 (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1)))) =
        ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1))) := rfl
    have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
    have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1)))) =
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1))) := rfl
    have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (40 * vecPod40NewCap cap xs.length))) =
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (40 * vecPod40NewCap cap xs.length)) := rfl
    rw [hEndEq, hB0Eq, hE0Eq, hC0Eq]
    refine Entails.trans (by
      rw [← hJoinArg, ← hJoinNewVal]
      sep_perm :
      _ ⊢ (ptsTo newBuf .full (xs.flatMap elemBytes) ∗
           ptsTo (newBuf + BitVec.ofNat 64 (40 * xs.length)) .full (elemBytes newElem)) ∗
          ptsTo argPtr dqArg (elemBytes newElem) ∗
          ptsToU64 closurePtr dqClos endSlotPtr ∗
          ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
          ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1))) ∗
          ptsToU64 vecPtr .full newBuf ∗
          ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1))) ∗
          ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (40 * vecPod40NewCap cap xs.length)) ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1)))
            (40 * (vecPod40NewCap cap xs.length - (xs.length + 1))) ∗
          block newBuf (40 * vecPod40NewCap cap xs.length) ∗
          allocPost) ?_
    refine Entails.trans (sepConj_mono_left _ hNewElems) ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ newBuf))))))
    ipm enter
    ipm frame!

private theorem emplace40_bufUnpack
    {α : Type} {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    {block : BitVec 64 → Nat → SepProp} {cap : Nat} {oldBuf : BitVec 64} {xs : List α}
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a)) :
    CxxVecBufOwn block 40 elemRep cap oldBuf xs ⊢
      ⌜xs.length ≤ cap ∧
       (cap = 0 → xs = [] ∧ oldBuf = 0#64) ∧
       (cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 40 * cap < 2 ^ 63)⌝ ∗
      ptsTo oldBuf .full (xs.flatMap elemBytes) ∗
      (if cap = 0 then emp
       else
         ptsToUninit (oldBuf + BitVec.ofNat 64 (40 * xs.length)) (40 * (cap - xs.length)) ∗
         block oldBuf (40 * cap)) := by
  unfold CxxVecBufOwn
  by_cases h0 : cap = 0
  · subst h0; simp only [↓reduceIte]
    refine pure_elim fun ⟨hxs, hbuf⟩ => ?_
    subst hxs; subst hbuf
    simp only [List.length_nil, Nat.le_refl, true_and, List.flatMap_nil, ptsTo_nil, sepConj_emp]
    exact pure_intro ⟨fun _ => trivial, fun h => (h rfl).elim⟩
  · simp only [h0, ↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨hlen, hne, hbnd⟩ => ?_
    have hTo : CxxElemsAt 40 elemRep oldBuf xs ⊢ ptsTo oldBuf .full (xs.flatMap elemBytes) :=
      cxxElemsAt_pod40_to_ptsTo hXsLen hElemTo oldBuf (by
        have : 40 * xs.length ≤ 40 * cap := Nat.mul_le_mul_left 40 hlen
        omega)
    refine pure_sepConj_intro_left ⟨hlen, fun h => h.elim, fun _ => ⟨hne, hbnd⟩⟩ ?_
    exact sepConj_mono_left _ hTo

private theorem emplace40_b0_arith {oldBuf : BitVec 64} {len cap : Nat}
    (hLenLe : len ≤ cap) (hCapLt : cap < vecPod40HalfCap) :
    oldBuf + BitVec.ofNat 64 (40 * len) - oldBuf = BitVec.ofNat 64 (40 * len) ∧
    1#64 + (BitVec.ofNat 64 (40 * len)).sshiftRight 3 * 0xcccccccccccccccd#64 =
      BitVec.ofNat 64 (len + 1) ∧
    (0x0666666666666666#64 : BitVec 64).ult (BitVec.ofNat 64 (len + 1)) = false := by
  have hCapHalf : cap < 0x0333333333333333 := hCapLt
  have h40Len63 : 40 * len < 2 ^ 63 := by omega
  refine ⟨bv64_add_sub_cancel40 _ _, ?_, ?_⟩
  · rw [asr3_mul40_eq_mul5 len h40Len63, mul5_inv_mod64 len, BitVec.add_comm, ← BitVec.ofNat_add]
  · rw [BitVec.ult]; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show len + 1 < 2 ^ 64 by omega)]
    change ¬ (0x0666666666666666 < len + 1); omega

private theorem emplace40_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hCapLt : cap < vecPod40HalfCap) :
    (ptsToU64 closurePtr dqClos endSlotPtr ∗
      ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
      ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
      ptsToU64 endSlotPtr .full oldEndVal ∗
      ptsTo argPtr dqArg (elemBytes newElem) ∗
      CxxVecAtPtr block 40 elemRep vecPtr cap oldBuf xs ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased emplace40Prog
        (emplace40Ext pl entry allocPre allocMid allocPost block
          (40 * vecPod40NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 [.int .w64 closurePtr]
        (fun rets =>
          match rets with
          | [] =>
            ptsToU64 closurePtr dqClos endSlotPtr ∗
            ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
            ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
            ptsTo argPtr dqArg (elemBytes newElem) ∗
            (∃ₛ newBuf : BitVec 64,
              ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1))) ∗
              CxxVecAtPtr block 40 elemRep vecPtr (vecPod40NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
            (if cap = 0 then allocMid else allocPost)
          | _ => ⌜False⌝) := by
  prog_inline
  intro ab _
  unfold CxxVecAtPtr
  ipm enter as [hC0, hC8, hC16, hEnd, hArg, [pure hVec, hB, hE, hCap, hBuf], hAlloc]
  ipm have [pure hBufPure, hOldPts, hOldTail] consuming hBuf by emplace40_bufUnpack hXsLen hElemTo
  rcases hBufPure with ⟨hLenLe, hCap0, hCapNz⟩
  ipm exit
  obtain ⟨hSubLen, hLen1, hLen1NotGt⟩ := emplace40_b0_arith (oldBuf := oldBuf) hLenLe hCapLt
  prog_steps_block
  rw [hSubLen, hLen1, hLen1NotGt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Entails.trans (by sep_perm)
    (emplace40_wp_b1 (prog := emplace40Prog) (ab := ab) elemRep elemBytes block
      allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
      cap oldBuf xs newElem oldEndVal hXsLen hNewLen hElemFrom hVec hLenLe hCap0 hCapNz hCapLt
      rfl rfl rfl)

private theorem emplace40Eh_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hCapLt : cap < vecPod40HalfCap) :
    (ptsToU64 closurePtr dqClos endSlotPtr ∗
      ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
      ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
      ptsToU64 endSlotPtr .full oldEndVal ∗
      ptsTo argPtr dqArg (elemBytes newElem) ∗
      CxxVecAtPtr block 40 elemRep vecPtr cap oldBuf xs ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased emplace40EhProg
        (emplace40Ext pl entry allocPre allocMid allocPost block
          (40 * vecPod40NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 [.int .w64 closurePtr]
        (fun rets =>
          match rets with
          | [] =>
            ptsToU64 closurePtr dqClos endSlotPtr ∗
            ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
            ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
            ptsTo argPtr dqArg (elemBytes newElem) ∗
            (∃ₛ newBuf : BitVec 64,
              ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1))) ∗
              CxxVecAtPtr block 40 elemRep vecPtr (vecPod40NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
            (if cap = 0 then allocMid else allocPost)
          | _ => ⌜False⌝) := by
  prog_inline
  intro ab _
  unfold CxxVecAtPtr
  ipm enter as [hC0, hC8, hC16, hEnd, hArg, [pure hVec, hB, hE, hCap, hBuf], hAlloc]
  ipm have [pure hBufPure, hOldPts, hOldTail] consuming hBuf by emplace40_bufUnpack hXsLen hElemTo
  rcases hBufPure with ⟨hLenLe, hCap0, hCapNz⟩
  ipm exit
  obtain ⟨hSubLen, hLen1, hLen1NotGt⟩ := emplace40_b0_arith (oldBuf := oldBuf) hLenLe hCapLt
  prog_steps_block
  rw [hSubLen, hLen1, hLen1NotGt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Entails.trans
    (Entails.trans (by sep_perm)
      (emplace40_wp_b1 (prog := emplace40EhProg) (ab := ab) elemRep elemBytes block
        allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
        cap oldBuf xs newElem oldEndVal hXsLen hNewLen hElemFrom hVec hLenLe hCap0 hCapNz hCapLt
        rfl rfl rfl))
    (wpBlockTerm_noeh_to_eh (by decide))

/-! ### 3c. External Callee Soundness & Live-Veneer Lowering (NoEh, Eh, & Eh Local-Throw) -/

private theorem emplace40Ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block reqBytes newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full slice))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    Arm64ExtSound onExit ctx
      (emplace40Ext pl entry allocPre allocMid allocPost block reqBytes slice cap oldBuf)
      (emplace40StackOf newStack deleteStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (emplace40SymAddr pl entry) vecPod40EmplaceBack_ccTable)
      (emplace40StackOf newStack deleteStack) .sysv :=
    arm64ExtSound_empty (emplace40SymAddr pl entry) vecPod40EmplaceBack_ccTable
      (emplace40StackOf newStack deleteStack)
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (newV4Spec40 allocPre allocMid block reqBytes)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hnew
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, newV4Spec40, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, vecPod40NewSpec]
      exact Entails.rfl
    · intro _ rb' _
      dsimp only [V4CallSpec.toCallSpec, newV4Spec40, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod40NewSpec]
      exact Entails.rfl
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := newV4Spec40 allocPre allocMid block reqBytes)
    emplace40_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  have hMcFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyV4Spec40 slice)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hmemcpy
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec40, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
    · intro rb rb' _
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec40, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
  have h2 := arm64ExtSound_withCall h1 (sym := 1) (ccId := 2)
    (spec := memcpyV4Spec40 slice)
    emplace40_cc2
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega))
    hMcFn
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (delV4Spec40 allocMid allocPost block cap oldBuf)) := by
    by_cases h0c : cap = 0
    · refine fnSpecAt_of_abiCallOk ?_
      intro rb0 s _ _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, delV4Spec40, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      refine Reaches.mono_pre (by sep_perm :
        _ ⊢ ⌜cap ≠ 0 ∧ readGpr8 rb0 0 = oldBuf ∧ readGpr8 rb0 1 = BitVec.ofNat 64 (40 * cap) ∧
              oldBuf ≠ 0#64⌝ ∗ _) ?_
      exact Reaches.pure_left fun ⟨hne, _, _, _⟩ => (hne h0c).elim
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hdel h0c)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, delV4Spec40, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, vecPod40DeleteSpec]
        exact pure_sepConj_elim_left fun ⟨_, h1, h2, h3⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, delV4Spec40, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod40DeleteSpec]
        exact Entails.rfl
  exact arm64ExtSound_withCall h2 (sym := 2) (ccId := 3)
    (spec := delV4Spec40 allocMid allocPost block cap oldBuf)
    emplace40_cc3
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 deleteStack .sysv (by omega) (by omega))
    hDelFn

private theorem emplace40_liveOffsets_check :
    vecPod40EmplaceBackCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecPod40EmplaceBack_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x90 || r.offset == 0xbc || r.offset == 0xd4
        else true
      else true) = true := by
  decide

private theorem emplace40Eh_liveOffsets_check :
    vecPod40EmplaceBackEhCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecPod40EmplaceBackEh_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x90 || r.offset == 0xbc || r.offset == 0xd4
        else true
      else true) = true := by
  decide

private theorem emplace40_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    VecPod40EmplaceBackLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod40EmplaceBackCanonAtom vecPod40EmplaceBack_hints
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod40EmplaceBackId real.id)
          (vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod40EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := vectorIdMap1 canonVecPod40EmplaceBackId real.id
  let symMap := vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym
  unfold VecPod40EmplaceBackLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp emplace40_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : vecPod40EmplaceBack_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hOff : r.offset = 0x90 ∨ r.offset = 0xbc ∨ r.offset = 0xd4 := by
    rcases hAll with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hMem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hKind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hKind
  have hOff' : (remapReloc0 idMap symMap r).offset = 0x90 ∨
      (remapReloc0 idMap symMap r).offset = 0xbc ∨
      (remapReloc0 idMap symMap r).offset = 0xd4 := by
    simpa [remapReloc0, remapReloc0For] using hOff
  have hId : vecPod40EmplaceBackCanonAtom.id = canonVecPod40EmplaceBackId := rfl
  have hVen' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    rw [hId] at hVen
    simpa [pullPlacement0, idMap, vectorIdMap1, remapReloc0, remapReloc0For] using hVen
  have hRes : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hRes]
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       (r0.offset = 0x90 ∨ r0.offset = 0xbc ∨ r0.offset = 0xd4) ∧
       pl.veneerAt real.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜remapReloc0 idMap symMap r ∈ real.relocs ∧
       ((remapReloc0 idMap symMap r).kind = .call26 ∨
        (remapReloc0 idMap symMap r).kind = .jump26) ∧
       ((remapReloc0 idMap symMap r).offset = 0x90 ∨
        (remapReloc0 idMap symMap r).offset = 0xbc ∨
        (remapReloc0 idMap symMap r).offset = 0xd4) ∧
       pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗
        VeneerLoaded v
          (pl.resolveTarget (remapReloc0 idMap symMap r).target
            (remapReloc0 idMap symMap r).addend))) :=
    Entails.trans (sepForall_elim _ (remapReloc0 idMap symMap r)) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem', hKind', hOff', hVen'⟩))
      (sepImp_mp _ _)))

private theorem emplace40Eh_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod40EmplaceBackEhAtom real throwLenSym throwBadArraySym = true) :
    VecPod40EmplaceBackLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod40EmplaceBackEhCanonAtom vecPod40EmplaceBackEh_hints
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod40EmplaceBackEhId real.id)
          (vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod40EmplaceBackEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := vectorIdMap1 canonVecPod40EmplaceBackEhId real.id
  let symMap := vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym
  unfold VecPod40EmplaceBackLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp emplace40Eh_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : vecPod40EmplaceBackEh_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hOff : r.offset = 0x90 ∨ r.offset = 0xbc ∨ r.offset = 0xd4 := by
    rcases hAll with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hMem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hKind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hKind
  have hOff' : (remapReloc0 idMap symMap r).offset = 0x90 ∨
      (remapReloc0 idMap symMap r).offset = 0xbc ∨
      (remapReloc0 idMap symMap r).offset = 0xd4 := by
    simpa [remapReloc0, remapReloc0For] using hOff
  have hId : vecPod40EmplaceBackEhCanonAtom.id = canonVecPod40EmplaceBackEhId := rfl
  have hVen' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    rw [hId] at hVen
    simpa [pullPlacement0, idMap, vectorIdMap1, remapReloc0, remapReloc0For] using hVen
  have hRes : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hRes]
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       (r0.offset = 0x90 ∨ r0.offset = 0xbc ∨ r0.offset = 0xd4) ∧
       pl.veneerAt real.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜remapReloc0 idMap symMap r ∈ real.relocs ∧
       ((remapReloc0 idMap symMap r).kind = .call26 ∨
        (remapReloc0 idMap symMap r).kind = .jump26) ∧
       ((remapReloc0 idMap symMap r).offset = 0x90 ∨
        (remapReloc0 idMap symMap r).offset = 0xbc ∨
        (remapReloc0 idMap symMap r).offset = 0xd4) ∧
       pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗
        VeneerLoaded v
          (pl.resolveTarget (remapReloc0 idMap symMap r).target
            (remapReloc0 idMap symMap r).addend))) :=
    Entails.trans (sepForall_elim _ (remapReloc0 idMap symMap r)) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem', hKind', hOff', hVen'⟩))
      (sepImp_mp _ _)))

private theorem emplace40EhLocalThrow_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwLenId : AtomId} {throwBadArraySym : String}
    (hMatch : isVecPod40EmplaceBackEhLocalThrowAtom real throwLenId throwBadArraySym = true) :
    VecPod40EmplaceBackLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod40EmplaceBackEhCanonAtom vecPod40EmplaceBackEh_hints
        (vecPod40LocalThrowPlacement pl canonVecPod40EmplaceBackEhId real.id
          throwLenId throwBadArraySym) := by
  unfold isVecPod40EmplaceBackEhLocalThrowAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let f := vecPod40LocalThrowReloc throwLenId throwBadArraySym
  unfold VecPod40EmplaceBackLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp emplace40Eh_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : vecPod40EmplaceBackEh_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hOff : r.offset = 0x90 ∨ r.offset = 0xbc ∨ r.offset = 0xd4 := by
    rcases hAll with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hMem' : f r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hKind' : (f r).kind = .call26 ∨ (f r).kind = .jump26 := by
    unfold f vecPod40LocalThrowReloc; split <;> simpa [remapReloc0, remapReloc0For] using hKind
  have hOff' : (f r).offset = 0x90 ∨ (f r).offset = 0xbc ∨ (f r).offset = 0xd4 := by
    unfold f vecPod40LocalThrowReloc; split <;> simpa [remapReloc0, remapReloc0For] using hOff
  have hId : vecPod40EmplaceBackEhCanonAtom.id = canonVecPod40EmplaceBackEhId := rfl
  have hVen' : pl.veneerAt real.id (f r).offset = some v := by
    rw [hId] at hVen
    have hv' : pl.veneerAt real.id r.offset = some v := by
      simpa using hVen
    unfold f vecPod40LocalThrowReloc; split <;> simpa [remapReloc0, remapReloc0For] using hv'
  have hEhRels : vecPod40EmplaceBackEhCanonAtom.relocs = [
      { offset := 0x90, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0xbc, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xd4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
      { offset := 0xf8, kind := .call26, target := .sym vecPod40ThrowLengthErrorSym true, addend := 0 },
      { offset := 0xfc, kind := .call26, target := .sym stdThrowBadArrayNewLengthSym true, addend := 0 }
    ] := rfl
  have hRes : (vecPod40LocalThrowPlacement pl canonVecPod40EmplaceBackEhId real.id
      throwLenId throwBadArraySym).resolveTarget r.target r.addend =
      pl.resolveTarget (f r).target (f r).addend := by
    rw [hEhRels] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl <;>
      simp [f, vecPod40LocalThrowReloc, vecPod40LocalThrowPlacement, vecPod40EmplaceBackSymMap,
        vecPod40ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym, LinkPlacement.resolveTarget,
        LinkPlacement.targetBase]
  rw [hRes]
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       (r0.offset = 0x90 ∨ r0.offset = 0xbc ∨ r0.offset = 0xd4) ∧
       pl.veneerAt real.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜f r ∈ real.relocs ∧ ((f r).kind = .call26 ∨ (f r).kind = .jump26) ∧
       ((f r).offset = 0x90 ∨ (f r).offset = 0xbc ∨ (f r).offset = 0xd4) ∧
       pl.veneerAt real.id (f r).offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget (f r).target (f r).addend))) :=
    Entails.trans (sepForall_elim _ (f r)) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem', hKind', hOff', hVen'⟩))
      (sepImp_mp _ _)))

private theorem emplace40_pull_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym throwBadArraySym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod40EmplaceBackId realId)
      (vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym)).atomAddr
      vecPod40EmplaceBackCanonAtom.id = pl.atomAddr realId := by
  change (pullPlacement0 pl (vectorIdMap1 canonVecPod40EmplaceBackId realId)
    (vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym)).atomAddr
    canonVecPod40EmplaceBackId = pl.atomAddr realId
  simp [pullPlacement0, vectorIdMap1]

private theorem emplace40Eh_pull_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym throwBadArraySym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod40EmplaceBackEhId realId)
      (vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym)).atomAddr
      vecPod40EmplaceBackEhCanonAtom.id = pl.atomAddr realId := by
  change (pullPlacement0 pl (vectorIdMap1 canonVecPod40EmplaceBackEhId realId)
    (vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym)).atomAddr
    canonVecPod40EmplaceBackEhId = pl.atomAddr realId
  simp [pullPlacement0, vectorIdMap1]

private theorem emplace40_pull_symAddr_std (pl : LinkPlacement) (canonId realId : AtomId)
    (throwLenSym throwBadArraySym : String)
    (sym : String) (h1 : sym ≠ vecPod40ThrowLengthErrorSym)
    (h2 : sym ≠ stdThrowBadArrayNewLengthSym) :
    (pullPlacement0 pl (vectorIdMap1 canonId realId)
      (vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym)).symAddr sym =
      pl.symAddr sym := by
  simp [pullPlacement0, vecPod40EmplaceBackSymMap, h1, h2]

private theorem emplace40_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String}
    (envCtx : Arm64EnvCtx) (newStack deleteStack : Nat)
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      vecPod40EmplaceBack_ccTable.lookup cId = some c →
      callConvToCallSig? c (emplace40StackOf newStack deleteStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (emplace40SymAddr pl (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 1 0 0 0 false) (80 + Nat.max newStack deleteStack) .sysv
      vecPod40EmplaceBack_l2 := by
  let idMap := vectorIdMap1 canonVecPod40EmplaceBackId real.id
  let symMap := vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded vecPod40EmplaceBackCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod40EmplaceBack_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecPod40EmplaceBackCanonAtom
      vecPod40EmplaceBack_hints pl' :=
    Entails.trans hVenLive (emplace40_pull_liveVeneers hMatch)
  let stackOf := emplace40StackOf newStack deleteStack
  have hStackLe : ∀ d ∈ vecPod40EmplaceBack_hints.callees,
      stackOf d.sym ≤ Nat.max newStack deleteStack := by
    intro d hd
    simp only [vecPod40EmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_max_right _ _
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    vecPod40EmplaceBackCanonAtom pl' ctx
    vecPod40EmplaceBack_ccTable vecPod40EmplaceBack_cc
    vecPod40EmplaceBack_hints vecPod40EmplaceBack_l1 envCtx
    (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) emplace40_noTls hCode' hVen'
    vecPod40EmplaceBack_atom_ok hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [vecPod40EmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl.symAddr "_Znwm"
          rw [BitVec.add_zero]
          exact emplace40_pull_symAddr_std pl canonVecPod40EmplaceBackId real.id
            throwLenSym throwBadArraySym "_Znwm" (by decide) (by decide)
        simpa [emplace40SymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by
          change pl'.symAddr "memcpy" + 0#64 = pl.symAddr "memcpy"
          rw [BitVec.add_zero]
          exact emplace40_pull_symAddr_std pl canonVecPod40EmplaceBackId real.id
            throwLenSym throwBadArraySym "memcpy" (by decide) (by decide)
        simpa [emplace40SymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = pl.symAddr "_ZdlPvm" := by
          change pl'.symAddr "_ZdlPvm" + 0#64 = pl.symAddr "_ZdlPvm"
          rw [BitVec.add_zero]
          exact emplace40_pull_symAddr_std pl canonVecPod40EmplaceBackId real.id
            throwLenSym throwBadArraySym "_ZdlPvm" (by decide) (by decide)
        simpa [emplace40SymAddr, hSym] using hSpec)
  have hLo2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := vecPod40EmplaceBack_l2)
    (fnLo := vecPod40EmplaceBack_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecPod40EmplaceBack_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1).forget
  have hEntryEq : pl'.atomAddr vecPod40EmplaceBackCanonAtom.id = pl.atomAddr real.id :=
    emplace40_pull_atomAddr pl real.id throwLenSym throwBadArraySym
  simpa only [hEntryEq, emplace40_cc_eq, emplace40_frame_eq] using hLo2

private theorem emplace40Eh_lower_liveVeneers_aux {onExit : ProcessOutcome → Prop}
    {pl pl' : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {realId : AtomId}
    (envCtx : Arm64EnvCtx) (newStack deleteStack : Nat)
    (hEntryEq : pl'.atomAddr vecPod40EmplaceBackEhCanonAtom.id = pl.atomAddr realId)
    (hSymNew : pl'.symAddr "_Znwm" = pl.symAddr "_Znwm")
    (hSymMc : pl'.symAddr "memcpy" = pl.symAddr "memcpy")
    (hSymDel : pl'.symAddr "_ZdlPvm" = pl.symAddr "_ZdlPvm")
    (hCode' : ctx ⊢ CodeAtomLoaded vecPod40EmplaceBackEhCanonAtom pl')
    (hVen' : ctx ⊢ AtomLiveVeneersLoaded vecPod40EmplaceBackEhCanonAtom
      vecPod40EmplaceBackEh_hints pl')
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      vecPod40EmplaceBack_ccTable.lookup cId = some c →
      callConvToCallSig? c (emplace40StackOf newStack deleteStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (emplace40SymAddr pl (pl.atomAddr realId) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr realId) ctx envCtx
      (aapcs64CallConv 1 0 0 0 false) (80 + Nat.max newStack deleteStack) .sysv
      vecPod40EmplaceBackEh_l2 := by
  let stackOf := emplace40StackOf newStack deleteStack
  have hStackLe : ∀ d ∈ vecPod40EmplaceBackEh_hints.callees,
      stackOf d.sym ≤ Nat.max newStack deleteStack := by
    intro d hd
    simp only [vecPod40EmplaceBackEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_max_right _ _
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    vecPod40EmplaceBackEhCanonAtom pl' ctx
    vecPod40EmplaceBackEh_ccTable vecPod40EmplaceBackEh_cc
    vecPod40EmplaceBackEh_hints vecPod40EmplaceBackEh_l1 envCtx
    (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) emplace40Eh_noTls hCode' hVen'
    vecPod40EmplaceBackEh_atom_ok hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      rw [← emplace40_ccTable_eq_eh] at hLk
      simp only [vecPod40EmplaceBackEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl.symAddr "_Znwm"
          rw [BitVec.add_zero, hSymNew]
        simpa [emplace40SymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by
          change pl'.symAddr "memcpy" + 0#64 = pl.symAddr "memcpy"
          rw [BitVec.add_zero, hSymMc]
        simpa [emplace40SymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = pl.symAddr "_ZdlPvm" := by
          change pl'.symAddr "_ZdlPvm" + 0#64 = pl.symAddr "_ZdlPvm"
          rw [BitVec.add_zero, hSymDel]
        simpa [emplace40SymAddr, hSym] using hSpec)
  have hLo2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := vecPod40EmplaceBackEh_l2)
    (fnLo := vecPod40EmplaceBackEh_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecPod40EmplaceBackEh_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1).forget
  simpa only [hEntryEq, emplace40Eh_cc_eq, emplace40Eh_frame_eq] using hLo2

private theorem emplace40Eh_fnSpecAt_of_lower
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {realId : AtomId}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack))
    (hLowerAux : ∀ (envCtx : Arm64EnvCtx),
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        vecPod40EmplaceBack_ccTable.lookup cId = some c →
        callConvToCallSig? c (emplace40StackOf newStack deleteStack s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (emplace40SymAddr pl (pl.atomAddr realId) s)
          (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr realId) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (80 + Nat.max newStack deleteStack) .sysv
        vecPod40EmplaceBackEh_l2) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr realId)
      (vecPod40EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) := by
  let entry := pl.atomAddr realId
  let ext := emplace40Ext pl entry allocPre allocMid allocPost block
    (40 * vecPod40NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf
  let stackOf := emplace40StackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    emplace40Ext_sound allocPre allocMid allocPost block
      (40 * vecPod40NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf
      newStack deleteStack hnew hmemcpy hdel
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv vecPod40EmplaceBackEh_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact hLowerAux envCtx hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max newStack deleteStack)
    (fn := vecPod40EmplaceBackEh_l2)
    (spec := vecPod40EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      newStack deleteStack)
    hExt emplace40_cc0 rfl (by simp [stackOf, emplace40StackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecPod40EmplaceBackCallSpec,
    CallSpec.ofAbiSpec, vecPod40EmplaceBackSpec]
  refine matchGprList_elim 1 args _
    (fun a => wpProgCall arm64V4Arch .erased emplace40EhProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 1 a fun _ => matchGprList 0 rets fun _ =>
        ptsToU64 closurePtr dqClos endSlotPtr ∗
        ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
        ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
        ptsTo argPtr dqArg (elemBytes newElem) ∗
        (∃ₛ newBuf : BitVec 64,
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1))) ∗
          CxxVecAtPtr block 40 elemRep vecPtr (vecPod40NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
        (if cap = 0 then allocMid else allocPost)))
    fun vals hVals => ?_
  rcases vals with _ | ⟨x0, _ | _⟩ <;> try simp at hVals
  dsimp only [matchGprList, CallSig.c]
  rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
  dsimp only [CallSig.regsOfVals, RegLoc.write, writeGpr8, AbiVal.as64, List.map]
  refine pure_sepConj_elim_left fun ⟨hx0, hCapLt⟩ => ?_
  subst x0
  dsimp only [matchGprList]
  have hPostEq : ∀ P : SepProp, (fun rets => matchGprList 0 rets fun _ => P) =
      (fun rets => match rets with | [] => P | _ => ⌜False⌝) := fun P =>
    funext fun r => by cases r <;> rfl
  rw [hPostEq]
  exact emplace40Eh_wp elemRep elemBytes block allocPre allocMid allocPost
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    hXsLen hNewLen hElemTo hElemFrom hCapLt

/-! ## 4. Public `emplace_back` Theorems (NoEh, Eh, Eh Local-Throw, & `CxxAbiIface`) -/

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for any `-fno-exceptions` LLVM 22 40-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod40EmplaceBackCanonAtom`, requiring only live-site veneers (`0x90`, `0xbc`, `0xd4`;
    dead throw sites `0xf8`, `0xfc` unconstrained). -/
theorem libcxx_vecPod40_emplace_back_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod40EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) := by
  let entry := pl.atomAddr real.id
  let ext := emplace40Ext pl entry allocPre allocMid allocPost block
    (40 * vecPod40NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf
  let stackOf := emplace40StackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    emplace40Ext_sound allocPre allocMid allocPost block
      (40 * vecPod40NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf
      newStack deleteStack hnew hmemcpy hdel
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv vecPod40EmplaceBack_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact emplace40_lower_liveVeneers envCtx newStack deleteStack hMatch hCode hVenLive hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max newStack deleteStack)
    (fn := vecPod40EmplaceBack_l2)
    (spec := vecPod40EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      newStack deleteStack)
    hExt emplace40_cc0 rfl (by simp [stackOf, emplace40StackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecPod40EmplaceBackCallSpec,
    CallSpec.ofAbiSpec, vecPod40EmplaceBackSpec]
  refine matchGprList_elim 1 args _
    (fun a => wpProgCall arm64V4Arch .erased emplace40Prog ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 1 a fun _ => matchGprList 0 rets fun _ =>
        ptsToU64 closurePtr dqClos endSlotPtr ∗
        ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
        ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
        ptsTo argPtr dqArg (elemBytes newElem) ∗
        (∃ₛ newBuf : BitVec 64,
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (40 * (xs.length + 1))) ∗
          CxxVecAtPtr block 40 elemRep vecPtr (vecPod40NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
        (if cap = 0 then allocMid else allocPost)))
    fun vals hVals => ?_
  rcases vals with _ | ⟨x0, _ | _⟩ <;> try simp at hVals
  dsimp only [matchGprList, CallSig.c]
  rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
  dsimp only [CallSig.regsOfVals, RegLoc.write, writeGpr8, AbiVal.as64, List.map]
  refine pure_sepConj_elim_left fun ⟨hx0, hCapLt⟩ => ?_
  subst x0
  dsimp only [matchGprList]
  have hPostEq : ∀ P : SepProp, (fun rets => matchGprList 0 rets fun _ => P) =
      (fun rets => match rets with | [] => P | _ => ⌜False⌝) := fun P =>
    funext fun r => by cases r <;> rfl
  rw [hPostEq]
  exact emplace40_wp elemRep elemBytes block allocPre allocMid allocPost
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    hXsLen hNewLen hElemTo hElemFrom hCapLt

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` for any `-fno-exceptions` LLVM 22 40-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod40EmplaceBackCanonAtom`, requiring only live-site veneers (`0x90`, `0xbc`, `0xd4`). -/
theorem libcxx_vecPod40_emplace_back_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod40EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0) (sn := 80 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod40_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes block
      allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
      cap oldBuf xs newElem oldEndVal newStack deleteStack
      hXsLen hNewLen hElemTo hElemFrom hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod40_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod40_emplace_back_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod40EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod40_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes block
    allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal newStack deleteStack
    hXsLen hNewLen hElemTo hElemFrom hMatch hCode
    (Entails.trans hVen vecPod40EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod40_emplace_back_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod40_emplace_back_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod40EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod40_emplace_back_liveVeneers_abi_ok elemRep elemBytes block
    allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal newStack deleteStack
    hXsLen hNewLen hElemTo hElemFrom hMatch hCode
    (Entails.trans hVen vecPod40EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for any `-fexceptions` LLVM 22 40-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod40EmplaceBackEhCanonAtom`, requiring only live-site veneers (`0x90`, `0xbc`, `0xd4`;
    dead throw sites `0xf8`, `0xfc` unconstrained). -/
theorem libcxx_vecPod40_emplace_back_eh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackEhAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod40EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  emplace40Eh_fnSpecAt_of_lower elemRep elemBytes block allocPre allocMid allocPost
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    newStack deleteStack hXsLen hNewLen hElemTo hElemFrom hnew hmemcpy hdel
    (fun envCtx hEnvCalls =>
      emplace40Eh_lower_liveVeneers_aux envCtx newStack deleteStack
        (emplace40Eh_pull_atomAddr pl real.id throwLenSym throwBadArraySym)
        (emplace40_pull_symAddr_std pl canonVecPod40EmplaceBackEhId real.id
          throwLenSym throwBadArraySym "_Znwm" (by decide) (by decide))
        (emplace40_pull_symAddr_std pl canonVecPod40EmplaceBackEhId real.id
          throwLenSym throwBadArraySym "memcpy" (by decide) (by decide))
        (emplace40_pull_symAddr_std pl canonVecPod40EmplaceBackEhId real.id
          throwLenSym throwBadArraySym "_ZdlPvm" (by decide) (by decide))
        (Entails.trans hCode (codeAtomLoaded_of_vecPod40EmplaceBackEh_match hMatch))
        (Entails.trans hVenLive (emplace40Eh_pull_liveVeneers hMatch))
        hEnvCalls)

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` for any `-fexceptions` LLVM 22 40-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod40EmplaceBackEhCanonAtom`, requiring only live-site veneers (`0x90`, `0xbc`, `0xd4`). -/
theorem libcxx_vecPod40_emplace_back_eh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackEhAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod40EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0) (sn := 80 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod40_emplace_back_eh_liveVeneers_fnSpecAt elemRep elemBytes block
      allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
      cap oldBuf xs newElem oldEndVal newStack deleteStack
      hXsLen hNewLen hElemTo hElemFrom hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod40_emplace_back_eh_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod40_emplace_back_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackEhAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod40EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod40_emplace_back_eh_liveVeneers_fnSpecAt elemRep elemBytes block
    allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal newStack deleteStack
    hXsLen hNewLen hElemTo hElemFrom hMatch hCode
    (Entails.trans hVen vecPod40EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod40_emplace_back_eh_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod40_emplace_back_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackEhAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod40EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod40_emplace_back_eh_liveVeneers_abi_ok elemRep elemBytes block
    allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal newStack deleteStack
    hXsLen hNewLen hElemTo hElemFrom hMatch hCode
    (Entails.trans hVen vecPod40EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for any `-fexceptions` LLVM 22 40-byte
    internal-linkage POD `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `isVecPod40EmplaceBackEhLocalThrowAtom` (section-local `.atom throwLenId 0` throw stub),
    requiring only live-site veneers (`0x90`, `0xbc`, `0xd4`). -/
theorem libcxx_vecPod40_emplace_back_ehLocalThrow_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenId : AtomId} {throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackEhLocalThrowAtom real throwLenId throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod40EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  emplace40Eh_fnSpecAt_of_lower elemRep elemBytes block allocPre allocMid allocPost
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    newStack deleteStack hXsLen hNewLen hElemTo hElemFrom hnew hmemcpy hdel
    (fun envCtx hEnvCalls =>
      emplace40Eh_lower_liveVeneers_aux envCtx newStack deleteStack
        (vecPod40LocalThrowPlacement_atomAddr pl canonVecPod40EmplaceBackEhId real.id
          throwLenId throwBadArraySym)
        (vecPod40LocalThrowPlacement_symAddr_new pl canonVecPod40EmplaceBackEhId real.id
          throwLenId throwBadArraySym)
        (vecPod40LocalThrowPlacement_symAddr_memcpy pl canonVecPod40EmplaceBackEhId real.id
          throwLenId throwBadArraySym)
        (vecPod40LocalThrowPlacement_symAddr_delete pl canonVecPod40EmplaceBackEhId real.id
          throwLenId throwBadArraySym)
        (Entails.trans hCode (codeAtomLoaded_of_vecPod40EmplaceBackEhLocalThrow_match hMatch))
        (Entails.trans hVenLive (emplace40EhLocalThrow_pull_liveVeneers hMatch))
        hEnvCalls)

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` for any `-fexceptions` LLVM 22 40-byte
    internal-linkage POD `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `isVecPod40EmplaceBackEhLocalThrowAtom`, requiring only live-site veneers (`0x90`, `0xbc`, `0xd4`). -/
theorem libcxx_vecPod40_emplace_back_ehLocalThrow_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenId : AtomId} {throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackEhLocalThrowAtom real throwLenId throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod40EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0) (sn := 80 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod40_emplace_back_ehLocalThrow_liveVeneers_fnSpecAt elemRep elemBytes block
      allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
      cap oldBuf xs newElem oldEndVal newStack deleteStack
      hXsLen hNewLen hElemTo hElemFrom hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for
    `libcxx_vecPod40_emplace_back_ehLocalThrow_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod40_emplace_back_ehLocalThrow_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenId : AtomId} {throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackEhLocalThrowAtom real throwLenId throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod40EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod40_emplace_back_ehLocalThrow_liveVeneers_fnSpecAt elemRep elemBytes block
    allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal newStack deleteStack
    hXsLen hNewLen hElemTo hElemFrom hMatch hCode
    (Entails.trans hVen vecPod40EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for
    `libcxx_vecPod40_emplace_back_ehLocalThrow_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod40_emplace_back_ehLocalThrow_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenId : AtomId} {throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMatch : isVecPod40EmplaceBackEhLocalThrowAtom real throwLenId throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec allocPre allocMid block (40 * vecPod40NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec allocMid allocPost block oldBuf (40 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod40EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod40_emplace_back_ehLocalThrow_liveVeneers_abi_ok elemRep elemBytes block
    allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal newStack deleteStack
    hXsLen hNewLen hElemTo hElemFrom hMatch hCode
    (Entails.trans hVen vecPod40EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-! ## 5. `CxxAbiIface` Specializations (NoEh & Eh) -/

/-- Budgeted `CxxAbiIface` specialization of `vecPod40EmplaceBackSpec`. -/
@[expose] def vecPod40EmplaceBackCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  let reqBytes := 40 * vecPod40NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  vecPod40EmplaceBackSpec elemRep elemBytes cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (40 * cap)) slotsMid)
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed

/-- V2 `CallSpec` corresponding to `vecPod40EmplaceBackCxxAbiSpec`. -/
@[expose] def vecPod40EmplaceBackCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecPod40EmplaceBackCxxAbiSpec cxx elemRep elemBytes closurePtr endSlotPtr argPtr vecPtr
      dqClos dqArg cap oldBuf xs newElem oldEndVal physAvail slotsAvail)

end -- public section

private theorem cxxAbi_vecPod40New_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (reqBytes physAvail slotsAvail : Nat)
    (hPos : 1 ≤ reqBytes)
    (hMax : reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod40NewSpec
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost reqBytes)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes))
        cxx.Block reqBytes cxx.newStackNeed) := by
  have hLt64 : reqBytes < 2 ^ 64 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
    omega
  have hNew := cxx.new_ok_in_ctx hCxx physAvail slotsAvail
  intro rb0 s hsp hge
  dsimp only [vecPod40NewSpec]
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜rb0.x0 = BitVec.ofNat 64 reqBytes⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp s ∗ cxx.Heap physAvail slotsAvail)) ?_
  refine Reaches.pure_left fun hx0 => ?_
  have hReqEq : max rb0.x0.toNat 1 = reqBytes := by
    rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]
    exact Nat.max_eq_left hPos
  have hCall := hNew rb0 s hsp hge
  dsimp only [cxxNewNonOomSpec] at hCall
  rw [hReqEq] at hCall
  refine Reaches.conseq ?_ (fun pc' => ?_) hCall
  · refine Entails.trans ?_ (by sep_perm :
      (⌜reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp s ∗
         cxx.Heap physAvail slotsAvail)) ⊢ _)
    exact pure_sepConj_intro_left ⟨hMax, hPhys, hSlots⟩ (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine pure_sepConj_elim_left fun ⟨hne, _, hva, _⟩ => ?_
    have hvaLt63 : rb'.x0.toNat + reqBytes < 2 ^ 63 := by
      have : USER_VA_LIMIT < 2 ^ 63 := by decide
      omega
    exact pure_sepConj_intro_left ⟨hne, hvaLt63⟩ Entails.rfl

private theorem cxxAbi_vecPod40Delete_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (oldBuf : BitVec 64) (oldBytes physMid slotsMid : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod40DeleteSpec (cxx.Heap physMid slotsMid)
        (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund oldBytes) slotsMid)
        cxx.Block oldBuf oldBytes cxx.deleteStackNeed) := by
  have hDel := AbiCallOk.mono_ctx hCxx
    (cxx.delete_sized_block_ok oldBuf oldBytes physMid slotsMid)
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec cxx.Heap cxx.Block oldBuf oldBytes physMid slotsMid cxx.deleteStackNeed)
    (spec' := vecPod40DeleteSpec (cxx.Heap physMid slotsMid)
      (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund oldBytes) slotsMid)
      cxx.Block oldBuf oldBytes cxx.deleteStackNeed)
    (Nat.le_refl _) ?_ ?_ hDel
  · intro rb
    dsimp only [vecPod40DeleteSpec, freeBlockBudgetSpec]
    exact pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ =>
      pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl
  · intro _ _; exact Entails.rfl

public section

/-- `CxxAbiIface` specialization of `libcxx_vecPod40_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod40_emplace_back_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMax : 40 * vecPod40NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (40 * vecPod40NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (40 * vecPod40NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod40EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) := by
  let reqBytes := 40 * vecPod40NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  have hPos : 1 ≤ reqBytes := by
    have : 1 ≤ vecPod40NewCap cap xs.length := by
      have : xs.length + 1 ≤ vecPod40NewCap cap xs.length := Nat.le_max_right _ _
      omega
    dsimp only [reqBytes]; omega
  exact libcxx_vecPod40_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (40 * cap)) slotsMid)
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed
    hXsLen hNewLen hElemTo hElemFrom hMatch hCode hVenLive
    (cxxAbi_vecPod40New_ok cxx hCxx reqBytes physAvail slotsAvail hPos hMax hPhys hSlots)
    hmemcpy
    (fun _ => cxxAbi_vecPod40Delete_ok cxx hCxx oldBuf (40 * cap) physMid slotsMid)

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` wrapper for `vecPod40EmplaceBackCanonAtom`. -/
theorem libcxx_vecPod40_emplace_back_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMax : 40 * vecPod40NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (40 * vecPod40NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (40 * vecPod40NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod40EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod40_emplace_back_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    physAvail slotsAvail hXsLen hNewLen hElemTo hElemFrom hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod40EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod40EmplaceBackCanonAtom` (live-only veneers). -/
theorem libcxx_vecPod40_emplace_back_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMax : 40 * vecPod40NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (40 * vecPod40NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (40 * vecPod40NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod40EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod40_emplace_back_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      physAvail slotsAvail hXsLen hNewLen hElemTo hElemFrom hMax hPhys hSlots
      hMatch hCode hVenLive hmemcpy)

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod40EmplaceBackCanonAtom` (`AtomVeneersLoaded`). -/
theorem libcxx_vecPod40_emplace_back_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMax : 40 * vecPod40NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (40 * vecPod40NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (40 * vecPod40NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod40EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod40_emplace_back_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    physAvail slotsAvail hXsLen hNewLen hElemTo hElemFrom hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod40EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-- `CxxAbiIface` specialization of `libcxx_vecPod40_emplace_back_eh_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod40_emplace_back_eh_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMax : 40 * vecPod40NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (40 * vecPod40NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (40 * vecPod40NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod40EmplaceBackEhAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod40EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) := by
  let reqBytes := 40 * vecPod40NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  have hPos : 1 ≤ reqBytes := by
    have : 1 ≤ vecPod40NewCap cap xs.length := by
      have : xs.length + 1 ≤ vecPod40NewCap cap xs.length := Nat.le_max_right _ _
      omega
    dsimp only [reqBytes]; omega
  exact libcxx_vecPod40_emplace_back_eh_liveVeneers_fnSpecAt elemRep elemBytes cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (40 * cap)) slotsMid)
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed
    hXsLen hNewLen hElemTo hElemFrom hMatch hCode hVenLive
    (cxxAbi_vecPod40New_ok cxx hCxx reqBytes physAvail slotsAvail hPos hMax hPhys hSlots)
    hmemcpy
    (fun _ => cxxAbi_vecPod40Delete_ok cxx hCxx oldBuf (40 * cap) physMid slotsMid)

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` wrapper for `vecPod40EmplaceBackEhCanonAtom`. -/
theorem libcxx_vecPod40_emplace_back_eh_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMax : 40 * vecPod40NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (40 * vecPod40NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (40 * vecPod40NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod40EmplaceBackEhAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod40EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod40_emplace_back_eh_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    physAvail slotsAvail hXsLen hNewLen hElemTo hElemFrom hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod40EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod40EmplaceBackEhCanonAtom` (live-only veneers). -/
theorem libcxx_vecPod40_emplace_back_eh_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMax : 40 * vecPod40NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (40 * vecPod40NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (40 * vecPod40NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod40EmplaceBackEhAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod40EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod40EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod40_emplace_back_eh_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      physAvail slotsAvail hXsLen hNewLen hElemTo hElemFrom hMax hPhys hSlots
      hMatch hCode hVenLive hmemcpy)

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod40EmplaceBackEhCanonAtom` (`AtomVeneersLoaded`). -/
theorem libcxx_vecPod40_emplace_back_eh_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hXsLen : ∀ a ∈ xs, (elemBytes a).length = 40)
    (hNewLen : (elemBytes newElem).length = 40)
    (hElemTo : ∀ p a, a ∈ xs → p.toNat + 40 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, a ∈ newElem :: xs → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (hMax : 40 * vecPod40NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (40 * vecPod40NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (40 * vecPod40NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod40EmplaceBackEhAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod40EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod40_emplace_back_eh_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    physAvail slotsAvail hXsLen hNewLen hElemTo hElemFrom hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod40EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

end -- public section

end VerifiedLibraries.Libcxx.Vector
