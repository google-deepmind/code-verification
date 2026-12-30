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
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecSharedPtr16Atoms

import VerifiedLibraries.CxxAbi.Proofs.NewDelete

import ProofLib.Core.Pure.Bytes
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.VecSharedPtr16EmplaceBackSlowDecomp
import VerifiedLibraries.Libcxx.Generated.VecSharedPtr16PushBackRvalDecomp

/-!
# LLVM 22 `libc++` 16-Byte `shared_ptr` `std::__1::vector<T>` Growth & `push_back(T&&)` Proofs

Placement-generic **ProofLib V5 Tier 0 (`MidProg`)** machine-code proofs for arbitrary 16-byte
`std::shared_ptr`-layout move-and-zero element types over `CxxVecAt` / `CxxVecAtPtr` + `CxxElemsAt`:
1. `vecSharedPtr16EmplaceBackSlowCanonAtom` (`79` insns): `__emplace_back_slow_path(T&&)` with
   live-only veneers (`0x6c` `_Znwm`, `0x114` `_ZdlPvm`; dead `0xf0`/`0x134`/`0x138` unconstrained),
   full `AtomVeneersLoaded`, and `CxxAbiIface` specializations.
2. `vecSharedPtr16PushBackRvalCanonAtom` (`19` insns): `push_back(T&&)` in-place fast path and
   slow-path delegation (standalone, bundled, and `CxxAbiIface`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Generated.VecSharedPtr16EmplaceBackSlowDecomp
open VerifiedLibraries.Libcxx.Generated.VecSharedPtr16PushBackRvalDecomp

/-! ## 1. Growth Capacity, 16-Byte `shared_ptr` Element Representation, & Live Veneers -/

public section

/-- Growth capacity chosen by `__emplace_back_slow_path`: `max (2 * cap) (len + 1)`. -/
@[expose] def vecSharedPtr16NewCap (cap len : Nat) : Nat := Nat.max (2 * cap) (len + 1)

/-- Growth capacity when `push_back(T&&)` enters the slow path (`cap = len`). -/
@[expose] def vecSharedPtr16PushGrowCap (len : Nat) : Nat := vecSharedPtr16NewCap len len

/-- Raw 16-byte `(ptr, ctrl)` slot representation: two adjacent 64-bit LE words at `p`, `p + 8`. -/
@[expose] def sharedPtr16RawRep (p : BitVec 64) (w : BitVec 64 × BitVec 64) : SepProp :=
  ptsToU64 p .full w.1 ∗ ptsToU64 (p + 8#64) .full w.2

/-- Relocation contract for a 16-byte `shared_ptr`-layout element `elemRep`: exposes its two 64-bit
    slot words `(ptr, ctrl)` at `p` while keeping external control-block ownership in the wand. -/
@[expose] def SharedPtr16Movable {α : Type} (elemRep : BitVec 64 → α → SepProp) : Prop :=
  ∀ (p : BitVec 64) (a : α),
    elemRep p a ⊢ ∃ₛ w : BitVec 64 × BitVec 64,
      sharedPtr16RawRep p w ∗ (∀ₛ q : BitVec 64, sharedPtr16RawRep q w -∗ elemRep q a)

theorem sharedPtr16RawRep_movable : SharedPtr16Movable sharedPtr16RawRep := by
  intro _ w; refine Entails.trans ?_ (sepExists_intro _ w)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (sepConj_mono_right _ (sepForall_intro fun _ => sepImp_intro (Entails.trans (Entails.of_eq (emp_sepConj _)) Entails.rfl)))

theorem sharedPtr16Movable_of_raw_sep {α : Type}
    (words : α → BitVec 64 × BitVec 64) (extra : α → SepProp) :
    SharedPtr16Movable (fun p a => sharedPtr16RawRep p (words a) ∗ extra a) := by
  intro _ a; refine Entails.trans ?_ (sepExists_intro _ (words a))
  exact sepConj_mono_right _ (sepForall_intro fun _ => sepImp_intro (by dsimp only; sep_perm))

theorem sharedPtr16Movable_of_bytes {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hLen : ∀ a, (elemBytes a).length = 16)
    (hTo : ∀ p a, elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hFrom : ∀ p a, ptsTo p .full (elemBytes a) ⊢ elemRep p a) :
    SharedPtr16Movable elemRep := by
  intro p a
  let w0 : BitVec 64 := AsmCore.word64OfBytesLE (elemBytes a) 0
  let w1 : BitVec 64 := AsmCore.word64OfBytesLE (elemBytes a) 8
  have hBytes : elemBytes a = AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1 := by
    have h0 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := elemBytes a) (off := 0) (by rw [hLen a]; omega)
    have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := elemBytes a) (off := 8) (by rw [hLen a]; omega)
    have hD : ((elemBytes a).drop 8).take 8 = (elemBytes a).drop 8 := by
      rw [List.take_of_length_le]; rw [List.length_drop, hLen a]; omega
    rw [h0, h1, List.drop_zero, hD, List.take_append_drop]
  refine Entails.trans (hTo p a) ?_; rw [hBytes, ptsToU64_pair_eq]
  refine Entails.trans ?_ (sepExists_intro _ (w0, w1))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (sepConj_mono_right _ (sepForall_intro fun q => sepImp_intro ?_))
  refine Entails.trans (Entails.of_eq (emp_sepConj _)) (Entails.trans ?_ (hFrom q a))
  rw [hBytes, ptsToU64_pair_eq]; exact Entails.rfl

/-- Live-only veneers (`0x6c` `_Znwm`, `0x114` `_ZdlPvm`) for `vecSharedPtr16EmplaceBackSlow`;
    dead sites (`0xf0`, `0x134`, `0x138`) are unconstrained. -/
@[expose] def VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ (r.offset = 0x6c ∨ r.offset = 0x114) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecSharedPtr16EmplaceBackSlowLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded real pl) := by
  unfold VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded; infer_instance

theorem vecSharedPtr16EmplaceBackSlowLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h6c : pl.veneerAt real.id 0x6c = none) (h114 : pl.veneerAt real.id 0x114 = none) :
    emp ⊢ VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded real pl := by
  unfold VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono
    (sepForall_intro fun _ => sepForall_intro fun _ => sepImp_intro (pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_)))
  rcases hOff with h | h
  · rw [h, h6c] at hVen; cases hVen
  · rw [h, h114] at hVen; cases hVen

theorem vecSharedPtr16EmplaceBackSlowLiveVeneersLoaded_of_atomVeneersLoaded {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded real pl := by
  unfold AtomVeneersLoaded VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro
    (pure_sepConj_elim_right fun ⟨hMem, hKind, _, hVen⟩ => ?_))
  exact Entails.trans (Entails.trans (sepForall_elim _ r) (sepForall_elim _ v))
    (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hVen⟩)) (sepImp_mp _ _)))

/-! ## 2. Parametric Callee & Vector Specifications -/

/-- Abstract allocator `_Znwm(reqBytes)` contract. -/
@[expose] def vecSharedPtr16NewSpec (allocPre allocMid : SepProp)
    (block : BitVec 64 → Nat → SepProp) (reqBytes newStack : Nat) : AbiSpec where
  stackNeed := newStack
  pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 reqBytes⌝ ∗ allocPre
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat + reqBytes < 2 ^ 63⌝ ∗
    ptsToUninit rb'.x0 reqBytes ∗ block rb'.x0 reqBytes ∗ allocMid

#derive_abi_frames vecSharedPtr16NewSpec

/-- Abstract allocator `_ZdlPvm(oldBuf, oldBytes)` contract. -/
@[expose] def vecSharedPtr16DeleteSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64) (oldBytes deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = oldBuf ∧ rb.x1 = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
    ptsToUninit oldBuf oldBytes ∗ block oldBuf oldBytes ∗ allocMid
  post := fun _ _ => allocPost

#derive_abi_frames vecSharedPtr16DeleteSpec

/-- Parametric AAPCS64 `AbiSpec` for `__emplace_back_slow_path(T&&)` (`79` insns). -/
@[expose] def vecSharedPtr16EmplaceBackSlowSpec {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr valPtr : BitVec 64) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = valPtr ∧ vecSharedPtr16NewCap cap xs.length < 2 ^ 59⌝ ∗
    CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗ elemRep valPtr newElem ∗ allocPre
  post := fun _ rb' =>
    (∃ₛ newBuf : BitVec 64,
      ⌜rb'.x0 = newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))⌝ ∗
      CxxVecAtPtr block 16 elemRep vecPtr (vecSharedPtr16NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
    sharedPtr16RawRep valPtr (0#64, 0#64) ∗ (if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecSharedPtr16EmplaceBackSlowSpec

/-- V2 `CallSpec` (2 args, 1 ret) for `vecSharedPtr16EmplaceBackSlowSpec`. -/
@[expose] def vecSharedPtr16EmplaceBackSlowCallSpec {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr valPtr : BitVec 64) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec (CallSig.c 2 1 (80 + Nat.max newStack deleteStack) .sysv)
    (vecSharedPtr16EmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
      vecPtr valPtr cap oldBuf xs newElem newStack deleteStack)

/-- Budgeted `CxxAbiIface` specialization of `vecSharedPtr16EmplaceBackSlowSpec`. -/
@[expose] def vecSharedPtr16EmplaceBackSlowCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (vecPtr valPtr : BitVec 64)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α) (physAvail slotsAvail : Nat) : AbiSpec :=
  let reqBytes := 16 * vecSharedPtr16NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  vecSharedPtr16EmplaceBackSlowSpec elemRep cxx.Block (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid) (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (16 * cap)) slotsMid)
    vecPtr valPtr cap oldBuf xs newElem cxx.newStackNeed cxx.deleteStackNeed

/-- V2 `CallSpec` for `vecSharedPtr16EmplaceBackSlowCxxAbiSpec`. -/
@[expose] def vecSharedPtr16EmplaceBackSlowCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (vecPtr valPtr : BitVec 64)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α) (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec (CallSig.c 2 1 (80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecSharedPtr16EmplaceBackSlowCxxAbiSpec cxx elemRep vecPtr valPtr cap oldBuf xs newElem physAvail slotsAvail)

/-- Exposed-pointer `AbiSpec` for `push_back(T&&)` (`19` insns) over `CxxVecAtPtr`. -/
@[expose] def vecSharedPtr16PushBackRvalPtrSpec {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr valPtr : BitVec 64) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (slowStack : Nat) : AbiSpec where
  stackNeed := 32 + slowStack
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = valPtr ∧ (xs.length = cap → vecSharedPtr16NewCap cap xs.length < 2 ^ 59)⌝ ∗
    CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗ elemRep valPtr newElem ∗ allocPre
  post := fun _ _ =>
    let newCap := if xs.length < cap then cap else vecSharedPtr16NewCap cap xs.length
    (∃ₛ newBuf : BitVec 64, CxxVecAtPtr block 16 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
    sharedPtr16RawRep valPtr (0#64, 0#64) ∗
    (if xs.length < cap then allocPre else if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecSharedPtr16PushBackRvalPtrSpec

/-- V2 `CallSpec` (2 args, void) for `vecSharedPtr16PushBackRvalPtrSpec`. -/
@[expose] def vecSharedPtr16PushBackRvalPtrCallSpec {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr valPtr : BitVec 64) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (slowStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec (CallSig.c 2 0 (32 + slowStack) .sysv)
    (vecSharedPtr16PushBackRvalPtrSpec elemRep block allocPre allocMid allocPost
      vecPtr valPtr cap oldBuf xs newElem slowStack)

/-- Existential-`CxxVecAt` `AbiSpec` for `push_back(T&&)` (`19` insns). -/
@[expose] def vecSharedPtr16PushBackRvalSpec {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr valPtr : BitVec 64) (xs : List α) (newElem : α) (slowStack : Nat) : AbiSpec where
  stackNeed := 32 + slowStack
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = valPtr ∧ vecSharedPtr16PushGrowCap xs.length < 2 ^ 59⌝ ∗
    CxxVecAt block 16 elemRep vecPtr xs ∗ elemRep valPtr newElem ∗ allocPre
  post := fun _ _ =>
    CxxVecAt block 16 elemRep vecPtr (xs ++ [newElem]) ∗
    sharedPtr16RawRep valPtr (0#64, 0#64) ∗ (allocPre ∨ₛ (if xs.length = 0 then allocMid else allocPost))

#derive_abi_frames vecSharedPtr16PushBackRvalSpec

/-- V2 `CallSpec` (2 args, void) for `vecSharedPtr16PushBackRvalSpec`. -/
@[expose] def vecSharedPtr16PushBackRvalCallSpec {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr valPtr : BitVec 64) (xs : List α) (newElem : α) (slowStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec (CallSig.c 2 0 (32 + slowStack) .sysv)
    (vecSharedPtr16PushBackRvalSpec elemRep block allocPre allocMid allocPost vecPtr valPtr xs newElem slowStack)

/-- Budgeted `CxxAbiIface` specialization of `vecSharedPtr16PushBackRvalSpec`. -/
@[expose] def vecSharedPtr16PushBackRvalCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (vecPtr valPtr : BitVec 64)
    (xs : List α) (newElem : α) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max cxx.newStackNeed cxx.deleteStackNeed
  pre := fun rb =>
    let reqBytes := 16 * vecSharedPtr16PushGrowCap xs.length
    ⌜rb.x0 = vecPtr ∧ rb.x1 = valPtr ∧ reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧ Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail⌝ ∗
    CxxVecAt cxx.Block 16 elemRep vecPtr xs ∗ elemRep valPtr newElem ∗ cxx.Heap physAvail slotsAvail
  post := fun _ _ =>
    let reqBytes := 16 * vecSharedPtr16PushGrowCap xs.length
    CxxVecAt cxx.Block 16 elemRep vecPtr (xs ++ [newElem]) ∗ sharedPtr16RawRep valPtr (0#64, 0#64) ∗
    (∃ₛ phys' slots' : Nat,
      ⌜physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ phys' ∧
        slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slots'⌝ ∗ cxx.Heap phys' slots')

#derive_abi_frames vecSharedPtr16PushBackRvalCxxAbiSpec

/-- V2 `CallSpec` for `vecSharedPtr16PushBackRvalCxxAbiSpec`. -/
@[expose] def vecSharedPtr16PushBackRvalCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (vecPtr valPtr : BitVec 64)
    (xs : List α) (newElem : α) (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec (CallSig.c 2 0 (112 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecSharedPtr16PushBackRvalCxxAbiSpec cxx elemRep vecPtr valPtr xs newElem physAvail slotsAvail)

end -- public section

/-! ## 3. Private Placement, Veneer, Memory, & Arithmetic Helpers -/

private theorem codeAtomRealizesWords_eq_of_singleReloc (atom : CodeAtom)
    (pl₁ pl₂ : LinkPlacement) (base : BitVec 64)
    (hNoAdrp : ∀ off, relaxableAdrpAddAt atom off = none)
    (hNoGot : ∀ off, relaxableGotPairAt atom off = none)
    (hNoTls : ∀ off, relaxableTlsIePairAt atom off = none)
    (hRel : ∀ (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite),
      relocSiteAt atom.relocs off = some r →
      singleRelocRealizesWord atom.id pl₁ pc off w0 wElf r =
        singleRelocRealizesWord atom.id pl₂ pc off w0 wElf r) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom pl₁ base fuel off atomRest sliceRest =
      codeAtomRealizesWords atom pl₂ base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
      simp only [codeAtomRealizesWords]
      cases hR : relocSiteAt atom.relocs off with
      | none => rfl
      | some r => exact hRel _ off _ _ r hR
  | k' + 2, off, atomRest, sliceRest => by
      simp only [codeAtomRealizesWords, hNoAdrp off, hNoGot off, hNoTls off]
      have hTail := codeAtomRealizesWords_eq_of_singleReloc atom pl₁ pl₂ base
        hNoAdrp hNoGot hNoTls hRel (k' + 1) (off + 4) (atomRest.drop 4) (sliceRest.drop 4)
      cases hR : relocSiteAt atom.relocs off with
      | none => simp only [hTail]
      | some r => simp only [hRel _ off _ _ r hR, hTail]

private theorem codeAtomLoaded_eq_of_singleReloc (atom : CodeAtom) (pl₁ pl₂ : LinkPlacement)
    (hAddr : pl₁.atomAddr atom.id = pl₂.atomAddr atom.id)
    (hNoAdrp : ∀ off, relaxableAdrpAddAt atom off = none)
    (hNoGot : ∀ off, relaxableGotPairAt atom off = none)
    (hNoTls : ∀ off, relaxableTlsIePairAt atom off = none)
    (hRel : ∀ (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite),
      relocSiteAt atom.relocs off = some r →
      singleRelocRealizesWord atom.id pl₁ pc off w0 wElf r =
        singleRelocRealizesWord atom.id pl₂ pc off w0 wElf r) :
    CodeAtomLoaded atom pl₁ = CodeAtomLoaded atom pl₂ := by
  unfold CodeAtomLoaded codeAtomRealizesSlice
  rw [hAddr]
  congr 1; funext slice; congr 1; congr 1
  dsimp only
  rw [codeAtomRealizesWords_eq_of_singleReloc atom pl₁ pl₂ (pl₂.atomAddr atom.id)
    hNoAdrp hNoGot hNoTls hRel]

/-- Absorb any veneer at the dead `+0xf0` (`__release_weak`) call site into `symAddr` so
    `pl'.veneerAt canonId 0xf0 = none` while preserving `CodeAtomLoaded` identically. -/
private def slowPlNoF0Veneer (pl0 : LinkPlacement) : LinkPlacement :=
  { pl0 with
    veneerAt := fun id off =>
      if id == canonVecSharedPtr16EmplaceBackSlowId && off == 0xf0 then none
      else pl0.veneerAt id off
    symAddr := fun s =>
      if s == vecSharedPtr16ReleaseWeakSym then
        (pl0.veneerAt canonVecSharedPtr16EmplaceBackSlowId 0xf0).getD
          (pl0.symAddr vecSharedPtr16ReleaseWeakSym)
      else pl0.symAddr s }

private theorem slowPlNoF0Veneer_codeAtomLoaded (pl0 : LinkPlacement) :
    CodeAtomLoaded vecSharedPtr16EmplaceBackSlowCanonAtom pl0 ⊢
      CodeAtomLoaded vecSharedPtr16EmplaceBackSlowCanonAtom (slowPlNoF0Veneer pl0) := by
  have hNoCall : ∀ r ∈ vecSharedPtr16EmplaceBackSlowCanonAtom.relocs, r.kind = .call26 := by decide
  refine Entails.of_eq (codeAtomLoaded_eq_of_singleReloc _ _ _ rfl ?_ ?_ ?_ ?_)
  · intro off; unfold relaxableAdrpAddAt
    cases hRel : relocSiteAt vecSharedPtr16EmplaceBackSlowCanonAtom.relocs off with
    | none => rfl | some r => simp [hNoCall r (relocSiteAt_some hRel).1]
  · intro off; unfold relaxableGotPairAt
    cases hRel : relocSiteAt vecSharedPtr16EmplaceBackSlowCanonAtom.relocs off with
    | none => rfl | some r => simp [hNoCall r (relocSiteAt_some hRel).1]
  · intro off; unfold relaxableTlsIePairAt
    cases hRel : relocSiteAt vecSharedPtr16EmplaceBackSlowCanonAtom.relocs off with
    | none => rfl | some r => simp [hNoCall r (relocSiteAt_some hRel).1]
  · intro pc off w0 wElf r hRel
    have hMem := (relocSiteAt_some hRel).1; have hOff := (relocSiteAt_some hRel).2
    have hRels : vecSharedPtr16EmplaceBackSlowCanonAtom.relocs =
      [{ offset := 0x6c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
       { offset := 0xf0, kind := .call26, target := .sym vecSharedPtr16ReleaseWeakSym true, addend := 0 },
       { offset := 0x114, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
       { offset := 0x134, kind := .call26, target := .sym vecSharedPtr16ThrowLenSym true, addend := 0 },
       { offset := 0x138, kind := .call26, target := .sym vecSharedPtr16ThrowBadArraySym true, addend := 0 }] := rfl
    rw [hRels] at hMem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    have hId : vecSharedPtr16EmplaceBackSlowCanonAtom.id = canonVecSharedPtr16EmplaceBackSlowId := rfl
    rcases hMem with rfl | rfl | rfl | rfl | rfl <;>
    · subst hOff; rw [hId]
      simp [singleRelocRealizesWord, slowPlNoF0Veneer, LinkPlacement.resolveTarget,
        LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget,
        vecSharedPtr16ReleaseWeakSym, vecSharedPtr16ThrowLenSym, vecSharedPtr16ThrowBadArraySym]

private theorem slowPlNoF0Veneer_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isVecSharedPtr16EmplaceBackSlowAtom real = true) :
    VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecSharedPtr16EmplaceBackSlowCanonAtom
        vecSharedPtr16EmplaceBackSlow_hints
        (slowPlNoF0Veneer (vecSp16SlowPlacement pl real.id
          (real.relocs.getD 1 vecSp16DummyReloc)
          (real.relocs.getD 3 vecSp16DummyReloc)
          (real.relocs.getD 4 vecSp16DummyReloc))) := by
  unfold isVecSharedPtr16EmplaceBackSlowAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hLen⟩, hR0⟩, _⟩, _⟩, hR2⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hMatch
  let r0 : RelocSite := { offset := 0x6c, kind := .call26, target := .sym "_Znwm" false, addend := 0 }
  let r2 : RelocSite := { offset := 0x114, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
  have hMem0 : r0 ∈ real.relocs := by
    rw [show r0 = real.relocs.getD 0 vecSp16DummyReloc from hR0.symm]
    cases hr : real.relocs with | nil => simp [hr] at hLen | cons _ _ => simp
  have hMem2 : r2 ∈ real.relocs := by
    rw [show r2 = real.relocs.getD 2 vecSp16DummyReloc from hR2.symm]
    rcases hr : real.relocs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [hr] at hLen ⊢
  unfold VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, _, hLive, hVen⟩ => ?_
  have hRels : vecSharedPtr16EmplaceBackSlowCanonAtom.relocs =
      [r0, { offset := 0xf0, kind := .call26, target := .sym vecSharedPtr16ReleaseWeakSym true, addend := 0 },
       r2, { offset := 0x134, kind := .call26, target := .sym vecSharedPtr16ThrowLenSym true, addend := 0 },
       { offset := 0x138, kind := .call26, target := .sym vecSharedPtr16ThrowBadArraySym true, addend := 0 }] := rfl
  rw [hRels] at hMem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  have hCanonId : vecSharedPtr16EmplaceBackSlowCanonAtom.id = canonVecSharedPtr16EmplaceBackSlowId := rfl
  rcases hMem with rfl | rfl | rfl | rfl | rfl
  · have hVen' : pl.veneerAt real.id 0x6c = some v := by
      rw [hCanonId] at hVen; simpa [slowPlNoF0Veneer, r0] using hVen
    have hRes : (slowPlNoF0Veneer (vecSp16SlowPlacement pl real.id (real.relocs.getD 1 vecSp16DummyReloc)
        (real.relocs.getD 3 vecSp16DummyReloc) (real.relocs.getD 4 vecSp16DummyReloc))).resolveTarget
        (.sym "_Znwm" false) 0 = pl.resolveTarget (.sym "_Znwm" false) 0 := by
      simp [slowPlNoF0Veneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase, vecSharedPtr16ReleaseWeakSym]
    dsimp only [r0]; rw [hRes]
    exact Entails.trans (sepForall_elim _ r0) (Entails.trans (sepForall_elim _ v)
      (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem0, Or.inl rfl, Or.inl rfl, hVen'⟩)) (sepImp_mp _ _))))
  · rw [hCanonId] at hVen; simp [slowPlNoF0Veneer] at hVen
  · have hVen' : pl.veneerAt real.id 0x114 = some v := by
      rw [hCanonId] at hVen; simpa [slowPlNoF0Veneer, r2] using hVen
    have hRes : (slowPlNoF0Veneer (vecSp16SlowPlacement pl real.id (real.relocs.getD 1 vecSp16DummyReloc)
        (real.relocs.getD 3 vecSp16DummyReloc) (real.relocs.getD 4 vecSp16DummyReloc))).resolveTarget
        (.sym "_ZdlPvm" false) 0 = pl.resolveTarget (.sym "_ZdlPvm" false) 0 := by
      simp [slowPlNoF0Veneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase, vecSharedPtr16ReleaseWeakSym]
    dsimp only [r2]; rw [hRes]
    exact Entails.trans (sepForall_elim _ r2) (Entails.trans (sepForall_elim _ v)
      (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem2, Or.inl rfl, Or.inr rfl, hVen'⟩)) (sepImp_mp _ _))))
  all_goals
    exfalso
    rcases hLive with ⟨b, hbMem, hbDead, hLo, hHi⟩
    simp only [vecSharedPtr16EmplaceBackSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hbMem
    rcases hbMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only at hbDead hLo hHi; omega)

private theorem pushPl_atomVeneersLoaded {real : CodeAtom} {pl : LinkPlacement}
    {slowTgt : TargetRef} (hMatch : isVecSharedPtr16PushBackRvalAtom slowTgt real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecSharedPtr16PushBackRvalCanonAtom
        (vecSp16PushBackPlacement pl real.id slowTgt) := by
  unfold isVecSharedPtr16PushBackRvalAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRelEq⟩, _⟩ := hMatch
  let rReal : RelocSite := { offset := 0x30, kind := .call26, target := slowTgt, addend := 0 }
  unfold AtomVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, _, hVen⟩ => ?_
  have hRels : vecSharedPtr16PushBackRvalCanonAtom.relocs =
      [{ offset := 0x30, kind := .call26, target := .sym vecSharedPtr16SlowSym true, addend := 0 }] := rfl
  rw [hRels, List.mem_singleton] at hMem; subst hMem
  have hCanonId : vecSharedPtr16PushBackRvalCanonAtom.id = canonVecSharedPtr16PushBackRvalId := rfl
  have hVen' : pl.veneerAt real.id 0x30 = some v := by
    rw [hCanonId] at hVen; simpa [vecSp16PushBackPlacement] using hVen
  have hRes : (vecSp16PushBackPlacement pl real.id slowTgt).resolveTarget
      (.sym vecSharedPtr16SlowSym true) 0 = pl.resolveTarget slowTgt 0 := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  dsimp only; rw [hRes]
  exact Entails.trans (sepForall_elim _ rReal) (Entails.trans (sepForall_elim _ v)
    (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (sepConj_mono_right _ (pure_intro ⟨by rw [hRelEq]; simp [rReal], Or.inl rfl, hVen'⟩))
        (sepImp_mp _ _))))

private theorem cxxVecBufOwn_extract {α : Type} (block : BitVec 64 → Nat → SepProp)
    (elemRep : BitVec 64 → α → SepProp) (cap : Nat) (oldBuf : BitVec 64) (xs : List α) :
    CxxVecBufOwn block 16 elemRep cap oldBuf xs ⊢
      ⌜xs.length ≤ cap ∧ (cap = 0 → xs = [] ∧ oldBuf = 0#64) ∧
        (cap ≠ 0 → xs.length ≤ cap ∧ oldBuf ≠ 0#64 ∧ oldBuf.toNat + 16 * cap < 2 ^ 63)⌝ ∗
      CxxElemsAt 16 elemRep oldBuf xs ∗
      ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ∗
      (if cap = 0 then emp else block oldBuf (16 * cap)) := by
  unfold CxxVecBufOwn
  by_cases hCap : cap = 0
  · simp only [hCap, ↓reduceIte]
    refine pure_elim fun ⟨hxs, hbuf⟩ => ?_
    have hEmp : CxxElemsAt 16 elemRep oldBuf xs ∗
        ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * xs.length)) (16 * (0 - xs.length)) ∗ emp = emp := by
      rw [hxs, hbuf]; simp [CxxElemsAt, ptsToUninit_zero]
    rw [hEmp, sepConj_emp]
    exact pure_intro ⟨by rw [hxs]; simp, fun _ => ⟨hxs, hbuf⟩, fun h => (h rfl).elim⟩
  · simp only [hCap, ↓reduceIte]
    refine pure_sepConj_elim_left fun hInfo => ?_
    exact pure_sepConj_intro_left ⟨hInfo.1, fun h => h.elim, fun _ => hInfo⟩ Entails.rfl

private theorem cxxVecBufOwn_len_le {α : Type} (block : BitVec 64 → Nat → SepProp)
    (elemRep : BitVec 64 → α → SepProp) (cap : Nat) (oldBuf : BitVec 64) (xs : List α) :
    CxxVecBufOwn block 16 elemRep cap oldBuf xs ⊢
      ⌜xs.length ≤ cap⌝ ∗ CxxVecBufOwn block 16 elemRep cap oldBuf xs := by
  unfold CxxVecBufOwn
  by_cases hCap : cap = 0
  · simp only [hCap, ↓reduceIte]
    exact pure_elim fun h => pure_sepConj_intro_left (by rw [h.1]; simp) (pure_intro h)
  · simp only [hCap, ↓reduceIte]
    refine pure_sepConj_elim_left fun hInfo => ?_
    exact pure_sepConj_intro_left hInfo.1 (pure_sepConj_intro_left hInfo Entails.rfl)

private theorem abiCallOk_lift_exists {α : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {outSpec : AbiSpec}
    (spec : α → AbiSpec) (T : α → SepProp)
    (hsn : ∀ a, (spec a).stackNeed ≤ outSpec.stackNeed)
    (hpre : ∀ rb, outSpec.pre rb ⊢ ∃ₛ a : α, (spec a).pre rb ∗ T a)
    (hpost : ∀ a rb rb', (spec a).post rb rb' ∗ T a ⊢ outSpec.post rb rb')
    (hok : ∀ a, AbiCallOk onExit entry ctx (spec a)) :
    AbiCallOk onExit entry ctx outSpec := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
      (by simp only [sepExists_sepConj_right]; exact Entails.rfl)) ?_
  refine Reaches.exists_left fun a => ?_
  have ha := (AbiCallOk.def_iff.mp (hok a)) rb cap hsp (Nat.le_trans (hsn a) hcap)
  refine Reaches.mono_pre (by sep_perm :
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (spec a).pre rb ∗ T a ⊢
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (spec a).pre rb) ∗ T a) ?_
  refine Reaches.mono_post (fun pc' => ?_) (Reaches.frame (T a) ha)
  refine Entails.trans (by sep_perm :
    (⌜pc' = rb.x30⌝ ∗ (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ (spec a).post rb rb')) ∗ T a ⊢
    ⌜pc' = rb.x30⌝ ∗ ((∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ (spec a).post rb rb') ∗ T a)) ?_
  refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
  refine Entails.trans (by sep_perm : _ ⊢ ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ ((spec a).post rb rb' ∗ T a)) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost a rb rb')))

private theorem abiCallOk_pure_pre {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {spec : AbiSpec} {φ : Prop}
    (hpre : ∀ rb, spec.pre rb ⊢ ⌜φ⌝ ∗ spec.pre rb)
    (hok : φ → AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx spec := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
      (by sep_perm :
        _ ⊢ ⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb))) ?_
  exact Reaches.pure_left fun hφ => (AbiCallOk.def_iff.mp (hok hφ)) rb cap hsp hcap

private theorem raw16_to_elemRep {α : Type} {elemRep : BitVec 64 → α → SepProp}
    {p : BitVec 64} {w : BitVec 64 × BitVec 64} {a : α} :
    ((∀ₛ q : BitVec 64, sharedPtr16RawRep q w -∗ elemRep q a) ∗
      ptsTo p .full (AsmCore.leBytes64 w.1) ∗
      ptsTo (p + 8#64) .full (AsmCore.leBytes64 w.2)) ⊢
    elemRep p a := by
  refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ p)) ?_
  refine Entails.trans (by unfold sharedPtr16RawRep ptsToU64; sep_perm :
    _ ⊢ (sharedPtr16RawRep p w -∗ elemRep p a) ∗ sharedPtr16RawRep p w) ?_
  exact sepImp_mp _ _

private theorem vecHdr3_pack {α : Type} (block : BitVec 64 → Nat → SepProp)
    (elemRep : BitVec 64 → α → SepProp)
    {vecPtr buf : BitVec 64} {cap : Nat} {xs : List α}
    (hvecMeta : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hCapPos : cap ≠ 0) (hLenLe : xs.length ≤ cap)
    (hBufNe : buf ≠ 0#64) (hBuf63 : buf.toNat + 16 * cap < 2 ^ 63) :
    (ptsToU64 vecPtr .full buf ∗
      ptsToU64 (vecPtr + 8#64) .full (buf + BitVec.ofNat 64 (16 * xs.length)) ∗
      ptsToU64 (vecPtr + 16#64) .full (buf + BitVec.ofNat 64 (16 * cap)) ∗
      CxxElemsAt 16 elemRep buf xs ∗
      ptsToUninit (buf + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ∗
      block buf (16 * cap)) ⊢
    CxxVecAtPtr block 16 elemRep vecPtr cap buf xs := by
  unfold CxxVecAtPtr CxxVecBufOwn
  simp only [hCapPos, ↓reduceIte]
  refine pure_sepConj_intro_left hvecMeta ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 vecPtr .full buf ∗ ptsToU64 (vecPtr + 8#64) .full (buf + BitVec.ofNat 64 (16 * xs.length)) ∗
      ptsToU64 (vecPtr + 16#64) .full (buf + BitVec.ofNat 64 (16 * cap)) ∗
      (CxxElemsAt 16 elemRep buf xs ∗
        ptsToUninit (buf + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ∗
        block buf (16 * cap))) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨hLenLe, hBufNe, hBuf63⟩ Entails.rfl)))

private theorem cxxAbi_vecSp16New_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {reqBytes physAvail slotsAvail : Nat}
    (hPos : 0 < reqBytes) (hMax : reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecSharedPtr16NewSpec (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost reqBytes)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes))
        cxx.Block reqBytes cxx.newStackNeed) := by
  have hReq64 : reqBytes < 2 ^ 64 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
  have hNew := AbiCallOk.def_iff.mp (cxx.new_ok_in_ctx hCxx physAvail slotsAvail)
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  simp only [vecSharedPtr16NewSpec]
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 reqBytes⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ cxx.Heap physAvail slotsAvail)) ?_
  refine Reaches.pure_left fun hx0 => ?_
  have hToNat : rb.x0.toNat = reqBytes := by rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hReq64]
  have hMax1 : max rb.x0.toNat 1 = reqBytes := by rw [hToNat]; omega
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) (hNew rb cap hsp hcap))
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    simp only [cxxNewNonOomSpec, hMax1]
    exact pure_sepConj_intro_left ⟨hMax, hPhys, hSlots⟩ Entails.rfl
  · refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    simp only [cxxNewNonOomSpec, hMax1]
    refine pure_sepConj_elim_left fun ⟨hNe, _, hVa, _⟩ => ?_
    have hVa63 : rb'.x0.toNat + reqBytes < 2 ^ 63 := by
      have : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl; omega
    exact pure_sepConj_intro_left ⟨hNe, hVa63⟩ Entails.rfl

private theorem cxxAbi_vecSp16Delete_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (oldBuf : BitVec 64) (oldBytes physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecSharedPtr16DeleteSpec (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail + Mallocng.Pure.freePhysRefund oldBytes) slotsAvail)
        cxx.Block oldBuf oldBytes cxx.deleteStackNeed) :=
  AbiCallOk.conseq
    (spec := freeBlockBudgetSpec cxx.Heap cxx.Block oldBuf oldBytes physAvail slotsAvail cxx.deleteStackNeed)
    (Nat.le_refl _)
    (fun rb => by
      simp only [vecSharedPtr16DeleteSpec, freeBlockBudgetSpec]
      refine pure_sepConj_elim_left fun ⟨h0, _, hNe⟩ => ?_
      exact pure_sepConj_intro_left ⟨h0, hNe⟩ Entails.rfl)
    (fun _ _ => by simp only [vecSharedPtr16DeleteSpec, freeBlockBudgetSpec]; exact Entails.rfl)
    (AbiCallOk.mono_ctx hCxx (cxx.delete_sized_block_ok oldBuf oldBytes physAvail slotsAvail))

private theorem sharedPtr16RawRep_to_uninit (p : BitVec 64) (w : BitVec 64 × BitVec 64) :
    sharedPtr16RawRep p w ⊢ |==> ptsToUninit p 16 := by
  unfold sharedPtr16RawRep
  have h1 := AtomSep.ptsToU64_to_uninit p w.1
  have h2 := AtomSep.ptsToU64_to_uninit (p + 8#64) w.2
  refine Entails.trans (sepConj_mono h1 h2) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine bupd_mono ?_
  exact Entails.of_eq (ptsToUninit_split p 8 8 (by omega)).symm

private theorem cxxElemsAt_raw16_to_uninit (p : BitVec 64) :
    ∀ (ws : List (BitVec 64 × BitVec 64)), 16 * ws.length ≤ 2 ^ 64 →
      CxxElemsAt 16 sharedPtr16RawRep p ws ⊢ |==> ptsToUninit p (16 * ws.length)
  | [], _ => by
      simp only [CxxElemsAt, List.length_nil, Nat.mul_zero, ptsToUninit_zero]
      exact bupd_intro emp
  | w :: rest, hBnd => by
      simp only [List.length_cons] at hBnd
      simp only [CxxElemsAt, List.length_cons]
      have hHead := sharedPtr16RawRep_to_uninit p w
      have hTail := cxxElemsAt_raw16_to_uninit (p + 16#64) rest (by omega)
      refine Entails.trans (sepConj_mono hHead hTail) ?_
      refine Entails.trans (bupd_sepConj _ _) ?_
      refine bupd_mono ?_
      have hJoin := (ptsToUninit_split p 16 (16 * rest.length) (by omega)).symm
      have hLen : 16 + 16 * rest.length = 16 * (rest.length + 1) := by omega
      rw [hLen] at hJoin
      exact Entails.of_eq hJoin

private theorem vecSp16_grow_arith (len cap : Nat) (hle : len ≤ cap)
    (hCapBnd : vecSharedPtr16NewCap cap len < 2 ^ 59) :
    let newCap := vecSharedPtr16NewCap cap len
    let diffEnd : BitVec 64 := BitVec.ofNat 64 (16 * len)
    let diffCap : BitVec 64 := BitVec.ofNat 64 (16 * cap)
    let size1 := diffEnd.sshiftRight 4 + 1#64
    let doubled := diffCap.sshiftRight 3
    let pick1 := if BitVec.ult size1 doubled then doubled else size1
    let pick2 := if BitVec.ult diffCap 9223372036854775792#64 then pick1 else 1152921504606846975#64
    size1 >>> 60 = 0#64 ∧ pick2 = BitVec.ofNat 64 newCap ∧
    pick2 >>> 60 = 0#64 ∧ pick2 <<< 4 = BitVec.ofNat 64 (16 * newCap) := by
  dsimp only [vecSharedPtr16NewCap] at hCapBnd ⊢
  have hLenBnd : len + 1 < 2 ^ 59 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapBnd
  have h2CapBnd : 2 * cap < 2 ^ 59 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCapBnd
  have hAsr : ∀ (n k : Nat), n < 2 ^ 63 → (BitVec.ofNat 64 n).sshiftRight k = BitVec.ofNat 64 (n / 2 ^ k) := by
    intro n k hn; apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    have hDiv : n / 2 ^ k < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n / 2 ^ k < 2 ^ 64), show 2 * n < 2 ^ 64 by omega,
      show 2 * (n / 2 ^ k) < 2 ^ 64 by omega, ↓reduceIte, Int.shiftRight_eq_div_pow]
    rfl
  have hSize1 : (BitVec.ofNat 64 (16 * len)).sshiftRight 4 + 1#64 = BitVec.ofNat 64 (len + 1) := by
    rw [hAsr _ 4 (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  have hCapAsr : (BitVec.ofNat 64 (16 * cap)).sshiftRight 3 = BitVec.ofNat 64 (2 * cap) := by
    rw [hAsr _ 3 (by omega)]; congr 1; omega
  have hDiffCapLt : BitVec.ult (BitVec.ofNat 64 (16 * cap)) 9223372036854775792#64 = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, Nat.mod_eq_of_lt (by omega : 16 * cap < 2 ^ 64)]; omega
  have hUlt : BitVec.ult (BitVec.ofNat 64 (len + 1)) (BitVec.ofNat 64 (2 * cap)) = decide (len + 1 < 2 * cap) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * cap < 2 ^ 64)]
  have hPick2 : (if BitVec.ult (BitVec.ofNat 64 (16 * cap)) 9223372036854775792#64 then
      (if BitVec.ult ((BitVec.ofNat 64 (16 * len)).sshiftRight 4 + 1#64) ((BitVec.ofNat 64 (16 * cap)).sshiftRight 3)
       then (BitVec.ofNat 64 (16 * cap)).sshiftRight 3 else (BitVec.ofNat 64 (16 * len)).sshiftRight 4 + 1#64)
    else 1152921504606846975#64) = BitVec.ofNat 64 (Nat.max (2 * cap) (len + 1)) := by
    rw [hDiffCapLt, hSize1, hCapAsr, hUlt]
    by_cases h : len + 1 < 2 * cap <;>
      (simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1; simp [Nat.max_def]; omega)
  refine ⟨?_, hPick2, ?_, ?_⟩
  · rw [hSize1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len + 1 < 2 ^ 64)]; omega
  · rw [hPick2]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : Nat.max (2 * cap) (len + 1) < 2 ^ 64)]; omega
  · rw [hPick2]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : Nat.max (2 * cap) (len + 1) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * Nat.max (2 * cap) (len + 1) < 2 ^ 64)]; omega

/-! ## 4. Private V5 Tier 0 (`MidProg`) Proofs for `__emplace_back_slow_path` -/

private theorem ptsTo_leBytes128_zero (p : BitVec 64) :
    ptsTo p .full (AsmCore.leBytes128 0#128) = sharedPtr16RawRep p (0#64, 0#64) := by
  have h0 : AsmCore.leBytes128 0#128 = AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64 := by
    decide
  rw [h0, ptsToU64_pair_eq]
  rfl

private theorem bv64_add_ofNat_ne (base : BitVec 64) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := by
  intro hEq
  have hOf : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
    have h1 := congrArg (fun x => x - base) hEq
    have hCancel : ∀ y : BitVec 64, base + y - base = y := fun y => by
      rw [BitVec.add_comm]; exact BitVec.add_sub_cancel y base
    rwa [hCancel, hCancel] at h1
  have hNat := congrArg BitVec.toNat hOf
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hNat
  exact hne hNat

private theorem vecSp16_block4_copy_loop
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {α : Type} {elemRep : BitVec 64 → α → SepProp} (hMove : SharedPtr16Movable elemRep)
    {vecPtr oldBuf newBuf newEnd newCapEnd : BitVec 64} {totalLen : Nat}
    (hTot : 16 * totalLen < 2 ^ 63) :
    ∀ (rem done : List α) (Q : SepProp),
      done.length + rem.length = totalLen → rem ≠ [] →
      ((Q ∗ CxxElemsAt 16 sharedPtr16RawRep oldBuf (List.replicate totalLen (0#64, 0#64)) ∗
        CxxElemsAt 16 elemRep newBuf (done ++ rem)) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
          vecSharedPtr16EmplaceBackSlow_l2 ab retPost tailPost (fun o _ => onExit o) 5
          [Val.int .w64 vecPtr, Val.int .w64 oldBuf, Val.int .w64 newEnd,
           Val.int .w64 newCapEnd, Val.int .w64 newBuf,
           Val.int .w64 (oldBuf + BitVec.ofNat 64 (16 * totalLen))]) →
      (Q ∗ CxxElemsAt 16 sharedPtr16RawRep oldBuf (List.replicate done.length (0#64, 0#64)) ∗
        CxxElemsAt 16 elemRep (oldBuf + BitVec.ofNat 64 (16 * done.length)) rem ∗
        CxxElemsAt 16 elemRep newBuf done ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (16 * done.length)) (16 * rem.length)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        vecSharedPtr16EmplaceBackSlow_l2 ab retPost tailPost (fun o _ => onExit o) 4
        [Val.int .w64 (oldBuf + BitVec.ofNat 64 (16 * done.length)),
         Val.int .w64 (newBuf + BitVec.ofNat 64 (16 * done.length)),
         Val.int .w64 vecPtr, Val.int .w64 oldBuf, Val.int .w64 newEnd,
         Val.int .w64 newCapEnd, Val.int .w64 newBuf,
         Val.int .w64 (oldBuf + BitVec.ofNat 64 (16 * totalLen))]
  | [], _, _, _, hNe, _ => (hNe rfl).elim
  | x :: rest, done, Q, hSum, _, hCont => by
      simp only [List.length_cons] at hSum
      let curOld : BitVec 64 := oldBuf + BitVec.ofNat 64 (16 * done.length)
      let curNew : BitVec 64 := newBuf + BitVec.ofNat 64 (16 * done.length)
      let oldZ := CxxElemsAt 16 sharedPtr16RawRep oldBuf (List.replicate done.length (0#64, 0#64))
      let newD := CxxElemsAt 16 elemRep newBuf done
      have hNextOld : curOld + 16#64 = oldBuf + BitVec.ofNat 64 (16 * (done.length + 1)) := by
        dsimp only [curOld]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      have hNextNew : curNew + 16#64 = newBuf + BitVec.ofNat 64 (16 * (done.length + 1)) := by
        dsimp only [curNew]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      have hUninit : ptsToUninit curNew (16 * (rest.length + 1)) =
          (ptsToUninit curNew 8 ∗ ptsToUninit (curNew + 8#64) 8 ∗
            ptsToUninit (curNew + 16#64) (16 * rest.length)) := by
        have hEq : 16 * (rest.length + 1) = 16 + 16 * rest.length := by omega
        rw [hEq, ptsToUninit_split curNew 16 (16 * rest.length) (by omega),
          ptsToUninit_split curNew 8 8 (by omega), sepConj_assoc]
      simp only [CxxElemsAt, List.length_cons]
      rw [show ptsToUninit (newBuf + BitVec.ofNat 64 (16 * done.length)) (16 * (rest.length + 1)) =
        (ptsToUninit curNew 8 ∗ ptsToUninit (curNew + 8#64) 8 ∗
          ptsToUninit (curNew + 16#64) (16 * rest.length)) from hUninit]
      refine Entails.trans (by sep_perm :
        _ ⊢ elemRep curOld x ∗ (Q ∗ oldZ ∗ CxxElemsAt 16 elemRep (curOld + 16#64) rest ∗ newD ∗
          ptsToUninit curNew 8 ∗ ptsToUninit (curNew + 8#64) 8 ∗
          ptsToUninit (curNew + 16#64) (16 * rest.length))) ?_
      refine Entails.trans (sepConj_mono_left _ (hMove curOld x)) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun w => ?_
      unfold sharedPtr16RawRep
      prog_steps_block
      have hDoneNew :
          (newD ∗ (∀ₛ q : BitVec 64, sharedPtr16RawRep q w -∗ elemRep q x) ∗
            ptsTo curNew .full (AsmCore.leBytes64 w.1) ∗
            ptsTo (curNew + 8#64) .full (AsmCore.leBytes64 w.2)) ⊢
          CxxElemsAt 16 elemRep newBuf (done ++ [x]) := by
        rw [cxxElemsAt_append]; refine sepConj_mono_right _ ?_
        simp only [CxxElemsAt, sepConj_emp]; exact raw16_to_elemRep
      have hZeroOld :
          (oldZ ∗ ptsTo curOld .full (AsmCore.leBytes128 0#128)) ⊢
          CxxElemsAt 16 sharedPtr16RawRep oldBuf (List.replicate (done.length + 1) (0#64, 0#64)) := by
        rw [ptsTo_leBytes128_zero, List.replicate_succ', cxxElemsAt_append, List.length_replicate]
        refine sepConj_mono_right _ ?_; simp only [CxxElemsAt, sepConj_emp]; exact Entails.rfl
      cases rest with
      | nil =>
          have hDoneLen : done.length + 1 = totalLen := by simp at hSum; omega
          have hEqEnd : curOld + 16#64 = oldBuf + BitVec.ofNat 64 (16 * totalLen) := by
            rw [← hDoneLen]; exact hNextOld
          simp only [show oldBuf + BitVec.ofNat 64 (16 * done.length) + 16#64 = curOld + 16#64 from rfl,
            hEqEnd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ hCont; rw [← hDoneLen]
          simp only [CxxElemsAt, List.length_nil, Nat.mul_zero, ptsToUninit_zero]
          refine Entails.trans (by unfold sharedPtr16RawRep; sep_perm :
            _ ⊢ Q ∗ (oldZ ∗ ptsTo curOld .full (AsmCore.leBytes128 0#128)) ∗
              (newD ∗ (∀ₛ q : BitVec 64, sharedPtr16RawRep q w -∗ elemRep q x) ∗
                ptsTo curNew .full (AsmCore.leBytes64 w.1) ∗
                ptsTo (curNew + 8#64) .full (AsmCore.leBytes64 w.2))) ?_
          exact sepConj_mono_right _ (sepConj_mono hZeroOld hDoneNew)
      | cons y ys =>
          rw [show oldBuf + BitVec.ofNat 64 (16 * done.length) + 16#64 =
                oldBuf + BitVec.ofNat 64 (16 * (done.length + 1)) from hNextOld,
              show newBuf + BitVec.ofNat 64 (16 * done.length) + 16#64 =
                newBuf + BitVec.ofNat 64 (16 * (done.length + 1)) from hNextNew]
          have hNeEnd : (oldBuf + BitVec.ofNat 64 (16 * (done.length + 1)) !=
              oldBuf + BitVec.ofNat 64 (16 * totalLen)) = true := by
            rw [bne_iff_ne]
            exact bv64_add_ofNat_ne oldBuf (by simp at hSum; omega) (by omega) (by simp at hSum; omega)
          simp only [hNeEnd, ↓reduceIte]
          have hIH := vecSp16_block4_copy_loop hMove hTot (y :: ys) (done ++ [x]) Q
            (by simp at hSum ⊢; omega) (by simp) (by simpa [List.append_assoc] using hCont)
          have hLenDone' : (done ++ [x]).length = done.length + 1 := by simp
          rw [hLenDone'] at hIH
          refine Entails.trans ?_ hIH; rw [← hNextOld, ← hNextNew]
          refine Entails.trans (by unfold sharedPtr16RawRep; sep_perm :
            _ ⊢ Q ∗ (oldZ ∗ ptsTo curOld .full (AsmCore.leBytes128 0#128)) ∗
              CxxElemsAt 16 elemRep (curOld + 16#64) (y :: ys) ∗
              (newD ∗ (∀ₛ q : BitVec 64, sharedPtr16RawRep q w -∗ elemRep q x) ∗
                ptsTo curNew .full (AsmCore.leBytes64 w.1) ∗
                ptsTo (curNew + 8#64) .full (AsmCore.leBytes64 w.2)) ∗
              ptsToUninit (curNew + 16#64) (16 * (y :: ys).length)) ?_
          exact sepConj_mono_right _ (sepConj_mono hZeroOld
            (sepConj_mono_right _ (sepConj_mono_left _ hDoneNew)))

private theorem vecSp16_block7_zero_walk
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp}
    {vecPtr oldBuf newBuf newEnd newCapEnd : BitVec 64} {totalLen : Nat}
    (hTot : 16 * totalLen < 2 ^ 63) :
    ∀ (remLen doneLen : Nat) (Q : SepProp),
      doneLen + remLen = totalLen → 0 < remLen →
      ((Q ∗ CxxElemsAt 16 sharedPtr16RawRep oldBuf (List.replicate totalLen (0#64, 0#64))) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
          vecSharedPtr16EmplaceBackSlow_l2 ab retPost tailPost (fun o _ => onExit o) 10
          [Val.int .w64 vecPtr, Val.int .w64 newEnd, Val.int .w64 newCapEnd, Val.int .w64 newBuf]) →
      (Q ∗ CxxElemsAt 16 sharedPtr16RawRep oldBuf (List.replicate doneLen (0#64, 0#64)) ∗
        CxxElemsAt 16 sharedPtr16RawRep (oldBuf + BitVec.ofNat 64 (16 * doneLen))
          (List.replicate remLen (0#64, 0#64))) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        vecSharedPtr16EmplaceBackSlow_l2 ab retPost tailPost (fun o _ => onExit o) 7
        [Val.int .w64 vecPtr, Val.int .w64 (oldBuf + BitVec.ofNat 64 (16 * doneLen)),
         Val.int .w64 newEnd, Val.int .w64 newCapEnd, Val.int .w64 newBuf,
         Val.int .w64 (oldBuf + BitVec.ofNat 64 (16 * totalLen))]
  | 0, _, _, _, hPos, _ => by omega
  | rem' + 1, doneLen, Q, hSum, _, hCont => by
      let cur : BitVec 64 := oldBuf + BitVec.ofNat 64 (16 * doneLen)
      let oldZ := CxxElemsAt 16 sharedPtr16RawRep oldBuf (List.replicate doneLen (0#64, 0#64))
      have hNext : cur + 16#64 = oldBuf + BitVec.ofNat 64 (16 * (doneLen + 1)) := by
        dsimp only [cur]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      simp only [List.replicate_succ, CxxElemsAt, sharedPtr16RawRep]
      prog_steps_block; prog_steps_block
      have hJoinDone :
          (oldZ ∗ ptsToU64 cur .full 0#64 ∗ ptsToU64 (cur + 8#64) .full 0#64) ⊢
          CxxElemsAt 16 sharedPtr16RawRep oldBuf (List.replicate (doneLen + 1) (0#64, 0#64)) := by
        rw [List.replicate_succ', cxxElemsAt_append, List.length_replicate]
        refine sepConj_mono_right _ ?_; simp only [CxxElemsAt, sharedPtr16RawRep, sepConj_emp]; exact Entails.rfl
      cases rem' with
      | zero =>
          have hEqLen : doneLen + 1 = totalLen := by omega
          have hEqEnd : cur + 16#64 = oldBuf + BitVec.ofNat 64 (16 * totalLen) := by rw [← hEqLen]; exact hNext
          simp only [show oldBuf + BitVec.ofNat 64 (16 * doneLen) + 16#64 = cur + 16#64 from rfl,
            hEqEnd, beq_self_eq_true, ↓reduceIte]
          refine Entails.trans ?_ hCont; rw [← hEqLen]; simp only [List.replicate_zero, CxxElemsAt]
          refine Entails.trans (by sep_perm :
            _ ⊢ Q ∗ (oldZ ∗ ptsToU64 cur .full 0#64 ∗ ptsToU64 (cur + 8#64) .full 0#64)) ?_
          exact sepConj_mono_right _ hJoinDone
      | succ rem'' =>
          rw [show oldBuf + BitVec.ofNat 64 (16 * doneLen) + 16#64 =
              oldBuf + BitVec.ofNat 64 (16 * (doneLen + 1)) from hNext]
          have hNeEnd : (oldBuf + BitVec.ofNat 64 (16 * (doneLen + 1)) ==
              oldBuf + BitVec.ofNat 64 (16 * totalLen)) = false := by
            rw [beq_eq_false_iff_ne]; exact bv64_add_ofNat_ne oldBuf (by omega) (by omega) (by omega)
          simp only [hNeEnd, Bool.false_eq_true, ↓reduceIte]
          have hIH := vecSp16_block7_zero_walk hTot (rem'' + 1) (doneLen + 1) Q (by omega) (by omega) hCont
          refine Entails.trans ?_ hIH; rw [← hNext]
          refine Entails.trans (by sep_perm :
            _ ⊢ Q ∗ (oldZ ∗ ptsToU64 cur .full 0#64 ∗ ptsToU64 (cur + 8#64) .full 0#64) ∗
              CxxElemsAt 16 sharedPtr16RawRep (cur + 16#64) (List.replicate (rem'' + 1) (0#64, 0#64))) ?_
          exact sepConj_mono_right _ (sepConj_mono_left _ hJoinDone)

private theorem wpOps_call_arm64
    {envCtx : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P F : SepProp} {spec : V4CallSpec SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets : List Val,
      (spec.post (envGetList env argVars) rets ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (ab := ab) (onExit := onExit) (hCall := hCall) (hPre := hPre) (hCont := hCont)

private theorem matchGprList_1_elim {rets : List Val} {P : List (BitVec 64) → SepProp}
    {F Q : SepProp}
    (h : ∀ r0 : BitVec 64, rets = [Val.int .w64 r0] → (P [r0] ∗ F) ⊢ Q) :
    (matchGprList 1 rets P ∗ F) ⊢ Q := by
  rcases rets with _ | ⟨v0, _ | _⟩
  · exact pure_sepConj_elim_left False.elim
  · cases v0 with
    | int w0 r0 => cases w0 with | w64 => exact h r0 rfl | _ => exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim
  · cases v0 with
    | int w0 _ => cases w0 <;> exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim

private theorem matchGprList_2_elim {args : List Val} {P : List (BitVec 64) → SepProp}
    {Q : SepProp}
    (h : ∀ a0 a1 : BitVec 64, args = [Val.int .w64 a0, Val.int .w64 a1] → P [a0, a1] ⊢ Q) :
    (matchGprList 2 args P ∗ emp) ⊢ Q := by
  rw [sepConj_emp]
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · exact pure_elim False.elim
  · cases v0 with | int w0 _ => cases w0 <;> exact pure_elim False.elim | _ => exact pure_elim False.elim
  · cases v0 with
    | int w0 a0 => cases w0 with
      | w64 => cases v1 with
        | int w1 a1 => cases w1 with | w64 => exact h a0 a1 rfl | _ => exact pure_elim False.elim
        | _ => exact pure_elim False.elim
      | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim
  · cases v0 with
    | int w0 _ => cases w0 with
      | w64 => cases v1 with | int w1 _ => cases w1 <;> exact pure_elim False.elim | _ => exact pure_elim False.elim
      | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim

private theorem vecSp16_block11_finish
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {α : Type} {elemRep : BitVec 64 → α → SepProp}
    {block : BitVec 64 → Nat → SepProp} {allocMid allocPost : SepProp}
    {vecPtr valPtr oldBuf newBuf : BitVec 64} {cap : Nat} {xs : List α} {newElem : α}
    (hvecMeta : vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hnbNe : newBuf ≠ 0#64)
    (hnb63 : newBuf.toNat + 16 * vecSharedPtr16NewCap cap xs.length < 2 ^ 63)
    (hCap0 : cap = 0 → xs = [] ∧ oldBuf = 0#64)
    (hCapPos : cap ≠ 0 → xs.length ≤ cap ∧ oldBuf ≠ 0#64 ∧ oldBuf.toNat + 16 * cap < 2 ^ 63)
    (hDelCall : cap ≠ 0 → envCtx.calls 2 4
      (mkV4GprSpec 4 2 0
        (fun args => ⌜args = [oldBuf, BitVec.ofNat 64 (16 * cap)] ∧ oldBuf ≠ 0#64⌝ ∗
          ptsToUninit oldBuf (16 * cap) ∗ block oldBuf (16 * cap) ∗ allocMid)
        (fun _ _ => allocPost))) :
    let newCap := vecSharedPtr16NewCap cap xs.length
    let newEnd := newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))
    let newCapEnd := newBuf + BitVec.ofNat 64 (16 * newCap)
    let retPost : List Val → SepProp := fun rets => |==> (emp ∗
      matchGprList 1 rets (fun rs => match rs with
        | [ret] =>
            (∃ₛ nb : BitVec 64,
              ⌜ret = nb + BitVec.ofNat 64 (16 * (xs.length + 1))⌝ ∗
              CxxVecAtPtr block 16 elemRep vecPtr newCap nb (xs ++ [newElem])) ∗
            sharedPtr16RawRep valPtr (0#64, 0#64) ∗
            (if cap = 0 then allocMid else allocPost)
        | _ => ⌜False⌝))
    (ptsToU64 vecPtr .full oldBuf ∗
      ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (16 * xs.length)) ∗
      ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (16 * cap)) ∗
      CxxElemsAt 16 elemRep newBuf (xs ++ [newElem]) ∗
      ptsToUninit newEnd (16 * (newCap - (xs.length + 1))) ∗
      block newBuf (16 * newCap) ∗
      sharedPtr16RawRep valPtr (0#64, 0#64) ∗
      (if cap = 0 then emp else ptsToUninit oldBuf (16 * cap) ∗ block oldBuf (16 * cap)) ∗
      allocMid) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
      vecSharedPtr16EmplaceBackSlow_l2 ab retPost tailPost (fun o _ => onExit o) 11
      [Val.int .w64 vecPtr, Val.int .w64 oldBuf, Val.int .w64 newEnd,
       Val.int .w64 newCapEnd, Val.int .w64 newBuf] := by
  intro newCap newEnd newCapEnd retPost
  have hNewCapGe : xs.length + 1 ≤ newCap := Nat.le_max_right (2 * cap) (xs.length + 1)
  let newVecParts : SepProp :=
    ptsToU64 vecPtr .full newBuf ∗ ptsToU64 (vecPtr + 8#64) .full newEnd ∗
    ptsToU64 (vecPtr + 16#64) .full newCapEnd ∗ CxxElemsAt 16 elemRep newBuf (xs ++ [newElem]) ∗
    ptsToUninit newEnd (16 * (newCap - (xs.length + 1))) ∗ block newBuf (16 * newCap)
  have hRetPack : ∀ A : SepProp,
      (newVecParts ∗ sharedPtr16RawRep valPtr (0#64, 0#64) ∗ A) ⊢
      |==> (emp ∗ (∃ₛ nb : BitVec 64, ⌜newEnd = nb + BitVec.ofNat 64 (16 * (xs.length + 1))⌝ ∗
        CxxVecAtPtr block 16 elemRep vecPtr newCap nb (xs ++ [newElem])) ∗
        sharedPtr16RawRep valPtr (0#64, 0#64) ∗ A) := fun A => by
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_right _ (sepConj_mono_left _ ?_))
    have hPack : newVecParts ⊢ CxxVecAtPtr block 16 elemRep vecPtr newCap newBuf (xs ++ [newElem]) := by
      have h := vecHdr3_pack block elemRep (vecPtr := vecPtr) (buf := newBuf) (cap := newCap)
        (xs := xs ++ [newElem]) hvecMeta (by omega) (by simp; omega) hnbNe hnb63
      simpa only [newVecParts, newEnd, newCapEnd, List.length_append, List.length_cons, List.length_nil] using h
    refine Entails.trans hPack (Entails.trans ?_ (sepExists_intro _ newBuf))
    exact pure_sepConj_intro_left rfl Entails.rfl
  prog_steps_block
  by_cases hCap : cap = 0
  · obtain ⟨_, hBuf0⟩ := hCap0 hCap
    simp only [hCap, hBuf0, beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    dsimp only [retPost, matchGprList]; simp only [hCap, ↓reduceIte]
    exact Entails.trans (by unfold newVecParts ptsToU64; sep_perm) (hRetPack allocMid)
  · obtain ⟨_, hBufNe, _⟩ := hCapPos hCap
    have hBeqF : (oldBuf == 0#64) = false := beq_eq_false_iff_ne.mpr hBufNe
    simp only [hCap, hBeqF, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hDiffCap : oldBuf + BitVec.ofNat 64 (16 * cap) - oldBuf = BitVec.ofNat 64 (16 * cap) := by
      rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _
    let keepF : SepProp :=
      ptsTo vecPtr .full (Val.encodeLE MemW.w64 (Val.int W.w64 newBuf)) ∗
      ptsTo (vecPtr + 8#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 newEnd)) ∗
      ptsTo (vecPtr + 16#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 newCapEnd)) ∗
      CxxElemsAt 16 elemRep newBuf (xs ++ [newElem]) ∗
      ptsToUninit newEnd (16 * (newCap - (xs.length + 1))) ∗
      block newBuf (16 * newCap) ∗ sharedPtr16RawRep valPtr (0#64, 0#64)
    refine wpOps_call_arm64 (hDelCall hCap) (F := keepF) ?_ (fun rets => ?_)
    · refine Entails.trans (by dsimp only [keepF]; sep_perm :
        _ ⊢ (ptsToUninit oldBuf (16 * cap) ∗ block oldBuf (16 * cap) ∗ allocMid) ∗ keepF) ?_
      refine sepConj_mono_left _ ?_
      dsimp only [mkV4GprSpec, envGetList, envGet, List.map, matchGprList]; rw [hDiffCap]
      exact pure_sepConj_intro_left ⟨rfl, hBufNe⟩ Entails.rfl
    · cases rets with
      | cons _ _ => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
      | nil =>
          change (allocPost ∗ _) ⊢ _; dsimp only [List.reverse_nil, List.nil_append]
          prog_steps_block
          dsimp only [retPost, matchGprList, keepF, Val.encodeLE, Val.as64]
          simp only [hCap, ↓reduceIte]
          exact Entails.trans (by unfold newVecParts ptsToU64; sep_perm) (hRetPack allocPost)

/-! ## 5. Exported `__emplace_back_slow_path` Theorems (Parametric & `CxxAbiIface`) -/

public section

section SlowParam
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {real : CodeAtom} {α : Type} (elemRep : BitVec 64 → α → SepProp) (hMove : SharedPtr16Movable elemRep)
  (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
  (vecPtr valPtr : BitVec 64) (cap : Nat) (oldBuf : BitVec 64)
  (xs : List α) (newElem : α) (newStack deleteStack : Nat)
include hMove

/-- Placement-generic AAPCS64 `AbiCallOk` proof for LLVM 22 16-byte `shared_ptr`
    `std::__1::vector<T>::__emplace_back_slow_path(T&&)` with live-only veneers (`0x6c` `_Znwm`,
    `0x114` `_ZdlPvm`; dead `0xf0`, `0x134`, `0x138` unconstrained). -/
theorem libcxx_vecSharedPtr16_emplace_back_slow_liveVeneers_abi_ok
    (hMatch : isVecSharedPtr16EmplaceBackSlowAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded real pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecSharedPtr16NewSpec allocPre allocMid block (16 * vecSharedPtr16NewCap cap xs.length) newStack))
    (hDelete : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecSharedPtr16DeleteSpec allocMid allocPost block oldBuf (16 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecSharedPtr16EmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr cap oldBuf xs newElem newStack deleteStack) := by
  let r1 := real.relocs.getD 1 vecSp16DummyReloc
  let r3 := real.relocs.getD 3 vecSp16DummyReloc
  let r4 := real.relocs.getD 4 vecSp16DummyReloc
  let pl0 := vecSp16SlowPlacement pl real.id r1 r3 r4
  let pl' := slowPlNoF0Veneer pl0
  let newCap := vecSharedPtr16NewCap cap xs.length
  let reqBytes := 16 * newCap
  have hAddr' : pl'.atomAddr vecSharedPtr16EmplaceBackSlowCanonAtom.id = pl.atomAddr real.id := by
    change pl0.atomAddr canonVecSharedPtr16EmplaceBackSlowId = pl.atomAddr real.id
    exact vecSp16SlowPlacement_atomAddr pl real.id r1 r3 r4
  have hNewAddr' : pl'.symAddr "_Znwm" = pl.symAddr "_Znwm" := by
    simp [pl', slowPlNoF0Veneer, vecSharedPtr16ReleaseWeakSym, pl0]
  have hDelAddr' : pl'.symAddr "_ZdlPvm" = pl.symAddr "_ZdlPvm" := by
    simp [pl', slowPlNoF0Veneer, vecSharedPtr16ReleaseWeakSym, pl0]
  have hCode' : ctx ⊢ CodeAtomLoaded vecSharedPtr16EmplaceBackSlowCanonAtom pl' :=
    Entails.trans hCode (Entails.trans (vecSharedPtr16EmplaceBackSlow_atomCodeLoaded hMatch)
      (slowPlNoF0Veneer_codeAtomLoaded pl0))
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecSharedPtr16EmplaceBackSlowCanonAtom
      vecSharedPtr16EmplaceBackSlow_hints pl' :=
    Entails.trans hVen (slowPlNoF0Veneer_liveVeneers hMatch)
  let newV4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 1 1 1
      (fun args => ⌜args = [BitVec.ofNat 64 reqBytes]⌝ ∗ allocPre)
      (fun _ rets => match rets with
        | [ptr] => ⌜ptr ≠ 0#64 ∧ ptr.toNat + reqBytes < 2 ^ 63⌝ ∗
            ptsToUninit ptr reqBytes ∗ block ptr reqBytes ∗ allocMid
        | _ => ⌜False⌝)
  let delV4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 4 2 0
      (fun args => ⌜args = [oldBuf, BitVec.ofNat 64 (16 * cap)] ∧ oldBuf ≠ 0#64⌝ ∗
        ptsToUninit oldBuf (16 * cap) ∗ block oldBuf (16 * cap) ∗ allocMid)
      (fun _ _ => allocPost)
  let envCtx : arm64V4Arch.EnvCtx := {
    symAddr := fun s => if s == 0 then pl.symAddr "_Znwm" else if s == 2 then pl.symAddr "_ZdlPvm" else 0#64
    calls := fun s ccId sp =>
      (s = 0 ∧ ccId = 1 ∧ sp = newV4Spec) ∨ (cap ≠ 0 ∧ s = 2 ∧ ccId = 4 ∧ sp = delV4Spec)
    callsInd := fun _ _ _ => False
    callConvs := vecSharedPtr16EmplaceBackSlow_ccTable
  }
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then newStack else if d.sym == 2 then deleteStack else 0
  have hStackLe : ∀ d ∈ vecSharedPtr16EmplaceBackSlow_hints.callees,
      calleeStack d ≤ Nat.max newStack deleteStack := by
    intro d hd; simp only [vecSharedPtr16EmplaceBackSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_max_right _ _
  have hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr real.id) ctx envCtx
      vecSharedPtr16EmplaceBackSlow_cc (80 + Nat.max newStack deleteStack) .sysv
      (FrameChunksAbLayout vecSharedPtr16EmplaceBackSlow_hints.frameSize
        vecSharedPtr16EmplaceBackSlow_hints.chunks) vecSharedPtr16EmplaceBackSlow_l2 := by
    have hL := vecSharedPtr16EmplaceBackSlow_lowerSoundWith_liveVeneers onExit pl' ctx
      envCtx (Nat.max newStack deleteStack) calleeStack hCode' hVen' hStackLe
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [vecSharedPtr16EmplaceBackSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · rcases hCall with ⟨_, _, rfl⟩ | ⟨_, hC, _, _⟩
          · have hLk' : vecSharedPtr16EmplaceBackSlow_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
            rw [hLk'] at hLk; obtain rfl := Option.some.inj hLk
            have hS := callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega)
            simp only [calleeStack, beq_self_eq_true, ↓reduceIte] at hSig; rw [hS] at hSig; obtain rfl := Option.some.inj hSig
            refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
            rw [show pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" by
              simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hNewAddr']]
            exact FnSpecAt.ofAbiCallOk (Nat.le_refl _)
              (fun _ => by simp only [aapcs64GprVals, vecSharedPtr16NewSpec, List.cons.injEq, and_true, reqBytes, newCap]; exact Entails.rfl)
              (fun _ _ => by simp only [aapcs64GprVals, vecSharedPtr16NewSpec, reqBytes, newCap]; exact Entails.rfl)
              hNew (by omega) (by omega)
          · cases hC
        · rcases hCall with ⟨hC, _, _⟩ | ⟨_, hC, _, _⟩ <;> cases hC
        · rcases hCall with ⟨hC, _, _⟩ | ⟨hCapNe, _, _, rfl⟩
          · cases hC
          · have hLk' : vecSharedPtr16EmplaceBackSlow_ccTable.lookup 4 = some (aapcs64CallConv 2 0 0 0 false) := by decide
            rw [hLk'] at hLk; obtain rfl := Option.some.inj hLk
            have hS := callConvToCallSig?_aapcs64C 2 0 deleteStack .sysv (by omega) (by omega)
            change callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) deleteStack .sysv = some sig at hSig
            rw [hS] at hSig; obtain rfl := Option.some.inj hSig
            refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
            rw [show pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = pl.symAddr "_ZdlPvm" by
              simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hDelAddr']]
            exact FnSpecAt.ofAbiCallOk (Nat.le_refl _)
              (fun _ => by simp only [aapcs64GprVals, vecSharedPtr16DeleteSpec, List.cons.injEq, and_true, and_assoc]; exact Entails.rfl)
              (fun _ _ => by simp only [vecSharedPtr16DeleteSpec]; exact Entails.rfl)
              (hDelete hCapNe) (by omega) (by omega))
      (fun _ _ _ _ _ _ hInd => by cases hInd)
    rw [hAddr'] at hL; exact hL
  let entryV4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 1
      (fun args => ⌜args = [vecPtr, valPtr] ∧ newCap < 2 ^ 59⌝ ∗
        CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗ elemRep valPtr newElem ∗ allocPre)
      (fun _ rets => match rets with
        | [ret] =>
            (∃ₛ newBuf : BitVec 64, ⌜ret = newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))⌝ ∗
              CxxVecAtPtr block 16 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
            sharedPtr16RawRep valPtr (0#64, 0#64) ∗ (if cap = 0 then allocMid else allocPost)
        | _ => ⌜False⌝)
  refine AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec vecSharedPtr16EmplaceBackSlow_cc
      (80 + Nat.max newStack deleteStack) entryV4Spec) (Nat.le_refl _)
    (fun rb => by
      have hArgs : readCallConvArgs vecSharedPtr16EmplaceBackSlow_cc rb = [Val.int .w64 rb.x0, Val.int .w64 rb.x1] := rfl
      simp only [V4CallSpec.toAbiSpec, hArgs, entryV4Spec, mkV4GprSpec, matchGprList,
        vecSharedPtr16EmplaceBackSlowSpec, newCap, List.cons.injEq, and_true, and_assoc]
      exact Entails.rfl)
    (fun rb rb' => by
      have hArgs : readCallConvArgs vecSharedPtr16EmplaceBackSlow_cc rb = [Val.int .w64 rb.x0, Val.int .w64 rb.x1] := rfl
      have hRets : readCallConvRets vecSharedPtr16EmplaceBackSlow_cc rb' = [Val.int .w64 rb'.x0] := rfl
      simp only [V4CallSpec.toAbiSpec, hArgs, hRets, entryV4Spec, mkV4GprSpec, matchGprList,
        vecSharedPtr16EmplaceBackSlowSpec, newCap]
      exact Entails.rfl)
    (abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab _ => ?_)
  change (matchGprList 2 args (fun xs' => ⌜xs' = [vecPtr, valPtr] ∧ newCap < 2 ^ 59⌝ ∗
      CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗ elemRep valPtr newElem ∗ allocPre) ∗ emp) ⊢ _
  refine matchGprList_2_elim fun a0 a1 hArgsVal => ?_
  subst hArgsVal
  refine pure_sepConj_elim_left fun ⟨hArgs, hCapBnd⟩ => ?_
  simp only [List.cons.injEq, and_true] at hArgs; obtain ⟨hA0, hA1⟩ := hArgs; subst a0 a1
  let oldHdr : SepProp := ptsToU64 vecPtr .full oldBuf ∗
    ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (16 * xs.length)) ∗
    ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (16 * cap))
  let oldUninitTail : SepProp := ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length))
  let oldBlkOpt : SepProp := if cap = 0 then emp else block oldBuf (16 * cap)
  unfold CxxVecAtPtr
  refine Entails.trans (by dsimp only [oldHdr]; sep_perm :
    _ ⊢ ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      (oldHdr ∗ CxxVecBufOwn block 16 elemRep cap oldBuf xs ∗ elemRep valPtr newElem ∗ allocPre)) ?_
  refine pure_sepConj_elim_left fun hvecMeta => ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (cxxVecBufOwn_extract block elemRep cap oldBuf xs))) ?_
  refine Entails.trans (by dsimp only [oldUninitTail, oldBlkOpt]; sep_perm :
    _ ⊢ ⌜xs.length ≤ cap ∧ (cap = 0 → xs = [] ∧ oldBuf = 0#64) ∧
          (cap ≠ 0 → xs.length ≤ cap ∧ oldBuf ≠ 0#64 ∧ oldBuf.toNat + 16 * cap < 2 ^ 63)⌝ ∗
      (elemRep valPtr newElem ∗ oldHdr ∗ CxxElemsAt 16 elemRep oldBuf xs ∗ oldUninitTail ∗ oldBlkOpt ∗ allocPre)) ?_
  refine pure_sepConj_elim_left fun ⟨hLeCap, hCap0, hCapPos⟩ => ?_
  obtain ⟨hSize1Shr, hPick2Eq, hPick2Shr, hPick2Shl⟩ := vecSp16_grow_arith xs.length cap hLeCap hCapBnd
  refine Entails.trans (sepConj_mono_left _ (hMove valPtr newElem)) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun wVal => ?_
  dsimp only [oldHdr]; unfold sharedPtr16RawRep
  let cfg0 : arm64V4Arch.CallCfg := { tlsBase := 0#64 }
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg0
      vecSharedPtr16EmplaceBackSlow_l2 ab _ _ _ 0 [Val.int .w64 vecPtr, Val.int .w64 valPtr]
  prog_steps_block
  have hDiffEnd : oldBuf + BitVec.ofNat 64 (16 * xs.length) - oldBuf = BitVec.ofNat 64 (16 * xs.length) := by
    rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _
  have hDiffCap : oldBuf + BitVec.ofNat 64 (16 * cap) - oldBuf = BitVec.ofNat 64 (16 * cap) := by
    rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _
  simp only [hDiffEnd, hSize1Shr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hNewCapShr : BitVec.ofNat 64 (vecSharedPtr16NewCap cap xs.length) >>> 60 = 0#64 := by
    rw [← hPick2Eq]; exact hPick2Shr
  simp only [hDiffCap, hPick2Eq, hNewCapShr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hNewShl : BitVec.ofNat 64 newCap <<< 4 = BitVec.ofNat 64 reqBytes := by rw [← hPick2Eq]; exact hPick2Shl
  let callF : SepProp :=
    sharedPtr16RawRep valPtr wVal ∗ (∀ₛ q : BitVec 64, sharedPtr16RawRep q wVal -∗ elemRep q newElem) ∗
    oldHdr ∗ CxxElemsAt 16 elemRep oldBuf xs ∗ oldUninitTail ∗ oldBlkOpt
  refine wpOps_call_arm64 (Or.inl ⟨rfl, rfl, rfl⟩) (F := callF) ?_ (fun rets => ?_)
  · refine Entails.trans (by dsimp only [callF, oldHdr, sharedPtr16RawRep]; sep_perm : _ ⊢ allocPre ∗ callF) ?_
    refine sepConj_mono_left _ ?_
    change allocPre ⊢ ⌜[BitVec.ofNat 64 newCap <<< 4] = [BitVec.ofNat 64 reqBytes]⌝ ∗ allocPre
    rw [hNewShl]; exact pure_sepConj_intro_left rfl Entails.rfl
  · change (matchGprList 1 rets (fun rs => match rs with
      | [ptr] => ⌜ptr ≠ 0#64 ∧ ptr.toNat + reqBytes < 2 ^ 63⌝ ∗
          ptsToUninit ptr reqBytes ∗ block ptr reqBytes ∗ allocMid
      | _ => ⌜False⌝) ∗ callF) ⊢ _
    refine matchGprList_1_elim fun newBuf hRetsVal => ?_
    subst hRetsVal; dsimp only [callF, sharedPtr16RawRep]
    refine Entails.trans (by unfold sharedPtr16RawRep; sep_perm :
      _ ⊢ ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + reqBytes < 2 ^ 63⌝ ∗
        (ptsToUninit newBuf reqBytes ∗ block newBuf reqBytes ∗ allocMid ∗
          ptsToU64 valPtr .full wVal.1 ∗ ptsToU64 (valPtr + 8#64) .full wVal.2 ∗
          (∀ₛ q : BitVec 64, sharedPtr16RawRep q wVal -∗ elemRep q newElem) ∗
          oldHdr ∗ CxxElemsAt 16 elemRep oldBuf xs ∗ oldUninitTail ∗ oldBlkOpt)) ?_
    refine pure_sepConj_elim_left fun ⟨hnbNe, hnb63⟩ => ?_
    have hNewCapGe : xs.length + 1 ≤ newCap := Nat.le_max_right (2 * cap) (xs.length + 1)
    have hAddr16 : newBuf + BitVec.ofNat 64 (16 * xs.length) + 16#64 =
        newBuf + BitVec.ofNat 64 (16 * (xs.length + 1)) := by
      rw [BitVec.add_assoc]; refine congrArg (newBuf + ·) ?_
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hSplitNewBuf :
        ptsToUninit newBuf reqBytes =
          (ptsToUninit newBuf (16 * xs.length) ∗
            ptsToUninit (newBuf + BitVec.ofNat 64 (16 * xs.length)) 8 ∗
            ptsToUninit (newBuf + BitVec.ofNat 64 (16 * xs.length) + 8#64) 8 ∗
            ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) (16 * (newCap - (xs.length + 1)))) := by
      have h1 : reqBytes = 16 * xs.length + (16 + 16 * (newCap - (xs.length + 1))) := by dsimp only [reqBytes]; omega
      rw [h1, ptsToUninit_split newBuf (16 * xs.length) (16 + 16 * (newCap - (xs.length + 1))) (by dsimp only [reqBytes] at h1; omega),
        ptsToUninit_split (newBuf + BitVec.ofNat 64 (16 * xs.length)) 16 (16 * (newCap - (xs.length + 1))) (by dsimp only [reqBytes] at h1; omega),
        ptsToUninit_split (newBuf + BitVec.ofNat 64 (16 * xs.length)) 8 8 (by omega), hAddr16, sepConj_assoc]
    rw [hSplitNewBuf]; dsimp only [oldHdr]
    prog_steps_block
    dsimp only [Val.encodeLE, Val.as64]
    have hNewPlusDiff : newBuf + BitVec.ofNat 64 (16 * xs.length) +
        (oldBuf - (oldBuf + BitVec.ofNat 64 (16 * xs.length))) = newBuf := by
      have hGen : ∀ (a b c : BitVec 64), a + b + (c - (c + b)) = a := fun a b c => by bv_omega
      exact hGen newBuf (BitVec.ofNat 64 (16 * xs.length)) oldBuf
    let newEnd := newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))
    let newTailU := ptsToUninit newEnd (16 * (newCap - (xs.length + 1)))
    have hFinish := vecSp16_block11_finish (onExit := onExit) (envCtx := envCtx) (ab := ab)
      (tailPost := fun rets => |==> (allocaRes vecSharedPtr16EmplaceBackSlow_l2.allocas ab ∗
        entryV4Spec.post [Val.int .w64 vecPtr, Val.int .w64 valPtr] rets))
      (elemRep := elemRep) (block := block) (allocMid := allocMid) (allocPost := allocPost)
      (vecPtr := vecPtr) (valPtr := valPtr) (oldBuf := oldBuf) (newBuf := newBuf)
      (cap := cap) (xs := xs) (newElem := newElem)
      hvecMeta hnbNe hnb63 hCap0 hCapPos (fun hCapNe => Or.inr ⟨hCapNe, rfl, rfl, rfl⟩)
    let newElemSrc : SepProp :=
      (∀ₛ q : BitVec 64, sharedPtr16RawRep q wVal -∗ elemRep q newElem) ∗
      ptsTo (newBuf + BitVec.ofNat 64 (16 * xs.length)) .full (AsmCore.leBytes64 wVal.1) ∗
      ptsTo (newBuf + BitVec.ofNat 64 (16 * xs.length) + 8#64) .full (AsmCore.leBytes64 wVal.2)
    have hNewElemDone : newElemSrc ⊢ elemRep (newBuf + BitVec.ofNat 64 (16 * xs.length)) newElem :=
      raw16_to_elemRep
    by_cases hXs : xs = []
    · have hLen0 : xs.length = 0 := by rw [hXs]; rfl
      have hEqOld : (oldBuf == oldBuf + BitVec.ofNat 64 (16 * xs.length)) = true := by rw [hLen0]; simp
      simp only [hEqOld, ↓reduceIte, hAddr16, show BitVec.ofNat 64 (vecSharedPtr16NewCap cap xs.length) <<< 4 =
        BitVec.ofNat 64 (16 * vecSharedPtr16NewCap cap xs.length) from hNewShl, hNewPlusDiff]
      refine Entails.trans ?_ hFinish
      rw [ptsTo_leBytes128_zero]
      have hXsNil : CxxElemsAt 16 elemRep oldBuf xs = emp := by rw [hXs]; rfl
      have hNewElems : CxxElemsAt 16 elemRep newBuf (xs ++ [newElem]) =
          (elemRep (newBuf + BitVec.ofNat 64 (16 * xs.length)) newElem ∗ emp) := by rw [hXs]; simp [CxxElemsAt]
      have hUninitZero : ptsToUninit newBuf (16 * xs.length) = emp := by rw [hLen0]; simp [ptsToUninit_zero]
      have hOldUninit : oldUninitTail = ptsToUninit oldBuf (16 * cap) := by dsimp only [oldUninitTail]; rw [hLen0]; simp
      rw [hXsNil, hNewElems, hUninitZero, hOldUninit]
      have hOldOpt : (ptsToUninit oldBuf (16 * cap) ∗ oldBlkOpt) ⊢
          (if cap = 0 then emp else ptsToUninit oldBuf (16 * cap) ∗ block oldBuf (16 * cap)) := by
        dsimp only [oldBlkOpt]; by_cases hCap : cap = 0
        · simp only [hCap, ↓reduceIte, Nat.mul_zero, ptsToUninit_zero, sepConj_emp]; exact Entails.rfl
        · simp only [hCap, ↓reduceIte]; exact Entails.rfl
      refine Entails.trans (by dsimp only [oldHdr, newElemSrc, newTailU, newEnd]; sep_perm :
        _ ⊢ oldHdr ∗ (newElemSrc ∗ emp) ∗ newTailU ∗ block newBuf (16 * newCap) ∗
          sharedPtr16RawRep valPtr (0#64, 0#64) ∗ (ptsToUninit oldBuf (16 * cap) ∗ oldBlkOpt) ∗ allocMid) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono (sepConj_mono_left _ hNewElemDone)
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hOldOpt)))))) ?_
      dsimp only [oldHdr, newTailU, newEnd]; sep_perm
    · have hCapNe : cap ≠ 0 := fun h0 => hXs (hCap0 h0).1
      have hLenPos : 0 < xs.length := by cases xs with | nil => exact (hXs rfl).elim | cons _ _ => simp
      have hTot63 : 16 * xs.length < 2 ^ 63 := by have := (hCapPos hCapNe).2.2; omega
      have hNeOld : (oldBuf == oldBuf + BitVec.ofNat 64 (16 * xs.length)) = false := by
        rw [beq_eq_false_iff_ne]; intro hEq
        have hNe := bv64_add_ofNat_ne oldBuf (a := 0) (b := 16 * xs.length) (by omega) (by omega) (by omega)
        simp only [BitVec.add_zero] at hNe; exact hNe hEq
      simp only [hNeOld, Bool.false_eq_true, ↓reduceIte, hAddr16,
        show BitVec.ofNat 64 (vecSharedPtr16NewCap cap xs.length) <<< 4 =
          BitVec.ofNat 64 (16 * vecSharedPtr16NewCap cap xs.length) from hNewShl, hNewPlusDiff]
      prog_steps_block
      let loopQ : SepProp := oldHdr ∗ newTailU ∗ block newBuf (16 * newCap) ∗
        sharedPtr16RawRep valPtr (0#64, 0#64) ∗ oldUninitTail ∗ block oldBuf (16 * cap) ∗ allocMid
      let retP : List Val → SepProp := fun rets => |==> (allocaRes vecSharedPtr16EmplaceBackSlow_l2.allocas ab ∗
        entryV4Spec.post [Val.int .w64 vecPtr, Val.int .w64 valPtr] rets)
      have hZeroWalk := vecSp16_block7_zero_walk (onExit := onExit) (envCtx := envCtx) (ab := ab)
        (retPost := retP) (tailPost := retP) (vecPtr := vecPtr) (oldBuf := oldBuf) (newBuf := newBuf)
        (newEnd := newEnd) (newCapEnd := newBuf + BitVec.ofNat 64 (16 * newCap))
        (totalLen := xs.length) hTot63 xs.length 0
        (CxxElemsAt 16 elemRep newBuf (xs ++ [newElem]) ∗ loopQ) (by omega) hLenPos ?_
      have hCopyLoop := vecSp16_block4_copy_loop (onExit := onExit) (envCtx := envCtx) (ab := ab)
        (retPost := retP) (tailPost := retP) hMove (vecPtr := vecPtr) (oldBuf := oldBuf) (newBuf := newBuf)
        (newEnd := newEnd) (newCapEnd := newBuf + BitVec.ofNat 64 (16 * newCap))
        (totalLen := xs.length) hTot63 xs []
        (elemRep (newBuf + BitVec.ofNat 64 (16 * xs.length)) newElem ∗ loopQ) (by simp) hXs ?_
      · simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, List.replicate_zero, CxxElemsAt] at hCopyLoop
        refine Entails.trans ?_ hCopyLoop
        rw [ptsTo_leBytes128_zero]; dsimp only [oldBlkOpt]; simp only [hCapNe, ↓reduceIte]
        refine Entails.trans (by dsimp only [loopQ, oldHdr, newElemSrc, newTailU, newEnd]; sep_perm :
          _ ⊢ (newElemSrc ∗ loopQ) ∗ emp ∗ CxxElemsAt 16 elemRep oldBuf xs ∗ emp ∗
            ptsToUninit newBuf (16 * xs.length)) ?_
        exact sepConj_mono_left _ (sepConj_mono_left _ hNewElemDone)
      · prog_steps_block
        simp only [Nat.mul_zero, BitVec.add_zero, List.replicate_zero, CxxElemsAt] at hZeroWalk
        refine Entails.trans ?_ hZeroWalk
        rw [List.nil_append, cxxElemsAt_append]; simp only [CxxElemsAt, sepConj_emp]; sep_perm
      · prog_enter
        have hUninitOld :
            (CxxElemsAt 16 sharedPtr16RawRep oldBuf (List.replicate xs.length (0#64, 0#64)) ∗ oldUninitTail) ⊢
            |==> ptsToUninit oldBuf (16 * cap) := by
          have h1 := cxxElemsAt_raw16_to_uninit oldBuf (List.replicate xs.length (0#64, 0#64)) (by simp; omega)
          simp only [List.length_replicate] at h1
          refine Entails.trans (sepConj_mono_left _ h1) (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
          have hJoin := (ptsToUninit_split oldBuf (16 * xs.length) (16 * (cap - xs.length)) (by omega)).symm
          rw [show 16 * xs.length + 16 * (cap - xs.length) = 16 * cap by omega] at hJoin
          exact Entails.of_eq hJoin
        let restQ : SepProp := oldHdr ∗ CxxElemsAt 16 elemRep newBuf (xs ++ [newElem]) ∗ newTailU ∗
          block newBuf (16 * newCap) ∗ sharedPtr16RawRep valPtr (0#64, 0#64) ∗ block oldBuf (16 * cap) ∗ allocMid
        refine Entails.trans (by dsimp only [loopQ, restQ]; sep_perm :
          _ ⊢ (CxxElemsAt 16 sharedPtr16RawRep oldBuf (List.replicate xs.length (0#64, 0#64)) ∗ oldUninitTail) ∗ restQ) ?_
        refine Entails.trans (sepConj_mono_left _ hUninitOld) (Entails.trans (AtomSep.bupd_frame_r _ _) ?_)
        refine Entails.trans (bupd_mono ?_)
          (ProofLib.Core.V5.instElimBupdWpOpsLoad arm64V4Arch envCtx cfg0 ab
            (fun out _ => onExit out) .w64 3 [] _ _).elim_bupd
        dsimp only [restQ, oldHdr]; prog_steps_block
        refine Entails.trans ?_ hFinish
        have hIteR : (if cap = 0 then emp else ptsToUninit oldBuf (16 * cap) ∗ block oldBuf (16 * cap)) =
            (ptsToUninit oldBuf (16 * cap) ∗ block oldBuf (16 * cap)) := by simp only [hCapNe, ↓reduceIte]
        rw [hIteR]; dsimp only [newTailU, newEnd]; sep_perm

/-- Placement-generic V2 `FnSpecAt` proof for `__emplace_back_slow_path(T&&)` with live-only veneers. -/
theorem libcxx_vecSharedPtr16_emplace_back_slow_liveVeneers_fnSpecAt
    (hMatch : isVecSharedPtr16EmplaceBackSlowAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded real pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecSharedPtr16NewSpec allocPre allocMid block (16 * vecSharedPtr16NewCap cap xs.length) newStack))
    (hDelete : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecSharedPtr16DeleteSpec allocMid allocPost block oldBuf (16 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecSharedPtr16EmplaceBackSlowCallSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr cap oldBuf xs newElem newStack deleteStack) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (libcxx_vecSharedPtr16_emplace_back_slow_liveVeneers_abi_ok elemRep hMove block allocPre allocMid
      allocPost vecPtr valPtr cap oldBuf xs newElem newStack deleteStack hMatch hCode hVen hNew hDelete)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Placement-generic AAPCS64 `AbiCallOk` proof for `__emplace_back_slow_path(T&&)` under full
    `AtomVeneersLoaded`. -/
theorem libcxx_vecSharedPtr16_emplace_back_slow_abi_ok
    (hMatch : isVecSharedPtr16EmplaceBackSlowAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecSharedPtr16NewSpec allocPre allocMid block (16 * vecSharedPtr16NewCap cap xs.length) newStack))
    (hDelete : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecSharedPtr16DeleteSpec allocMid allocPost block oldBuf (16 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecSharedPtr16EmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr cap oldBuf xs newElem newStack deleteStack) :=
  libcxx_vecSharedPtr16_emplace_back_slow_liveVeneers_abi_ok elemRep hMove block allocPre allocMid
    allocPost vecPtr valPtr cap oldBuf xs newElem newStack deleteStack hMatch hCode
    (Entails.trans hVen vecSharedPtr16EmplaceBackSlowLiveVeneersLoaded_of_atomVeneersLoaded)
    hNew hDelete

/-- Placement-generic V2 `FnSpecAt` proof for `__emplace_back_slow_path(T&&)` under full
    `AtomVeneersLoaded`. -/
theorem libcxx_vecSharedPtr16_emplace_back_slow_fnSpecAt
    (hMatch : isVecSharedPtr16EmplaceBackSlowAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecSharedPtr16NewSpec allocPre allocMid block (16 * vecSharedPtr16NewCap cap xs.length) newStack))
    (hDelete : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecSharedPtr16DeleteSpec allocMid allocPost block oldBuf (16 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecSharedPtr16EmplaceBackSlowCallSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr cap oldBuf xs newElem newStack deleteStack) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (libcxx_vecSharedPtr16_emplace_back_slow_abi_ok elemRep hMove block allocPre allocMid allocPost
      vecPtr valPtr cap oldBuf xs newElem newStack deleteStack hMatch hCode hVen hNew hDelete)
    (fun _ => rfl) (fun _ _ => rfl)

end SlowParam

section SlowCxx
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {real : CodeAtom} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
  {α : Type} (elemRep : BitVec 64 → α → SepProp) (hMove : SharedPtr16Movable elemRep)
  (vecPtr valPtr : BitVec 64) (cap : Nat) (oldBuf : BitVec 64)
  (xs : List α) (newElem : α) (physAvail slotsAvail : Nat)
  (hMax : 16 * vecSharedPtr16NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
  (hPhys : Mallocng.Pure.mallocPhysCost (16 * vecSharedPtr16NewCap cap xs.length) ≤ physAvail)
  (hSlots : Mallocng.Pure.mallocSlotsCost (16 * vecSharedPtr16NewCap cap xs.length) ≤ slotsAvail)
  (hMatch : isVecSharedPtr16EmplaceBackSlowAtom real = true)
  (hCode : ctx ⊢ CodeAtomLoaded real pl)
include hCxx hMove hMax hPhys hSlots hMatch hCode

/-- Budgeted `CxxAbiIface` `AbiCallOk` proof for `__emplace_back_slow_path(T&&)` with live-only veneers. -/
theorem libcxx_vecSharedPtr16_emplace_back_slow_cxxAbi_liveVeneers_abi_ok
    (hVen : ctx ⊢ VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecSharedPtr16EmplaceBackSlowCxxAbiSpec cxx elemRep vecPtr valPtr cap oldBuf xs newElem
        physAvail slotsAvail) :=
  libcxx_vecSharedPtr16_emplace_back_slow_liveVeneers_abi_ok elemRep hMove cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost (16 * vecSharedPtr16NewCap cap xs.length))
      (slotsAvail - Mallocng.Pure.mallocSlotsCost (16 * vecSharedPtr16NewCap cap xs.length)))
    (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost (16 * vecSharedPtr16NewCap cap xs.length) +
        Mallocng.Pure.freePhysRefund (16 * cap))
      (slotsAvail - Mallocng.Pure.mallocSlotsCost (16 * vecSharedPtr16NewCap cap xs.length)))
    vecPtr valPtr cap oldBuf xs newElem cxx.newStackNeed cxx.deleteStackNeed
    hMatch hCode hVen
    (cxxAbi_vecSp16New_ok cxx hCxx
      (by have : 1 ≤ vecSharedPtr16NewCap cap xs.length :=
            Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_max_right _ _)
          omega) hMax hPhys hSlots)
    (fun _ => cxxAbi_vecSp16Delete_ok cxx hCxx oldBuf (16 * cap) _ _)

/-- Budgeted `CxxAbiIface` `FnSpecAt` proof for `__emplace_back_slow_path(T&&)` with live-only veneers. -/
theorem libcxx_vecSharedPtr16_emplace_back_slow_cxxAbi_liveVeneers_fnSpecAt
    (hVen : ctx ⊢ VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecSharedPtr16EmplaceBackSlowCxxAbiCallSpec cxx elemRep vecPtr valPtr cap oldBuf xs newElem
        physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (libcxx_vecSharedPtr16_emplace_back_slow_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep hMove
      vecPtr valPtr cap oldBuf xs newElem physAvail slotsAvail hMax hPhys hSlots hMatch hCode hVen)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Budgeted `CxxAbiIface` `AbiCallOk` proof for `__emplace_back_slow_path(T&&)` under full
    `AtomVeneersLoaded`. -/
theorem libcxx_vecSharedPtr16_emplace_back_slow_cxxAbi_abi_ok
    (hVen : ctx ⊢ AtomVeneersLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecSharedPtr16EmplaceBackSlowCxxAbiSpec cxx elemRep vecPtr valPtr cap oldBuf xs newElem
        physAvail slotsAvail) :=
  libcxx_vecSharedPtr16_emplace_back_slow_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep hMove
    vecPtr valPtr cap oldBuf xs newElem physAvail slotsAvail hMax hPhys hSlots hMatch hCode
    (Entails.trans hVen vecSharedPtr16EmplaceBackSlowLiveVeneersLoaded_of_atomVeneersLoaded)

/-- Budgeted `CxxAbiIface` `FnSpecAt` proof for `__emplace_back_slow_path(T&&)` under full
    `AtomVeneersLoaded`. -/
theorem libcxx_vecSharedPtr16_emplace_back_slow_cxxAbi_fnSpecAt
    (hVen : ctx ⊢ AtomVeneersLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecSharedPtr16EmplaceBackSlowCxxAbiCallSpec cxx elemRep vecPtr valPtr cap oldBuf xs newElem
        physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (libcxx_vecSharedPtr16_emplace_back_slow_cxxAbi_abi_ok cxx hCxx elemRep hMove
      vecPtr valPtr cap oldBuf xs newElem physAvail slotsAvail hMax hPhys hSlots hMatch hCode hVen)
    (fun _ => rfl) (fun _ _ => rfl)

end SlowCxx

/-! ## 6. Exported `push_back(T&&)` Theorems (Standalone, Bundled, & `CxxAbiIface`) -/

/-- Placement-generic AAPCS64 `AbiCallOk` proof for LLVM 22 16-byte `shared_ptr`
    `std::__1::vector<T>::push_back(T&&)` over exposed `CxxVecAtPtr`. -/
theorem libcxx_vecSharedPtr16_push_back_rval_ptr_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {real : CodeAtom} {slowTgt : TargetRef}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (hMove : SharedPtr16Movable elemRep)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr valPtr : BitVec 64) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (newStack deleteStack : Nat)
    (hMatch : isVecSharedPtr16PushBackRvalAtom slowTgt real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hUndefSlow : pl.isUndefWeakTarget slowTgt = false)
    (hSlow : xs.length = cap →
      AbiCallOk onExit (pl.resolveTarget slowTgt 0) ctx
        (vecSharedPtr16EmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          vecPtr valPtr cap oldBuf xs newElem newStack deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecSharedPtr16PushBackRvalPtrSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr cap oldBuf xs newElem (80 + Nat.max newStack deleteStack)) := by
  let slowStack := 80 + Nat.max newStack deleteStack
  let pl' := vecSp16PushBackPlacement pl real.id slowTgt
  have hAddr' : pl'.atomAddr vecSharedPtr16PushBackRvalCanonAtom.id = pl.atomAddr real.id := by
    change pl'.atomAddr canonVecSharedPtr16PushBackRvalId = pl.atomAddr real.id
    exact vecSp16PushBackPlacement_atomAddr pl real.id slowTgt
  have hCode' : ctx ⊢ CodeAtomLoaded vecSharedPtr16PushBackRvalCanonAtom pl' :=
    Entails.trans hCode (vecSharedPtr16PushBackRval_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded vecSharedPtr16PushBackRvalCanonAtom pl' :=
    Entails.trans hVen (pushPl_atomVeneersLoaded hMatch)
  let newCap := vecSharedPtr16NewCap cap xs.length
  let slowV4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 1 2 1
      (fun args => ⌜args = [vecPtr, valPtr] ∧ newCap < 2 ^ 59⌝ ∗
        CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗ elemRep valPtr newElem ∗ allocPre)
      (fun _ rets => match rets with
        | [ret] =>
            (∃ₛ newBuf : BitVec 64, ⌜ret = newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))⌝ ∗
              CxxVecAtPtr block 16 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
            sharedPtr16RawRep valPtr (0#64, 0#64) ∗ (if cap = 0 then allocMid else allocPost)
        | _ => ⌜False⌝)
  let envCtx : arm64V4Arch.EnvCtx := {
    symAddr := fun s => if s == 0 then pl.resolveTarget slowTgt 0 else 0#64
    calls := fun s ccId sp => xs.length = cap ∧ s = 0 ∧ ccId = 1 ∧ sp = slowV4Spec
    callsInd := fun _ _ _ => False
    callConvs := vecSharedPtr16PushBackRval_ccTable
  }
  have hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr real.id) ctx envCtx
      vecSharedPtr16PushBackRval_cc (32 + slowStack) .sysv
      (FrameChunksAbLayout vecSharedPtr16PushBackRval_hints.frameSize
        vecSharedPtr16PushBackRval_hints.chunks) vecSharedPtr16PushBackRval_l2 := by
    have hL := vecSharedPtr16PushBackRval_lowerSoundWith onExit pl' ctx envCtx slowStack
      (fun _ => slowStack) hCode' hVen' (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [vecSharedPtr16PushBackRval_hints, List.mem_singleton] at hMem; subst hMem
        rcases hCall with ⟨hEqCap, _, _, rfl⟩
        have hLk' : vecSharedPtr16PushBackRval_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide
        rw [hLk'] at hLk; obtain rfl := Option.some.inj hLk
        have hS := callConvToCallSig?_aapcs64C 2 1 slowStack .sysv (by omega) (by omega)
        rw [hS] at hSig; obtain rfl := Option.some.inj hSig
        dsimp only
        have hUndef' : pl'.isUndefWeakTarget (.sym "__libcxx_vec_sp16_emplace_back_slow_path" true) = false := by
          change pl'.undefWeak vecSharedPtr16SlowSym = false
          simpa [pl', vecSp16PushBackPlacement] using hUndefSlow
        have hRes' : pl'.resolveTarget (.sym "__libcxx_vec_sp16_emplace_back_slow_path" true) 0 =
            pl.resolveTarget slowTgt 0 := by
          change pl'.symAddr vecSharedPtr16SlowSym + BitVec.ofInt 64 0 = pl.resolveTarget slowTgt 0
          simp [pl', vecSp16PushBackPlacement]
        refine ⟨hUndef', ?_⟩; rw [hRes']
        exact FnSpecAt.ofAbiCallOk (Nat.le_refl _)
          (fun _ => by simp only [aapcs64GprVals, vecSharedPtr16EmplaceBackSlowSpec, newCap, List.cons.injEq, and_true, and_assoc]; exact Entails.rfl)
          (fun _ _ => by simp only [aapcs64GprVals, vecSharedPtr16EmplaceBackSlowSpec, newCap]; exact Entails.rfl)
          (hSlow hEqCap) (by omega) (by omega))
    rw [hAddr'] at hL; exact hL
  let entryV4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 0
      (fun args => ⌜args = [vecPtr, valPtr] ∧ (xs.length = cap → newCap < 2 ^ 59)⌝ ∗
        CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗ elemRep valPtr newElem ∗ allocPre)
      (fun _ _ =>
        let finCap := if xs.length < cap then cap else newCap
        (∃ₛ newBuf : BitVec 64, CxxVecAtPtr block 16 elemRep vecPtr finCap newBuf (xs ++ [newElem])) ∗
        sharedPtr16RawRep valPtr (0#64, 0#64) ∗
        (if xs.length < cap then allocPre else if cap = 0 then allocMid else allocPost))
  refine AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec vecSharedPtr16PushBackRval_cc (32 + slowStack) entryV4Spec)
    (Nat.le_refl _)
    (fun rb => by
      have hArgs : readCallConvArgs vecSharedPtr16PushBackRval_cc rb = [Val.int .w64 rb.x0, Val.int .w64 rb.x1] := rfl
      simp only [V4CallSpec.toAbiSpec, hArgs, entryV4Spec, mkV4GprSpec, matchGprList,
        vecSharedPtr16PushBackRvalPtrSpec, newCap, List.cons.injEq, and_true, and_assoc]
      exact Entails.rfl)
    (fun rb rb' => by
      have hArgs : readCallConvArgs vecSharedPtr16PushBackRval_cc rb = [Val.int .w64 rb.x0, Val.int .w64 rb.x1] := rfl
      have hRets : readCallConvRets vecSharedPtr16PushBackRval_cc rb' = [] := rfl
      simp only [V4CallSpec.toAbiSpec, hArgs, hRets, entryV4Spec, mkV4GprSpec, matchGprList,
        vecSharedPtr16PushBackRvalPtrSpec, newCap]
      exact Entails.rfl)
    (abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab _ => ?_)
  change (matchGprList 2 args (fun xs' =>
      ⌜xs' = [vecPtr, valPtr] ∧ (xs.length = cap → newCap < 2 ^ 59)⌝ ∗
      CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗ elemRep valPtr newElem ∗ allocPre) ∗ emp) ⊢ _
  refine matchGprList_2_elim fun a0 a1 hArgsVal => ?_
  subst hArgsVal
  refine pure_sepConj_elim_left fun ⟨hArgs, hCapBnd⟩ => ?_
  simp only [List.cons.injEq, and_true] at hArgs; obtain ⟨hA0, hA1⟩ := hArgs; subst a0 a1
  unfold CxxVecAtPtr
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 vecPtr .full oldBuf ∗
        ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (16 * xs.length)) ∗
        ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (16 * cap)) ∗
        CxxVecBufOwn block 16 elemRep cap oldBuf xs ∗ elemRep valPtr newElem ∗ allocPre)) ?_
  refine pure_sepConj_elim_left fun hvecMeta => ?_
  let cfg0 : arm64V4Arch.CallCfg := { tlsBase := 0#64 }
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg0
      vecSharedPtr16PushBackRval_l2 ab _ _ _ 0 [Val.int .w64 vecPtr, Val.int .w64 valPtr]
  prog_steps_block
  by_cases hLt : xs.length < cap
  · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (cxxVecBufOwn_extract block elemRep cap oldBuf xs))))) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜xs.length ≤ cap ∧ (cap = 0 → xs = [] ∧ oldBuf = 0#64) ∧
            (cap ≠ 0 → xs.length ≤ cap ∧ oldBuf ≠ 0#64 ∧ oldBuf.toNat + 16 * cap < 2 ^ 63)⌝ ∗
        (elemRep valPtr newElem ∗ ptsToU64 vecPtr .full oldBuf ∗
          ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (16 * xs.length)) ∗
          ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (16 * cap)) ∗
          CxxElemsAt 16 elemRep oldBuf xs ∗
          ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ∗
          (if cap = 0 then emp else block oldBuf (16 * cap)) ∗ allocPre)) ?_
    refine pure_sepConj_elim_left fun ⟨_, _, hCapPos⟩ => ?_
    have hCapNe : cap ≠ 0 := by omega
    obtain ⟨_, hBufNe, hBuf63⟩ := hCapPos hCapNe
    have hUleF : (oldBuf + BitVec.ofNat 64 (16 * cap)).ule
        (oldBuf + BitVec.ofNat 64 (16 * xs.length)) = false := by
      simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : (oldBuf.toNat + 16 * xs.length % 2 ^ 64) % 2 ^ 64 = oldBuf.toNat + 16 * xs.length := by omega
      have h2 : (oldBuf.toNat + 16 * cap % 2 ^ 64) % 2 ^ 64 = oldBuf.toNat + 16 * cap := by omega
      rw [h1, h2]; exact decide_eq_false (by omega)
    simp only [hUleF, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (sepConj_mono_left _ (hMove valPtr newElem)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun wVal => ?_
    let endPtr := oldBuf + BitVec.ofNat 64 (16 * xs.length)
    have hAddr16 : endPtr + 16#64 = oldBuf + BitVec.ofNat 64 (16 * (xs.length + 1)) := by
      dsimp only [endPtr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have hSplitTail : ptsToUninit endPtr (16 * (cap - xs.length)) =
        (ptsToUninit endPtr 8 ∗ ptsToUninit (endPtr + 8#64) 8 ∗
          ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) (16 * (cap - (xs.length + 1)))) := by
      have h1 : 16 * (cap - xs.length) = 16 + 16 * (cap - (xs.length + 1)) := by omega
      rw [h1, ptsToUninit_split endPtr 16 (16 * (cap - (xs.length + 1))) (by omega),
        ptsToUninit_split endPtr 8 8 (by omega), hAddr16, sepConj_assoc]
    rw [show ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) = _ from hSplitTail]
    unfold sharedPtr16RawRep
    prog_steps_block
    dsimp only [entryV4Spec, mkV4GprSpec, matchGprList, allocaRes, Val.encodeLE, Val.as64]
    simp only [hLt, hCapNe, ↓reduceIte]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_right _ ?_)
    have hElems : (CxxElemsAt 16 elemRep oldBuf xs ∗
        (∀ₛ q : BitVec 64, sharedPtr16RawRep q wVal -∗ elemRep q newElem) ∗
        ptsTo endPtr .full (AsmCore.leBytes64 wVal.1) ∗
        ptsTo (endPtr + 8#64) .full (AsmCore.leBytes64 wVal.2)) ⊢
        CxxElemsAt 16 elemRep oldBuf (xs ++ [newElem]) := by
      rw [cxxElemsAt_append]; refine sepConj_mono_right _ ?_
      simp only [CxxElemsAt, sepConj_emp]; exact raw16_to_elemRep
    have hPack := vecHdr3_pack block elemRep (vecPtr := vecPtr) (buf := oldBuf) (cap := cap)
      (xs := xs ++ [newElem]) hvecMeta hCapNe (by simp; omega) hBufNe hBuf63
    simp only [List.length_append, List.length_cons, List.length_nil] at hPack
    rw [ptsTo_leBytes128_zero, show oldBuf + BitVec.ofNat 64 (16 * xs.length) + 16#64 =
        oldBuf + BitVec.ofNat 64 (16 * (xs.length + 1)) from hAddr16]
    refine Entails.trans (by unfold sharedPtr16RawRep ptsToU64; sep_perm :
      _ ⊢ (ptsToU64 vecPtr .full oldBuf ∗
          ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) ∗
          ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (16 * cap)) ∗
          (CxxElemsAt 16 elemRep oldBuf xs ∗
            (∀ₛ q : BitVec 64, sharedPtr16RawRep q wVal -∗ elemRep q newElem) ∗
            ptsTo endPtr .full (AsmCore.leBytes64 wVal.1) ∗
            ptsTo (endPtr + 8#64) .full (AsmCore.leBytes64 wVal.2)) ∗
          ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) (16 * (cap - (xs.length + 1))) ∗
          block oldBuf (16 * cap)) ∗
        sharedPtr16RawRep valPtr (0#64, 0#64) ∗ allocPre) ?_
    refine sepConj_mono_left _ (Entails.trans ?_ (Entails.trans hPack
      (sepExists_intro (fun nb => CxxVecAtPtr block 16 elemRep vecPtr cap nb (xs ++ [newElem])) oldBuf)))
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hElems)))
  · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (cxxVecBufOwn_len_le block elemRep cap oldBuf xs))))) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜xs.length ≤ cap⌝ ∗ (ptsToU64 vecPtr .full oldBuf ∗
        ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (16 * xs.length)) ∗
        ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (16 * cap)) ∗
        CxxVecBufOwn block 16 elemRep cap oldBuf xs ∗ elemRep valPtr newElem ∗ allocPre)) ?_
    refine pure_sepConj_elim_left fun hLeCap => ?_
    have hEqCap : xs.length = cap := by omega
    have hUleT : (oldBuf + BitVec.ofNat 64 (16 * cap)).ule
        (oldBuf + BitVec.ofNat 64 (16 * xs.length)) = true := by
      rw [hEqCap]; simp [BitVec.ule]
    simp only [hUleT, ↓reduceIte]
    prog_steps_block
    refine wpOps_call_arm64 (⟨hEqCap, rfl, rfl, rfl⟩) (F := emp) ?_ (fun rets => ?_)
    · rw [sepConj_emp]
      dsimp only [slowV4Spec, mkV4GprSpec, envGetList, envGet, List.map, List.getD, matchGprList]
      refine pure_sepConj_intro_left ⟨rfl, hCapBnd hEqCap⟩ ?_
      unfold CxxVecAtPtr
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 vecPtr .full oldBuf ∗
          ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (16 * xs.length)) ∗
          ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (16 * cap)) ∗
          CxxVecBufOwn block 16 elemRep cap oldBuf xs) ∗ elemRep valPtr newElem ∗ allocPre) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left hvecMeta Entails.rfl)
    · change (matchGprList 1 rets (fun rs => match rs with
        | [ret] => (∃ₛ newBuf : BitVec 64,
            ⌜ret = newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))⌝ ∗
            CxxVecAtPtr block 16 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
          sharedPtr16RawRep valPtr (0#64, 0#64) ∗ (if cap = 0 then allocMid else allocPost)
        | _ => ⌜False⌝) ∗ emp) ⊢ _
      refine matchGprList_1_elim fun newEnd hRetsVal => ?_
      subst hRetsVal; rw [sepConj_emp]
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun newBuf => ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜newEnd = newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))⌝ ∗
          (CxxVecAtPtr block 16 elemRep vecPtr newCap newBuf (xs ++ [newElem]) ∗
            sharedPtr16RawRep valPtr (0#64, 0#64) ∗ (if cap = 0 then allocMid else allocPost))) ?_
      refine pure_sepConj_elim_left fun hEndEq => ?_
      unfold CxxVecAtPtr
      simp only [List.length_append, List.length_cons, List.length_nil]
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
          (ptsToU64 vecPtr .full newBuf ∗
            ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) ∗
            ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (16 * newCap)) ∗
            CxxVecBufOwn block 16 elemRep newCap newBuf (xs ++ [newElem]) ∗
            sharedPtr16RawRep valPtr (0#64, 0#64) ∗ (if cap = 0 then allocMid else allocPost))) ?_
      refine pure_sepConj_elim_left fun hvecMeta' => ?_
      prog_steps_block
      dsimp only [entryV4Spec, mkV4GprSpec, matchGprList, allocaRes, Val.encodeLE, Val.as64]
      simp only [hLt, ↓reduceIte, hEndEq]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_right _ ?_)
      refine Entails.trans (by unfold ptsToU64; sep_perm :
        _ ⊢ (ptsToU64 vecPtr .full newBuf ∗
            ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) ∗
            ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (16 * newCap)) ∗
            CxxVecBufOwn block 16 elemRep newCap newBuf (xs ++ [newElem])) ∗
          sharedPtr16RawRep valPtr (0#64, 0#64) ∗ (if cap = 0 then allocMid else allocPost)) ?_
      refine sepConj_mono_left _ (Entails.trans ?_
        (sepExists_intro (fun nb => CxxVecAtPtr block 16 elemRep vecPtr newCap nb (xs ++ [newElem])) newBuf))
      unfold CxxVecAtPtr
      simp only [List.length_append, List.length_cons, List.length_nil]
      exact pure_sepConj_intro_left hvecMeta' Entails.rfl

/-- Placement-generic V2 `FnSpecAt` proof for `push_back(T&&)` over exposed `CxxVecAtPtr`. -/
theorem libcxx_vecSharedPtr16_push_back_rval_ptr_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {real : CodeAtom} {slowTgt : TargetRef}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (hMove : SharedPtr16Movable elemRep)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr valPtr : BitVec 64) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (newStack deleteStack : Nat)
    (hMatch : isVecSharedPtr16PushBackRvalAtom slowTgt real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hUndefSlow : pl.isUndefWeakTarget slowTgt = false)
    (hSlow : xs.length = cap →
      AbiCallOk onExit (pl.resolveTarget slowTgt 0) ctx
        (vecSharedPtr16EmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          vecPtr valPtr cap oldBuf xs newElem newStack deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecSharedPtr16PushBackRvalPtrCallSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr cap oldBuf xs newElem (80 + Nat.max newStack deleteStack)) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (libcxx_vecSharedPtr16_push_back_rval_ptr_abi_ok elemRep hMove block allocPre allocMid allocPost
      vecPtr valPtr cap oldBuf xs newElem newStack deleteStack hMatch hCode hVen hUndefSlow hSlow)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Placement-generic AAPCS64 `AbiCallOk` proof for `push_back(T&&)` over existential `CxxVecAt`. -/
theorem libcxx_vecSharedPtr16_push_back_rval_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {real : CodeAtom} {slowTgt : TargetRef}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (hMove : SharedPtr16Movable elemRep)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr valPtr : BitVec 64) (xs : List α) (newElem : α) (newStack deleteStack : Nat)
    (hMatch : isVecSharedPtr16PushBackRvalAtom slowTgt real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hUndefSlow : pl.isUndefWeakTarget slowTgt = false)
    (hSlow : ∀ oldBuf : BitVec 64,
      AbiCallOk onExit (pl.resolveTarget slowTgt 0) ctx
        (vecSharedPtr16EmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          vecPtr valPtr xs.length oldBuf xs newElem newStack deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecSharedPtr16PushBackRvalSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr xs newElem (80 + Nat.max newStack deleteStack)) := by
  let slowStack := 80 + Nat.max newStack deleteStack
  refine abiCallOk_lift_exists
    (fun p : Nat × BitVec 64 =>
      vecSharedPtr16PushBackRvalPtrSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr p.1 p.2 xs newElem slowStack)
    (fun p => ⌜xs.length ≤ p.1⌝) (fun _ => Nat.le_refl _) (fun rb => ?_) (fun p _ _ => ?_) (fun p => ?_)
  · simp only [vecSharedPtr16PushBackRvalSpec, vecSharedPtr16PushBackRvalPtrSpec, CxxVecAt]
    refine pure_sepConj_elim_left fun ⟨h0, h1, hBnd⟩ => ?_
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun cap => sepExists_elim fun oldBuf => ?_
    refine Entails.trans ?_ (sepExists_intro _ (cap, oldBuf))
    have hLenLe : CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ⊢
        ⌜xs.length ≤ cap⌝ ∗ CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs := by
      unfold CxxVecAtPtr
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (cxxVecBufOwn_len_le block elemRep cap oldBuf xs))))) ?_
      sep_perm
    refine Entails.trans (sepConj_mono_left _ hLenLe) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗ elemRep valPtr newElem ∗ allocPre) ∗
        ⌜xs.length ≤ cap⌝) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨h0, h1, fun hEq => by rw [← hEq]; exact hBnd⟩ Entails.rfl)
  · simp only [vecSharedPtr16PushBackRvalPtrSpec, vecSharedPtr16PushBackRvalSpec, CxxVecAt]
    refine pure_sepConj_elim_right fun hLe => ?_
    refine sepConj_mono ?_ (sepConj_mono_right _ ?_)
    · refine sepExists_elim fun newBuf => ?_
      let c := if xs.length < p.1 then p.1 else vecSharedPtr16NewCap p.1 xs.length
      refine Entails.trans (sepExists_intro (fun nb => CxxVecAtPtr block 16 elemRep vecPtr c nb (xs ++ [newElem])) newBuf)
        (sepExists_intro (fun k => ∃ₛ nb, CxxVecAtPtr block 16 elemRep vecPtr k nb (xs ++ [newElem])) c)
    · by_cases hLt : xs.length < p.1
      · simp only [hLt, ↓reduceIte]; exact sepOr_intro_left _ _
      · have hEq : p.1 = xs.length := by omega
        simp only [hLt, ↓reduceIte]; rw [hEq]; exact sepOr_intro_right _ _
  · exact libcxx_vecSharedPtr16_push_back_rval_ptr_abi_ok elemRep hMove block allocPre allocMid
      allocPost vecPtr valPtr p.1 p.2 xs newElem newStack deleteStack hMatch hCode hVen hUndefSlow
      (fun hEq => by rw [← hEq]; exact hSlow p.2)

/-- Placement-generic V2 `FnSpecAt` proof for `push_back(T&&)` over existential `CxxVecAt`. -/
theorem libcxx_vecSharedPtr16_push_back_rval_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {real : CodeAtom} {slowTgt : TargetRef}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (hMove : SharedPtr16Movable elemRep)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr valPtr : BitVec 64) (xs : List α) (newElem : α) (newStack deleteStack : Nat)
    (hMatch : isVecSharedPtr16PushBackRvalAtom slowTgt real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hUndefSlow : pl.isUndefWeakTarget slowTgt = false)
    (hSlow : ∀ oldBuf : BitVec 64,
      AbiCallOk onExit (pl.resolveTarget slowTgt 0) ctx
        (vecSharedPtr16EmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          vecPtr valPtr xs.length oldBuf xs newElem newStack deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecSharedPtr16PushBackRvalCallSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr xs newElem (80 + Nat.max newStack deleteStack)) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (libcxx_vecSharedPtr16_push_back_rval_abi_ok elemRep hMove block allocPre allocMid allocPost
      vecPtr valPtr xs newElem newStack deleteStack hMatch hCode hVen hUndefSlow hSlow)
    (fun _ => rfl) (fun _ _ => rfl)

section PushBundled
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {pushAtom slowAtom : CodeAtom} {slowTgt : TargetRef}
  {α : Type} (elemRep : BitVec 64 → α → SepProp) (hMove : SharedPtr16Movable elemRep)
  (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
  (vecPtr valPtr : BitVec 64) (xs : List α) (newElem : α) (newStack deleteStack : Nat)
  (hMatchPush : isVecSharedPtr16PushBackRvalAtom slowTgt pushAtom = true)
  (hMatchSlow : isVecSharedPtr16EmplaceBackSlowAtom slowAtom = true)
  (hSlowAddr : pl.resolveTarget slowTgt 0 = pl.atomAddr slowAtom.id)
  (hUndefSlow : pl.isUndefWeakTarget slowTgt = false)
  (hCodePush : ctx ⊢ CodeAtomLoaded pushAtom pl) (hVenPush : ctx ⊢ AtomVeneersLoaded pushAtom pl)
  (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
include hMove hMatchPush hMatchSlow hSlowAddr hUndefSlow hCodePush hVenPush hCodeSlow

/-- Bundled AAPCS64 `AbiCallOk` proof for `push_back(T&&)` + `__emplace_back_slow_path(T&&)`
    with live-only veneers on the slow path. -/
theorem libcxx_vecSharedPtr16_push_back_rval_bundled_liveVeneers_abi_ok
    (hVenSlow : ctx ⊢ VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded slowAtom pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecSharedPtr16NewSpec allocPre allocMid block (16 * vecSharedPtr16PushGrowCap xs.length) newStack))
    (hDelete : xs.length ≠ 0 → ∀ oldBuf : BitVec 64, AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecSharedPtr16DeleteSpec allocMid allocPost block oldBuf (16 * xs.length) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr pushAtom.id) ctx
      (vecSharedPtr16PushBackRvalSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr xs newElem (80 + Nat.max newStack deleteStack)) :=
  libcxx_vecSharedPtr16_push_back_rval_abi_ok elemRep hMove block allocPre allocMid allocPost
    vecPtr valPtr xs newElem newStack deleteStack hMatchPush hCodePush hVenPush hUndefSlow
    (fun oldBuf => by
      rw [hSlowAddr]
      exact libcxx_vecSharedPtr16_emplace_back_slow_liveVeneers_abi_ok elemRep hMove block
        allocPre allocMid allocPost vecPtr valPtr xs.length oldBuf xs newElem newStack deleteStack
        hMatchSlow hCodeSlow hVenSlow hNew (fun hNe => hDelete hNe oldBuf))

/-- Bundled V2 `FnSpecAt` proof for `push_back(T&&)` + `__emplace_back_slow_path(T&&)`
    with live-only veneers on the slow path. -/
theorem libcxx_vecSharedPtr16_push_back_rval_bundled_liveVeneers_fnSpecAt
    (hVenSlow : ctx ⊢ VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded slowAtom pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecSharedPtr16NewSpec allocPre allocMid block (16 * vecSharedPtr16PushGrowCap xs.length) newStack))
    (hDelete : xs.length ≠ 0 → ∀ oldBuf : BitVec 64, AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecSharedPtr16DeleteSpec allocMid allocPost block oldBuf (16 * xs.length) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr pushAtom.id)
      (vecSharedPtr16PushBackRvalCallSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr xs newElem (80 + Nat.max newStack deleteStack)) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (libcxx_vecSharedPtr16_push_back_rval_bundled_liveVeneers_abi_ok elemRep hMove block allocPre
      allocMid allocPost vecPtr valPtr xs newElem newStack deleteStack hMatchPush hMatchSlow
      hSlowAddr hUndefSlow hCodePush hVenPush hCodeSlow hVenSlow hNew hDelete)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Bundled AAPCS64 `AbiCallOk` proof for `push_back(T&&)` + `__emplace_back_slow_path(T&&)`
    under full `AtomVeneersLoaded`. -/
theorem libcxx_vecSharedPtr16_push_back_rval_bundled_abi_ok
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecSharedPtr16NewSpec allocPre allocMid block (16 * vecSharedPtr16PushGrowCap xs.length) newStack))
    (hDelete : xs.length ≠ 0 → ∀ oldBuf : BitVec 64, AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecSharedPtr16DeleteSpec allocMid allocPost block oldBuf (16 * xs.length) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr pushAtom.id) ctx
      (vecSharedPtr16PushBackRvalSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr xs newElem (80 + Nat.max newStack deleteStack)) :=
  libcxx_vecSharedPtr16_push_back_rval_bundled_liveVeneers_abi_ok elemRep hMove block allocPre
    allocMid allocPost vecPtr valPtr xs newElem newStack deleteStack hMatchPush hMatchSlow
    hSlowAddr hUndefSlow hCodePush hVenPush hCodeSlow
    (Entails.trans hVenSlow vecSharedPtr16EmplaceBackSlowLiveVeneersLoaded_of_atomVeneersLoaded)
    hNew hDelete

/-- Bundled V2 `FnSpecAt` proof for `push_back(T&&)` + `__emplace_back_slow_path(T&&)`
    under full `AtomVeneersLoaded`. -/
theorem libcxx_vecSharedPtr16_push_back_rval_bundled_fnSpecAt
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl)
    (hNew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecSharedPtr16NewSpec allocPre allocMid block (16 * vecSharedPtr16PushGrowCap xs.length) newStack))
    (hDelete : xs.length ≠ 0 → ∀ oldBuf : BitVec 64, AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecSharedPtr16DeleteSpec allocMid allocPost block oldBuf (16 * xs.length) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr pushAtom.id)
      (vecSharedPtr16PushBackRvalCallSpec elemRep block allocPre allocMid allocPost
        vecPtr valPtr xs newElem (80 + Nat.max newStack deleteStack)) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (libcxx_vecSharedPtr16_push_back_rval_bundled_abi_ok elemRep hMove block allocPre allocMid
      allocPost vecPtr valPtr xs newElem newStack deleteStack hMatchPush hMatchSlow hSlowAddr
      hUndefSlow hCodePush hVenPush hCodeSlow hVenSlow hNew hDelete)
    (fun _ => rfl) (fun _ _ => rfl)

end PushBundled

section PushCxx
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {pushAtom slowAtom : CodeAtom} {slowTgt : TargetRef}
  (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
  {α : Type} (elemRep : BitVec 64 → α → SepProp) (hMove : SharedPtr16Movable elemRep)
  (vecPtr valPtr : BitVec 64) (xs : List α) (newElem : α) (physAvail slotsAvail : Nat)
  (hMatchPush : isVecSharedPtr16PushBackRvalAtom slowTgt pushAtom = true)
  (hMatchSlow : isVecSharedPtr16EmplaceBackSlowAtom slowAtom = true)
  (hSlowAddr : pl.resolveTarget slowTgt 0 = pl.atomAddr slowAtom.id)
  (hUndefSlow : pl.isUndefWeakTarget slowTgt = false)
  (hCodePush : ctx ⊢ CodeAtomLoaded pushAtom pl) (hVenPush : ctx ⊢ AtomVeneersLoaded pushAtom pl)
  (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
include hCxx hMove hMatchPush hMatchSlow hSlowAddr hUndefSlow hCodePush hVenPush hCodeSlow

/-- Budgeted `CxxAbiIface` `AbiCallOk` proof for `push_back(T&&)` with live-only slow-path veneers. -/
theorem libcxx_vecSharedPtr16_push_back_rval_cxxAbi_liveVeneers_abi_ok
    (hVenSlow : ctx ⊢ VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded slowAtom pl) :
    AbiCallOk onExit (pl.atomAddr pushAtom.id) ctx
      (vecSharedPtr16PushBackRvalCxxAbiSpec cxx elemRep vecPtr valPtr xs newElem
        physAvail slotsAvail) := by
  let reqBytes := 16 * vecSharedPtr16PushGrowCap xs.length
  refine abiCallOk_pure_pre
    (φ := reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail)
    (fun rb => by
      simp only [vecSharedPtr16PushBackRvalCxxAbiSpec]
      refine pure_sepConj_elim_left fun hP => ?_
      exact pure_sepConj_intro_left ⟨hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩
        (pure_sepConj_intro_left hP Entails.rfl))
    (fun ⟨hMax, hPhys, hSlots⟩ => ?_)
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  have hCapBnd : vecSharedPtr16PushGrowCap xs.length < 2 ^ 59 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    dsimp only [reqBytes] at hMax; omega
  have hReqPos : 0 < reqBytes := by
    have : 1 ≤ vecSharedPtr16PushGrowCap xs.length :=
      Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_max_right _ _)
    dsimp only [reqBytes]; omega
  refine AbiCallOk.conseq
    (spec := vecSharedPtr16PushBackRvalSpec elemRep cxx.Block
      (cxx.Heap physAvail slotsAvail) (cxx.Heap physMid slotsMid)
      (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (16 * xs.length)) slotsMid)
      vecPtr valPtr xs newElem (80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed))
    (by simp only [vecSharedPtr16PushBackRvalSpec, vecSharedPtr16PushBackRvalCxxAbiSpec]; omega)
    (fun rb => by
      simp only [vecSharedPtr16PushBackRvalCxxAbiSpec, vecSharedPtr16PushBackRvalSpec]
      refine pure_sepConj_elim_left fun hP => ?_
      exact pure_sepConj_intro_left ⟨hP.1, hP.2.1, hCapBnd⟩ Entails.rfl)
    (fun _ _ => by
      simp only [vecSharedPtr16PushBackRvalSpec, vecSharedPtr16PushBackRvalCxxAbiSpec]
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      have hWit : ∀ p s, physMid ≤ p → slotsMid ≤ s →
          cxx.Heap p s ⊢ (∃ₛ phys' slots' : Nat, ⌜physMid ≤ phys' ∧ slotsMid ≤ slots'⌝ ∗ cxx.Heap phys' slots') :=
        fun p s hp hs => Entails.trans (pure_sepConj_intro_left ⟨hp, hs⟩ Entails.rfl)
          (Entails.trans (sepExists_intro (fun s' => ⌜physMid ≤ p ∧ slotsMid ≤ s'⌝ ∗ cxx.Heap p s') s)
            (sepExists_intro (fun p' => ∃ₛ s', ⌜physMid ≤ p' ∧ slotsMid ≤ s'⌝ ∗ cxx.Heap p' s') p))
      refine sepOr_elim (hWit physAvail slotsAvail (Nat.sub_le _ _) (Nat.sub_le _ _)) ?_
      by_cases hLen0 : xs.length = 0
      · have hIte : (if xs.length = 0 then cxx.Heap physMid slotsMid
            else cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (16 * xs.length)) slotsMid) =
            cxx.Heap physMid slotsMid := by simp only [hLen0, ↓reduceIte]
        rw [hIte]; exact hWit physMid slotsMid (Nat.le_refl _) (Nat.le_refl _)
      · have hIte : (if xs.length = 0 then cxx.Heap physMid slotsMid
            else cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (16 * xs.length)) slotsMid) =
            cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (16 * xs.length)) slotsMid := by
          simp only [hLen0, ↓reduceIte]
        rw [hIte]; exact hWit _ slotsMid (Nat.le_add_right _ _) (Nat.le_refl _))
    (libcxx_vecSharedPtr16_push_back_rval_bundled_liveVeneers_abi_ok elemRep hMove cxx.Block
      (cxx.Heap physAvail slotsAvail) (cxx.Heap physMid slotsMid)
      (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (16 * xs.length)) slotsMid)
      vecPtr valPtr xs newElem cxx.newStackNeed cxx.deleteStackNeed
      hMatchPush hMatchSlow hSlowAddr hUndefSlow hCodePush hVenPush hCodeSlow hVenSlow
      (cxxAbi_vecSp16New_ok cxx hCxx hReqPos hMax hPhys hSlots)
      (fun _ oldBuf => cxxAbi_vecSp16Delete_ok cxx hCxx oldBuf (16 * xs.length) physMid slotsMid))

/-- Budgeted `CxxAbiIface` `FnSpecAt` proof for `push_back(T&&)` with live-only slow-path veneers. -/
theorem libcxx_vecSharedPtr16_push_back_rval_cxxAbi_liveVeneers_fnSpecAt
    (hVenSlow : ctx ⊢ VecSharedPtr16EmplaceBackSlowLiveVeneersLoaded slowAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr pushAtom.id)
      (vecSharedPtr16PushBackRvalCxxAbiCallSpec cxx elemRep vecPtr valPtr xs newElem
        physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (libcxx_vecSharedPtr16_push_back_rval_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep hMove
      vecPtr valPtr xs newElem physAvail slotsAvail hMatchPush hMatchSlow hSlowAddr hUndefSlow
      hCodePush hVenPush hCodeSlow hVenSlow)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Budgeted `CxxAbiIface` `AbiCallOk` proof for `push_back(T&&)` under full `AtomVeneersLoaded`. -/
theorem libcxx_vecSharedPtr16_push_back_rval_cxxAbi_abi_ok
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl) :
    AbiCallOk onExit (pl.atomAddr pushAtom.id) ctx
      (vecSharedPtr16PushBackRvalCxxAbiSpec cxx elemRep vecPtr valPtr xs newElem
        physAvail slotsAvail) :=
  libcxx_vecSharedPtr16_push_back_rval_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep hMove
    vecPtr valPtr xs newElem physAvail slotsAvail hMatchPush hMatchSlow hSlowAddr hUndefSlow
    hCodePush hVenPush hCodeSlow
    (Entails.trans hVenSlow vecSharedPtr16EmplaceBackSlowLiveVeneersLoaded_of_atomVeneersLoaded)

/-- Budgeted `CxxAbiIface` `FnSpecAt` proof for `push_back(T&&)` under full `AtomVeneersLoaded`. -/
theorem libcxx_vecSharedPtr16_push_back_rval_cxxAbi_fnSpecAt
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr pushAtom.id)
      (vecSharedPtr16PushBackRvalCxxAbiCallSpec cxx elemRep vecPtr valPtr xs newElem
        physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (libcxx_vecSharedPtr16_push_back_rval_cxxAbi_abi_ok cxx hCxx elemRep hMove
      vecPtr valPtr xs newElem physAvail slotsAvail hMatchPush hMatchSlow hSlowAddr hUndefSlow
      hCodePush hVenPush hCodeSlow hVenSlow)
    (fun _ => rfl) (fun _ _ => rfl)

end PushCxx

end -- public section

end VerifiedLibraries.Libcxx.Vector
