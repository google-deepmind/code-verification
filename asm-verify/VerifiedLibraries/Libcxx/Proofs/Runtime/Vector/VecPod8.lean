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
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.SymExec.InvFrame
import VerifiedLibraries.Libcxx.Generated.VecPod8EmplaceBackDecomp
import VerifiedLibraries.Libcxx.Generated.VecPod8ReserveDecomp

/-!
# LLVM 22 `libc++` 8-Byte POD `std::__1::vector<T>` Growth & `reserve` Proofs

Placement-generic **ProofLib V5 Tier 0 (`MidProg`)** machine-code proofs for arbitrary 8-byte
trivially-copyable POD element types `α`, exporting both raw 24-byte header contracts and
`CxxVecAtPtr` / `CxxAbiIface` specializations:

1. **`vecPod8EmplaceBackCanonAtom`** (`216` B / `54` insns, `isVecPod8EmplaceBackAtom`):
   `-fno-exceptions` `std::__1::vector<T>::emplace_back` slow-path growth lambda taking a
   24-byte capture closure `{ T** __end_slot; const T* __arg; vector<T>* __this; }` in `x0`.
   Supports live-only veneers (`0x70`, `0x94`, `0xac`; dead throw sites `0xd0`, `0xd4`
   unconstrained), `AtomVeneersLoaded`, raw 24-byte headers, `CxxVecAtPtr`, and `CxxAbiIface`.
2. **`vecPod8ReserveCanonAtom`** (`172` B / `43` insns, `isVecPod8ReserveAtom`):
   `-fno-exceptions` `std::__1::vector<T>::reserve(size_t)` covering both the fast no-op path
   (`n ≤ cap`, zero allocator or `memcpy` calls) and the reallocation path (`cap < n < 2 ^ 61`,
   allocating `8 * n` bytes via `_Znwm`, copying `8 * len` bytes via `memcpy`, updating the
   header, and tail-calling `_ZdlPvm(oldBuf, 8 * cap)` when `oldBuf ≠ 0`). Supports live-only
   veneers (`0x48`, `0x60`, `0x8c`; dead throw site `0xa8` unconstrained), `AtomVeneersLoaded`,
   raw 24-byte headers, `CxxVecAtPtr`, and `CxxAbiIface`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Generated.VecPod8EmplaceBackDecomp
open VerifiedLibraries.Libcxx.Generated.VecPod8ReserveDecomp

/-! ## 1. Growth Capacity, Flat-POD8 Element Representation, & Live Veneers -/

public section

/-- New element capacity chosen by LLVM 22 `libc++` 8-byte POD `std::vector<T>::emplace_back`
    slow-path growth (`max (2 * cap) (len + 1)`). -/
@[expose] def vecPod8NewCap (cap len : Nat) : Nat :=
  Nat.max (2 * cap) (len + 1)

/-- Canonical 8-byte flat-POD element representation backed by `elemBytes : α → List (BitVec 8)`. -/
@[expose] def pod8ElemRep {α : Type} (elemBytes : α → List (BitVec 8))
    (p : BitVec 64) (a : α) : SepProp :=
  ptsTo p .full (elemBytes a)

theorem flatMap_length_pod8 {α : Type} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 8) (xs : List α) :
    (xs.flatMap elemBytes).length = 8 * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.length_append, hLen x, ih, List.length_cons]
      omega

/-- Collapse an 8-byte POD `CxxElemsAt 8 elemRep` array into a single contiguous `ptsTo` slice. -/
theorem cxxElemsAt_pod8_to_ptsTo {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 8)
    (hTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (ptr : BitVec 64) (xs : List α) (hbnd : ptr.toNat + 8 * xs.length ≤ 2 ^ 64) :
    CxxElemsAt 8 elemRep ptr xs ⊢ ptsTo ptr .full (xs.flatMap elemBytes) := by
  induction xs generalizing ptr with
  | nil =>
      simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]
      exact Entails.rfl
  | cons x rest ih =>
      simp only [List.length_cons] at hbnd
      simp only [CxxElemsAt, List.flatMap_cons]
      have hRest : CxxElemsAt 8 elemRep (ptr + BitVec.ofNat 64 8) rest ⊢
          ptsTo (ptr + BitVec.ofNat 64 8) .full (rest.flatMap elemBytes) := by
        cases rest with
        | nil => simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]; exact Entails.rfl
        | cons y ys =>
            refine ih (ptr + BitVec.ofNat 64 8) ?_
            simp only [List.length_cons] at hbnd ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            omega
      refine Entails.trans (sepConj_mono (hTo ptr x (by omega)) hRest) ?_
      have hApp := ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := elemBytes x) (bs2 := rest.flatMap elemBytes)
        (by rw [hLen x, flatMap_length_pod8 hLen]; omega)
      rw [hLen x] at hApp
      exact Entails.of_eq hApp.symm

/-- Expand a contiguous `ptsTo` byte slice into an 8-byte POD `CxxElemsAt 8 elemRep` array. -/
theorem ptsTo_to_cxxElemsAt_pod8 {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 8)
    (hFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (ptr : BitVec 64) (xs : List α) (hbnd : ptr.toNat + 8 * xs.length ≤ 2 ^ 64) :
    ptsTo ptr .full (xs.flatMap elemBytes) ⊢ CxxElemsAt 8 elemRep ptr xs := by
  induction xs generalizing ptr with
  | nil =>
      simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]
      exact Entails.rfl
  | cons x rest ih =>
      simp only [List.length_cons] at hbnd
      simp only [CxxElemsAt, List.flatMap_cons]
      have hApp := ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := elemBytes x) (bs2 := rest.flatMap elemBytes)
        (by rw [hLen x, flatMap_length_pod8 hLen]; omega)
      rw [hLen x] at hApp
      have hRest : ptsTo (ptr + BitVec.ofNat 64 8) .full (rest.flatMap elemBytes) ⊢
          CxxElemsAt 8 elemRep (ptr + BitVec.ofNat 64 8) rest := by
        cases rest with
        | nil => simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]; exact Entails.rfl
        | cons y ys =>
            refine ih (ptr + BitVec.ofNat 64 8) ?_
            simp only [List.length_cons] at hbnd ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            omega
      exact Entails.trans (Entails.of_eq hApp)
        (sepConj_mono (hFrom ptr x (by omega)) hRest)

/-- Persistent bundle asserting that any linker range-extension veneers at the live call sites
    (`0x70` `_Znwm`, `0x94` `memcpy`, `0xac` `_ZdlPvm`) of a `vecPod8EmplaceBack` atom `real`
    are 4-byte aligned and loaded in executable memory. Dead throw sites (`0xd0`, `0xd4`) are
    unconstrained. -/
@[expose] def VecPod8EmplaceBackLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x70 ∨ r.offset = 0x94 ∨ r.offset = 0xac) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecPod8EmplaceBackLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecPod8EmplaceBackLiveVeneersLoaded real pl) := by
  unfold VecPod8EmplaceBackLiveVeneersLoaded
  infer_instance

/-- Discharge `VecPod8EmplaceBackLiveVeneersLoaded` from `veneerAt = none` at the 3 live sites
    (`0x70`, `0x94`, `0xac`), leaving dead throw offsets (`0xd0`, `0xd4`) unconstrained. -/
theorem vecPod8EmplaceBackLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h70 : pl.veneerAt real.id 0x70 = none)
    (h94 : pl.veneerAt real.id 0x94 = none)
    (hac : pl.veneerAt real.id 0xac = none) :
    emp ⊢ VecPod8EmplaceBackLiveVeneersLoaded real pl := by
  unfold VecPod8EmplaceBackLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h | h
  · rw [h, h70] at hVen; cases hVen
  · rw [h, h94] at hVen; cases hVen
  · rw [h, hac] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `VecPod8EmplaceBackLiveVeneersLoaded real pl`. -/
theorem vecPod8EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecPod8EmplaceBackLiveVeneersLoaded real pl := by
  unfold AtomVeneersLoaded VecPod8EmplaceBackLiveVeneersLoaded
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

/-- Persistent bundle asserting that any linker range-extension veneers at the live call/jump sites
    (`0x48` `_Znwm`, `0x60` `memcpy`, `0x8c` `_ZdlPvm`) of a `vecPod8Reserve` atom `real` are
    4-byte aligned and loaded in executable memory. The dead throw site (`0xa8`) is unconstrained. -/
@[expose] def VecPod8ReserveLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x48 ∨ r.offset = 0x60 ∨ r.offset = 0x8c) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecPod8ReserveLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecPod8ReserveLiveVeneersLoaded real pl) := by
  unfold VecPod8ReserveLiveVeneersLoaded
  infer_instance

/-- Discharge `VecPod8ReserveLiveVeneersLoaded` from `veneerAt = none` at the 3 live sites
    (`0x48`, `0x60`, `0x8c`), leaving the dead throw offset (`0xa8`) unconstrained. -/
theorem vecPod8ReserveLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h48 : pl.veneerAt real.id 0x48 = none)
    (h60 : pl.veneerAt real.id 0x60 = none)
    (h8c : pl.veneerAt real.id 0x8c = none) :
    emp ⊢ VecPod8ReserveLiveVeneersLoaded real pl := by
  unfold VecPod8ReserveLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h | h
  · rw [h, h48] at hVen; cases hVen
  · rw [h, h60] at hVen; cases hVen
  · rw [h, h8c] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `VecPod8ReserveLiveVeneersLoaded real pl`. -/
theorem vecPod8ReserveLiveVeneersLoaded_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecPod8ReserveLiveVeneersLoaded real pl := by
  unfold AtomVeneersLoaded VecPod8ReserveLiveVeneersLoaded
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

/-! ## 2. Parametric Allocator & `emplace_back` Specifications -/

/-- Abstract allocator `_Znwm(reqBytes)` contract parameterized over arbitrary allocator states
    `(allocPre, allocMid)` and ownership predicate `block`. -/
@[expose] def vecPod8NewSpec (allocPre allocMid : SepProp)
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

#derive_abi_frames vecPod8NewSpec

/-- Abstract allocator `_ZdlPvm(oldBuf, oldBytes)` contract parameterized over arbitrary allocator
    states `(allocMid, allocPost)` and ownership predicate `block`. -/
@[expose] def vecPod8DeleteSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64)
    (oldBytes deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = oldBuf ∧ rb.x1 = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
    ptsToUninit oldBuf oldBytes ∗
    block oldBuf oldBytes ∗
    allocMid
  post := fun _ _ => allocPost

#derive_abi_frames vecPod8DeleteSpec

/-- Raw 24-byte-header AAPCS64 `AbiSpec` for LLVM 22 8-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda (`vecPod8EmplaceBackCanonAtom`,
    `54` insns, `stackNeed := 80 + max newStack deleteStack`).
    Does not constrain `vecPtr ≠ 0` or `vecPtr % 8 = 0`, and threads `block` directly from
    `vecPod8NewSpec` to the postcondition so caller-defined allocator predicates (such as
    alignment and VA-limit invariants) pass through verbatim. -/
@[expose] def vecPod8EmplaceBackRawSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧
      oldBytes.length = 8 * len ∧
      newBytes.length = 8 ∧
      len ≤ cap ∧
      vecPod8NewCap cap len < 2 ^ 60 ∧
      (cap = 0 → oldBuf = 0#64) ∧
      (cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 8 * cap ≤ 2 ^ 64)⌝ ∗
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsToU64 endSlotPtr .full oldEndVal ∗
    ptsTo argPtr dqArg newBytes ∗
    ptsToU64 vecPtr .full oldBuf ∗
    ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (8 * len)) ∗
    ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (8 * cap)) ∗
    ptsTo oldBuf .full oldBytes ∗
    ptsToUninit (oldBuf + BitVec.ofNat 64 (8 * len)) (8 * (cap - len)) ∗
    (if cap = 0 then emp else block oldBuf (8 * cap)) ∗
    allocPre
  post := fun _ _ =>
    let newCap := vecPod8NewCap cap len
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsTo argPtr dqArg newBytes ∗
    (∃ₛ newBuf : BitVec 64,
      ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + 8 * newCap < 2 ^ 63⌝ ∗
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (8 * (len + 1))) ∗
      ptsToU64 vecPtr .full newBuf ∗
      ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (8 * (len + 1))) ∗
      ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (8 * newCap)) ∗
      ptsTo newBuf .full (oldBytes ++ newBytes) ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (8 * (len + 1))) (8 * (newCap - (len + 1))) ∗
      block newBuf (8 * newCap)) ∗
    (if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod8EmplaceBackRawSpec

/-- V2 `CallSpec` (1 GPR arg, void return) corresponding to `vecPod8EmplaceBackRawSpec`. -/
@[expose] def vecPod8EmplaceBackRawCallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (vecPod8EmplaceBackRawSpec block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
      oldEndVal newStack deleteStack)

/-- High-level `CxxVecAtPtr` AAPCS64 `AbiSpec` for LLVM 22 8-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda (`vecPod8EmplaceBackCanonAtom`,
    `54` insns, `stackNeed := 80 + max newStack deleteStack`).
    The closure at `closurePtr` holds `{ T** __end_slot; const T* __arg; vector<T>* __this; }`. -/
@[expose] def vecPod8EmplaceBackSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧ vecPod8NewCap cap xs.length < 2 ^ 60⌝ ∗
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsToU64 endSlotPtr .full oldEndVal ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    CxxVecAtPtr block 8 elemRep vecPtr cap oldBuf xs ∗
    allocPre
  post := fun _ _ =>
    let newCap := vecPod8NewCap cap xs.length
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    (∃ₛ newBuf : BitVec 64,
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (8 * (xs.length + 1))) ∗
      CxxVecAtPtr block 8 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
    (if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod8EmplaceBackSpec

/-- V2 `CallSpec` (1 GPR arg, void return) corresponding to `vecPod8EmplaceBackSpec`. -/
@[expose] def vecPod8EmplaceBackCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (vecPod8EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      newStack deleteStack)

end -- public section

/-! ## 3. Private V5 Environment, Live-Veneer Lowering, & `MidProg` Proof for `emplace_back` -/

private def emplaceProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := vecPod8EmplaceBack_l2, cc := 0 }

private def emplaceSymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr "_Znwm"
  else if s == 1 then pl.symAddr "memcpy"
  else if s == 2 then pl.symAddr "_ZdlPvm"
  else entry

private def emplaceStackOf (newStack deleteStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then newStack
  else if s == 1 then 0
  else if s == 2 then deleteStack
  else 80 + Nat.max newStack deleteStack

private theorem emplace_cc0 :
    vecPod8EmplaceBack_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem emplace_cc1 :
    vecPod8EmplaceBack_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem emplace_cc2 :
    vecPod8EmplaceBack_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem emplace_cc3 :
    vecPod8EmplaceBack_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem emplace_cc_eq :
    vecPod8EmplaceBack_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem emplace_frame_eq :
    vecPod8EmplaceBack_hints.frameSize = 80 := by decide

private theorem emplace_noTls :
    fnUsesTlsBase vecPod8EmplaceBack_l1 = false := by decide

private theorem emplace_liveOffsets_check :
    vecPod8EmplaceBackCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecPod8EmplaceBack_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x70 || r.offset == 0x94 || r.offset == 0xac
        else true
      else true) = true := by
  decide

private theorem emplace_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    VecPod8EmplaceBackLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod8EmplaceBackCanonAtom vecPod8EmplaceBack_hints
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod8EmplaceBackId real.id)
          (vecPod8EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod8EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := vectorIdMap1 canonVecPod8EmplaceBackId real.id
  let symMap := vecPod8EmplaceBackSymMap throwLenSym throwBadArraySym
  unfold VecPod8EmplaceBackLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp emplace_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : vecPod8EmplaceBack_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hOff : r.offset = 0x70 ∨ r.offset = 0x94 ∨ r.offset = 0xac := by
    rcases hAll with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hMem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hKind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hKind
  have hOff' : (remapReloc0 idMap symMap r).offset = 0x70 ∨
      (remapReloc0 idMap symMap r).offset = 0x94 ∨
      (remapReloc0 idMap symMap r).offset = 0xac := by
    simpa [remapReloc0, remapReloc0For] using hOff
  have hVen' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    simpa [pullPlacement0, idMap, vectorIdMap1, vecPod8EmplaceBackCanonAtom,
      canonVecPod8EmplaceBackId, remapReloc0, remapReloc0For] using hVen
  have hRes : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hRes]
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       (r0.offset = 0x70 ∨ r0.offset = 0x94 ∨ r0.offset = 0xac) ∧
       pl.veneerAt real.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜remapReloc0 idMap symMap r ∈ real.relocs ∧
       ((remapReloc0 idMap symMap r).kind = .call26 ∨
        (remapReloc0 idMap symMap r).kind = .jump26) ∧
       ((remapReloc0 idMap symMap r).offset = 0x70 ∨
        (remapReloc0 idMap symMap r).offset = 0x94 ∨
        (remapReloc0 idMap symMap r).offset = 0xac) ∧
       pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗
        VeneerLoaded v
          (pl.resolveTarget (remapReloc0 idMap symMap r).target
            (remapReloc0 idMap symMap r).addend))) :=
    Entails.trans (sepForall_elim _ (remapReloc0 idMap symMap r)) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem', hKind', hOff', hVen'⟩))
      (sepImp_mp _ _)))

private def newV4Spec (ccId : CallConvId) (allocPre allocMid : SepProp)
    (block : BitVec 64 → Nat → SepProp) (reqBytes : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 1 1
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

private def memcpyV4Spec (ccId : CallConvId) (slice : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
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

private def delV4Spec (ccId : CallConvId) (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (cap : Nat) (oldBuf : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 2 0
    (fun
      | [p, sz] =>
        ⌜cap ≠ 0 ∧ p = oldBuf ∧ sz = BitVec.ofNat 64 (8 * cap) ∧ oldBuf ≠ 0#64⌝ ∗
        ptsToUninit oldBuf (8 * cap) ∗
        block oldBuf (8 * cap) ∗
        allocMid
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [] => allocPost
      | _ => ⌜False⌝)

private def emplaceExt (pl : LinkPlacement) (entry : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (emplaceSymAddr pl entry) vecPod8EmplaceBack_ccTable
  let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1 (newV4Spec 1 allocPre allocMid block reqBytes)
  let e2 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e1 1 2 (memcpyV4Spec 2 slice)
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall e2 2 3 (delV4Spec 3 allocMid allocPost block cap oldBuf)

private theorem bv64_add_sub_cancel (a b : BitVec 64) : a + b - a = b := by bv_omega

private theorem bv64_ofNat_add1 (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [← BitVec.ofNat_add]

private theorem bv64_newBuf_add8 (newBuf : BitVec 64) (len : Nat) :
    newBuf + BitVec.ofNat 64 (8 * len) + 8#64 =
      newBuf + BitVec.ofNat 64 (8 * (len + 1)) := by
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]

private theorem bv64_newBuf_sub_cancel (newBuf : BitVec 64) (len : Nat) (hlen : len < 2 ^ 60) :
    newBuf + BitVec.ofNat 64 (8 * len) - (BitVec.ofNat 64 len <<< 3) = newBuf := by
  have hshl : BitVec.ofNat 64 len <<< 3 = BitVec.ofNat 64 (8 * len) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hshl]
  bv_omega

private theorem bv64_sshiftRight_mul8_3 {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3 = BitVec.ofNat 64 n := by
  have hmsb : (BitVec.ofNat 64 (8 * n)).msb = false := by
    rw [BitVec.msb_eq_toInt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    split <;> simp <;> omega
  have hshr : BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3 =
      BitVec.ofNat 64 (8 * n) >>> 3 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
    by_cases hlt : i + 3 < 64
    · simp [hlt, show 3 + i = i + 3 by omega]
    · have hge : 64 ≤ 3 + i := by omega
      simp [show ¬(3 + i < 64) by omega, hmsb,
        BitVec.getLsbD_of_ge (BitVec.ofNat 64 (8 * n)) (3 + i) hge]
  rw [hshr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem bv64_sshiftRight_mul8_2 {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 2 = BitVec.ofNat 64 (2 * n) := by
  have hmsb : (BitVec.ofNat 64 (8 * n)).msb = false := by
    rw [BitVec.msb_eq_toInt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    split <;> simp <;> omega
  have hshr : BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 2 =
      BitVec.ofNat 64 (8 * n) >>> 2 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
    by_cases hlt : i + 2 < 64
    · simp [hlt, show 2 + i = i + 2 by omega]
    · have hge : 64 ≤ 2 + i := by omega
      simp [show ¬(2 + i < 64) by omega, hmsb,
        BitVec.getLsbD_of_ge (BitVec.ofNat 64 (8 * n)) (2 + i) hge]
  rw [hshr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]
  omega

private theorem bv64_lsr61_eq_zero {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n >>> 61 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem bv64_lsl3_eq_mul8 {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64)]
  omega

private theorem emplace_arith_len {oldBuf : BitVec 64} {cap len : Nat}
    (hCapLt : vecPod8NewCap cap len < 2 ^ 60) :
    BitVec.sshiftRight ((oldBuf + BitVec.ofNat 64 (8 * len)) - oldBuf) 3 = BitVec.ofNat 64 len ∧
    ((BitVec.ofNat 64 len + 1#64) >>> 61 != 0#64) = false := by
  have hLen1Lt : len + 1 < 2 ^ 60 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
  refine ⟨?_, ?_⟩
  · rw [bv64_add_sub_cancel]
    exact bv64_sshiftRight_mul8_3 (by omega)
  · rw [bv64_ofNat_add1, bv64_lsr61_eq_zero (by omega)]
    rfl

private theorem emplace_arith_cap {oldBuf : BitVec 64} {cap len : Nat}
    (hCapLt : vecPod8NewCap cap len < 2 ^ 60) :
    BitVec.sshiftRight ((oldBuf + BitVec.ofNat 64 (8 * cap)) - oldBuf) 2 =
      BitVec.ofNat 64 (2 * cap) ∧
    (BitVec.ofNat 64 (8 * cap)).ult 0x7ffffffffffffff8#64 = true ∧
    (if (BitVec.ofNat 64 (len + 1)).ult (BitVec.ofNat 64 (2 * cap)) = true
      then BitVec.ofNat 64 (2 * cap) else BitVec.ofNat 64 (len + 1)) =
      BitVec.ofNat 64 (vecPod8NewCap cap len) ∧
    ((BitVec.ofNat 64 (vecPod8NewCap cap len) >>> 61 != 0#64) = false) ∧
    (BitVec.ofNat 64 (vecPod8NewCap cap len) <<< 3) =
      BitVec.ofNat 64 (8 * vecPod8NewCap cap len) := by
  have h2CapLt : 2 * cap < 2 ^ 60 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCapLt
  have hLen1Lt : len + 1 < 2 ^ 60 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bv64_add_sub_cancel]
    exact bv64_sshiftRight_mul8_2 (by omega)
  · simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega : 8 * cap < 2 ^ 64)]
    have hMax : (0x7ffffffffffffff8#64 : BitVec 64).toNat = 9223372036854775800 := rfl
    omega
  · unfold vecPod8NewCap
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
      Nat.mod_eq_of_lt (by omega : len + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * cap < 2 ^ 64)]
    split <;> (congr 1; simp only [Nat.max_def]; split <;> omega)
  · rw [bv64_lsr61_eq_zero (by omega)]
    rfl
  · exact bv64_lsl3_eq_mul8 (by omega)

private theorem emplace_raw_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entry : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (hOldLen : oldBytes.length = 8 * len) (hNewLen : newBytes.length = 8)
    (hLenLe : len ≤ cap) (hCapLt : vecPod8NewCap cap len < 2 ^ 60)
    (hCap0 : cap = 0 → oldBuf = 0#64)
    (hCapNz : cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 8 * cap ≤ 2 ^ 64) :
    (ptsToU64 closurePtr dqClos endSlotPtr ∗
      ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
      ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
      ptsToU64 endSlotPtr .full oldEndVal ∗
      ptsTo argPtr dqArg newBytes ∗
      ptsToU64 vecPtr .full oldBuf ∗
      ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (8 * len)) ∗
      ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (8 * cap)) ∗
      ptsTo oldBuf .full oldBytes ∗
      ptsToUninit (oldBuf + BitVec.ofNat 64 (8 * len)) (8 * (cap - len)) ∗
      (if cap = 0 then emp else block oldBuf (8 * cap)) ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased emplaceProg
        (emplaceExt pl entry allocPre allocMid allocPost block
          (8 * vecPod8NewCap cap len) oldBytes cap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 [.int .w64 closurePtr]
        (fun rets =>
          match rets with
          | [] =>
            let newCap := vecPod8NewCap cap len
            ptsToU64 closurePtr dqClos endSlotPtr ∗
            ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
            ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
            ptsTo argPtr dqArg newBytes ∗
            (∃ₛ newBuf : BitVec 64,
              ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + 8 * newCap < 2 ^ 63⌝ ∗
              ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (8 * (len + 1))) ∗
              ptsToU64 vecPtr .full newBuf ∗
              ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (8 * (len + 1))) ∗
              ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (8 * newCap)) ∗
              ptsTo newBuf .full (oldBytes ++ newBytes) ∗
              ptsToUninit (newBuf + BitVec.ofNat 64 (8 * (len + 1))) (8 * (newCap - (len + 1))) ∗
              block newBuf (8 * newCap)) ∗
            (if cap = 0 then allocMid else allocPost)
          | _ => ⌜False⌝) := by
  prog_inline
  intro ab _
  obtain ⟨hAsr3, hOvf1⟩ := emplace_arith_len (oldBuf := oldBuf) hCapLt
  obtain ⟨hAsr2, hCapLtMax, hSelCap, hOvf2, hShl3⟩ := emplace_arith_cap (oldBuf := oldBuf) hCapLt
  prog_steps_block
  rw [hAsr3, hOvf1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hAsr2, bv64_ofNat_add1, bv64_add_sub_cancel oldBuf (BitVec.ofNat 64 (8 * cap)),
    hCapLtMax]
  simp only [↓reduceIte]
  rw [hSelCap, hOvf2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hShl3]
  prog_ext_call! => newBuf
  ipm enter as [[pure hNewBnd, hNewUninit, hNewBlk, hAllocMid], hRest]
  rcases hNewBnd with ⟨hNewNe, hNewLt63⟩
  let newCap := vecPod8NewCap cap len
  have hNewCapGe : len + 1 ≤ newCap := Nat.le_max_right _ _
  have hLenLt60 : len < 2 ^ 60 := by
    have : len + 1 < 2 ^ 60 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
    omega
  have hLenToNat : (BitVec.ofNat 64 (8 * len)).toNat = 8 * len := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hSplitNew : ptsToUninit newBuf (8 * newCap) =
      (ptsToUninit newBuf (BitVec.ofNat 64 (8 * len)).toNat ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (8 * len)) 8 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (8 * (len + 1))) (8 * (newCap - (len + 1)))) := by
    rw [hLenToNat]
    have h1 := ptsToUninit_add (addr := newBuf) (m := 8 * len)
      (n := 8 + 8 * (newCap - (len + 1))) (by omega)
    have h2 := ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (8 * len))
      (m := 8) (n := 8 * (newCap - (len + 1))) (by omega)
    have hSum : 8 * len + (8 + 8 * (newCap - (len + 1))) = 8 * newCap := by omega
    have hAdd : newBuf + BitVec.ofNat 64 (8 * len) + BitVec.ofNat 64 8 =
        newBuf + BitVec.ofNat 64 (8 * (len + 1)) :=
      bv64_newBuf_add8 newBuf len
    rw [hSum] at h1
    rw [hAdd] at h2
    rw [h1, h2]
  ipm have [hNewPre, hNewSlot, hNewSpare] consuming hNewUninit by (Entails.of_eq hSplitNew)
  ipm exit
  rw [bv64_add_sub_cancel oldBuf (BitVec.ofNat 64 (8 * len))]
  prog_steps_block
  have hTakeNew : (newBytes.drop 0).take MemW.w64.bytes = newBytes := by
    simp [MemW.bytes, ← hNewLen]
  rw [hTakeNew, Val.encodeLE_decodeLE .w64 hNewLen,
    bv64_newBuf_sub_cancel newBuf len hLenLt60,
    bv64_newBuf_add8 newBuf len]
  have hOldBnd : oldBuf.toNat + 8 * len ≤ 2 ^ 64 := by
    by_cases h0 : cap = 0
    · have hlen0 : len = 0 := by omega
      have hbuf0 := hCap0 h0
      subst hlen0; subst hbuf0; simp
    · obtain ⟨_, hle64⟩ := hCapNz h0
      have : 8 * len ≤ 8 * cap := Nat.mul_le_mul_left 8 hLenLe
      omega
  have hMcPre :
      oldBytes.length = (BitVec.ofNat 64 (8 * len)).toNat ∧
      newBuf.toNat + (BitVec.ofNat 64 (8 * len)).toNat ≤ 2 ^ 64 ∧
      oldBuf.toNat + (BitVec.ofNat 64 (8 * len)).toNat ≤ 2 ^ 64 := by
    rw [hLenToNat, hOldLen]
    exact ⟨rfl, by omega, hOldBnd⟩
  prog_ext_call! => _mcRet
  prog_steps_block
  have hMergeNew :
      (ptsTo newBuf .full oldBytes ∗
        ptsTo (newBuf + BitVec.ofNat 64 (8 * len)) .full newBytes) ⊢
      ptsTo newBuf .full (oldBytes ++ newBytes) := by
    have hApp := ptsTo_append (addr := newBuf) (dq := .full)
      (bs1 := oldBytes) (bs2 := newBytes)
      (by rw [hOldLen, hNewLen]; omega)
    rw [hOldLen] at hApp
    exact Entails.of_eq hApp.symm
  have hEndEq : ptsTo endSlotPtr .full (leBytes64 (newBuf + BitVec.ofNat 64 (8 * (len + 1)))) =
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (8 * (len + 1))) := rfl
  have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
  have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (8 * (len + 1)))) =
      ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (8 * (len + 1))) := rfl
  have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (8 * newCap))) =
      ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (8 * newCap)) := rfl
  by_cases h0 : cap = 0
  · have hlen0 : len = 0 := by omega
    have hbuf0 := hCap0 h0
    have hOldNil : oldBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0; subst hlen0; subst hbuf0; subst hOldNil
    simp only [beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    change _ ⊢ _
    dsimp only [Val.encodeLE, Val.as64, newCap]
    simp only [Nat.mul_zero, BitVec.add_zero, ptsTo_nil]
    rw [hEndEq, hB0Eq, hE0Eq, hC0Eq]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ newBuf))))))
    have hPureNew : newBuf ≠ 0#64 ∧ newBuf.toNat + 8 * vecPod8NewCap 0 0 < 2 ^ 63 :=
      ⟨hNewNe, hNewLt63⟩
    ipm enter
    ipm frame!
  · obtain ⟨hOldNe, hOldLe64⟩ := hCapNz h0
    have hBeqFalse : (oldBuf == 0#64) = false := beq_false_of_ne hOldNe
    rw [hBeqFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    simp only [h0, ↓reduceIte]
    have hMergeOldEq :
        (ptsToUninit oldBuf (8 * len) ∗
          ptsToUninit (oldBuf + BitVec.ofNat 64 (8 * len)) (8 * (cap - len))) =
        ptsToUninit oldBuf (8 * cap) := by
      have h1 := ptsToUninit_add (addr := oldBuf) (m := 8 * len)
        (n := 8 * (cap - len)) (by omega)
      have hSum : 8 * len + 8 * (cap - len) = 8 * cap := by omega
      rw [hSum] at h1
      exact h1.symm
    ipm enter
    ipm update hOldPreU by stackFrame_ptsTo_to_uninit_len (addr := oldBuf) hOldLen
    ipm exit
    sep_rw [hMergeOldEq]
    prog_ext_call! => _
    prog_steps_block
    change _ ⊢ _
    dsimp only [Val.encodeLE, Val.as64, newCap]
    rw [hEndEq, hB0Eq, hE0Eq, hC0Eq]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ newBuf))))))
    have hPureNew : newBuf ≠ 0#64 ∧ newBuf.toNat + 8 * vecPod8NewCap cap len < 2 ^ 63 :=
      ⟨hNewNe, hNewLt63⟩
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo newBuf .full oldBytes ∗
            ptsTo (newBuf + BitVec.ofNat 64 (8 * len)) .full newBytes) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hMergeNew) ?_
    ipm enter
    ipm frame!

private theorem emplaceExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block reqBytes newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full slice))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    Arm64ExtSound onExit ctx
      (emplaceExt pl entry allocPre allocMid allocPost block reqBytes slice cap oldBuf)
      (emplaceStackOf newStack deleteStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (emplaceSymAddr pl entry) vecPod8EmplaceBack_ccTable)
      (emplaceStackOf newStack deleteStack) .sysv :=
    arm64ExtSound_empty (emplaceSymAddr pl entry) vecPod8EmplaceBack_ccTable
      (emplaceStackOf newStack deleteStack)
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (newV4Spec 1 allocPre allocMid block reqBytes)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hnew
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, newV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, vecPod8NewSpec]
      exact Entails.rfl
    · intro _ rb' _
      dsimp only [V4CallSpec.toCallSpec, newV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod8NewSpec]
      exact Entails.rfl
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := newV4Spec 1 allocPre allocMid block reqBytes)
    emplace_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  have hMcFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyV4Spec 2 slice)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hmemcpy
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
    · intro rb rb' _
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
  have h2 := arm64ExtSound_withCall h1 (sym := 1) (ccId := 2)
    (spec := memcpyV4Spec 2 slice)
    emplace_cc2
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega))
    hMcFn
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (delV4Spec 3 allocMid allocPost block cap oldBuf)) := by
    by_cases h0c : cap = 0
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, delV4Spec, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hne, _, _, _⟩
      exact (hne h0c).elim
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hdel h0c)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, delV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, vecPod8DeleteSpec]
        exact pure_sepConj_elim_left fun ⟨_, h1, h2, h3⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, delV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod8DeleteSpec]
        exact Entails.rfl
  exact arm64ExtSound_withCall h2 (sym := 2) (ccId := 3)
    (spec := delV4Spec 3 allocMid allocPost block cap oldBuf)
    emplace_cc3
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 deleteStack .sysv (by omega) (by omega))
    hDelFn

private theorem emplace_pull_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym throwBadArraySym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod8EmplaceBackId realId)
      (vecPod8EmplaceBackSymMap throwLenSym throwBadArraySym)).atomAddr
      vecPod8EmplaceBackCanonAtom.id = pl.atomAddr realId := by
  simp [pullPlacement0, vectorIdMap1, vecPod8EmplaceBackCanonAtom, canonVecPod8EmplaceBackId]

private theorem emplace_pull_symAddr_std (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym throwBadArraySym : String)
    (sym : String) (h1 : sym ≠ vecPod8ThrowLengthErrorSym)
    (h2 : sym ≠ stdThrowBadArrayNewLengthSym) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod8EmplaceBackId realId)
      (vecPod8EmplaceBackSymMap throwLenSym throwBadArraySym)).symAddr sym =
      pl.symAddr sym := by
  simp [pullPlacement0, vecPod8EmplaceBackSymMap, h1, h2]

private theorem emplace_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String}
    (envCtx : Arm64EnvCtx) (newStack deleteStack : Nat)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8EmplaceBackLiveVeneersLoaded real pl)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      vecPod8EmplaceBack_ccTable.lookup cId = some c →
      callConvToCallSig? c (emplaceStackOf newStack deleteStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (emplaceSymAddr pl (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 1 0 0 0 false) (80 + Nat.max newStack deleteStack) .sysv
      vecPod8EmplaceBack_l2 := by
  let idMap := vectorIdMap1 canonVecPod8EmplaceBackId real.id
  let symMap := vecPod8EmplaceBackSymMap throwLenSym throwBadArraySym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded vecPod8EmplaceBackCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod8EmplaceBack_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecPod8EmplaceBackCanonAtom
      vecPod8EmplaceBack_hints pl' :=
    Entails.trans hVenLive (emplace_pull_liveVeneers hMatch)
  let stackOf := emplaceStackOf newStack deleteStack
  have hStackLe : ∀ d ∈ vecPod8EmplaceBack_hints.callees,
      stackOf d.sym ≤ Nat.max newStack deleteStack := by
    intro d hd
    simp only [vecPod8EmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_max_right _ _
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    vecPod8EmplaceBackCanonAtom pl' ctx
    vecPod8EmplaceBack_ccTable vecPod8EmplaceBack_cc
    vecPod8EmplaceBack_hints vecPod8EmplaceBack_l1 envCtx
    (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) emplace_noTls hCode' hVen'
    vecPod8EmplaceBack_atom_ok hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [vecPod8EmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl.symAddr "_Znwm"
          rw [BitVec.add_zero]
          exact emplace_pull_symAddr_std pl real.id throwLenSym throwBadArraySym "_Znwm"
            (by decide) (by decide)
        simpa [emplaceSymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by
          change pl'.symAddr "memcpy" + 0#64 = pl.symAddr "memcpy"
          rw [BitVec.add_zero]
          exact emplace_pull_symAddr_std pl real.id throwLenSym throwBadArraySym "memcpy"
            (by decide) (by decide)
        simpa [emplaceSymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = pl.symAddr "_ZdlPvm" := by
          change pl'.symAddr "_ZdlPvm" + 0#64 = pl.symAddr "_ZdlPvm"
          rw [BitVec.add_zero]
          exact emplace_pull_symAddr_std pl real.id throwLenSym throwBadArraySym "_ZdlPvm"
            (by decide) (by decide)
        simpa [emplaceSymAddr, hSym] using hSpec)
  have hLo2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := vecPod8EmplaceBack_l2)
    (fnLo := vecPod8EmplaceBack_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecPod8EmplaceBack_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1).forget
  have hEntryEq : pl'.atomAddr vecPod8EmplaceBackCanonAtom.id = pl.atomAddr real.id :=
    emplace_pull_atomAddr pl real.id throwLenSym throwBadArraySym
  simpa only [hEntryEq, emplace_cc_eq, emplace_frame_eq] using hLo2

/-! ## 4. Public `emplace_back` Theorems (Raw, `CxxVecAtPtr`, & `CxxAbiIface`) -/

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` (raw 24-byte header) for any LLVM 22 8-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod8EmplaceBackCanonAtom`, requiring only live-site veneers (`0x70`, `0x94`, `0xac`). -/
theorem libcxx_vecPod8_emplace_back_raw_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * vecPod8NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8EmplaceBackRawCallSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
        oldEndVal newStack deleteStack) := by
  let entry := pl.atomAddr real.id
  let ext := emplaceExt pl entry allocPre allocMid allocPost block
    (8 * vecPod8NewCap cap len) oldBytes cap oldBuf
  let stackOf := emplaceStackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    emplaceExt_sound allocPre allocMid allocPost block
      (8 * vecPod8NewCap cap len) oldBytes cap oldBuf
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
        (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv vecPod8EmplaceBack_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact emplace_lower_liveVeneers envCtx newStack deleteStack hMatch hCode hVenLive hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max newStack deleteStack)
    (fn := vecPod8EmplaceBack_l2)
    (spec := vecPod8EmplaceBackRawCallSpec block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
      oldEndVal newStack deleteStack)
    hExt emplace_cc0 rfl (by simp [stackOf, emplaceStackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecPod8EmplaceBackRawCallSpec,
    CallSpec.ofAbiSpec, vecPod8EmplaceBackRawSpec]
  refine matchGprList_elim 1 args _
    (fun a => wpProgCall arm64V4Arch .erased emplaceProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 1 a fun _ => matchGprList 0 rets fun _ =>
        let newCap := vecPod8NewCap cap len
        ptsToU64 closurePtr dqClos endSlotPtr ∗
        ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
        ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
        ptsTo argPtr dqArg newBytes ∗
        (∃ₛ newBuf : BitVec 64,
          ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + 8 * newCap < 2 ^ 63⌝ ∗
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (8 * (len + 1))) ∗
          ptsToU64 vecPtr .full newBuf ∗
          ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (8 * (len + 1))) ∗
          ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (8 * newCap)) ∗
          ptsTo newBuf .full (oldBytes ++ newBytes) ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (8 * (len + 1))) (8 * (newCap - (len + 1))) ∗
          block newBuf (8 * newCap)) ∗
        (if cap = 0 then allocMid else allocPost)))
    fun vals hVals => ?_
  rcases vals with _ | ⟨x0, _ | _⟩ <;> try simp at hVals
  dsimp only [matchGprList, CallSig.c]
  rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
  dsimp only [CallSig.regsOfVals, RegLoc.write, writeGpr8, AbiVal.as64, List.map]
  refine pure_sepConj_elim_left fun ⟨hx0, hOldLen, hNewLen, hLenLe, hCapLt, hCap0, hCapNz⟩ => ?_
  subst x0
  dsimp only [matchGprList]
  have hPostEq : ∀ P : SepProp, (fun rets => matchGprList 0 rets fun _ => P) =
      (fun rets => match rets with | [] => P | _ => ⌜False⌝) := fun P =>
    funext fun r => by cases r <;> rfl
  rw [hPostEq]
  exact emplace_raw_wp block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg len cap oldBuf oldBytes newBytes oldEndVal
    hOldLen hNewLen hLenLe hCapLt hCap0 hCapNz

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` (raw 24-byte header) for any LLVM 22 8-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod8EmplaceBackCanonAtom`, requiring only live-site veneers (`0x70`, `0x94`, `0xac`). -/
theorem libcxx_vecPod8_emplace_back_raw_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * vecPod8NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8EmplaceBackRawSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
        oldEndVal newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0) (sn := 80 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod8_emplace_back_raw_liveVeneers_fnSpecAt block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
      oldEndVal newStack deleteStack hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod8_emplace_back_raw_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod8_emplace_back_raw_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * vecPod8NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8EmplaceBackRawCallSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
        oldEndVal newStack deleteStack) :=
  libcxx_vecPod8_emplace_back_raw_liveVeneers_fnSpecAt block allocPre allocMid allocPost
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
    oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod8EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod8_emplace_back_raw_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod8_emplace_back_raw_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * vecPod8NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8EmplaceBackRawSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
        oldEndVal newStack deleteStack) :=
  libcxx_vecPod8_emplace_back_raw_liveVeneers_abi_ok block allocPre allocMid allocPost
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
    oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod8EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` over `CxxVecAtPtr` for any LLVM 22 8-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod8EmplaceBackCanonAtom`, requiring only live-site veneers (`0x70`, `0x94`, `0xac`). -/
theorem libcxx_vecPod8_emplace_back_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * vecPod8NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) := by
  have hRaw := libcxx_vecPod8_emplace_back_raw_liveVeneers_abi_ok
    block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg xs.length cap oldBuf (xs.flatMap elemBytes) (elemBytes newElem)
    oldEndVal newStack deleteStack hMatch hCode hVenLive hnew hmemcpy hdel
  have hFrame := AbiCallOk.frame
    (⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝) hRaw
  refine AbiCallOk.conseq
    (spec := (vecPod8EmplaceBackRawSpec block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg xs.length cap oldBuf
      (xs.flatMap elemBytes) (elemBytes newElem) oldEndVal newStack deleteStack).frame
      ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝)
    (spec' := vecPod8EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      newStack deleteStack)
    (Nat.le_refl _) ?_ ?_ hFrame
  · intro rb
    dsimp only [vecPod8EmplaceBackSpec, AbiSpec.frame, vecPod8EmplaceBackRawSpec]
    unfold CxxVecAtPtr CxxVecBufOwn
    refine pure_sepConj_elim_left fun ⟨hx0, hCapLt⟩ => ?_
    by_cases h0 : cap = 0
    · subst h0
      simp only [↓reduceIte]
      ipm enter as [hC0, hC8, hC16, hEnd, hArg, [pure hVec, hB, hE, hC, pure hBuf0], hAlloc]
      rcases hBuf0 with ⟨hxs0, hbuf0⟩
      subst hxs0; subst hbuf0
      ipm exit
      simp only [List.length_nil, List.flatMap_nil, Nat.mul_zero, Nat.sub_self,
        BitVec.add_zero, ptsTo_nil, ptsToUninit_zero]
      refine pure_sepConj_intro_right hVec (pure_sepConj_intro_left
        ⟨hx0, trivial, hElemLen newElem, Nat.le_refl 0, hCapLt, fun _ => trivial,
          fun h => (h rfl).elim⟩ ?_)
      ipm enter
      ipm frame!
    · simp only [h0, ↓reduceIte]
      ipm enter as [hC0, hC8, hC16, hEnd, hArg, [pure hVec, hB, hE, hC, [pure hBufNz, hElems, hSpare, hBlk]], hAlloc]
      rcases hBufNz with ⟨hLenLe, hOldNe, hOldLt63⟩
      have hTo : CxxElemsAt 8 elemRep oldBuf xs ⊢ ptsTo oldBuf .full (xs.flatMap elemBytes) :=
        cxxElemsAt_pod8_to_ptsTo hElemLen hElemTo oldBuf xs (by
          have : 8 * xs.length ≤ 8 * cap := Nat.mul_le_mul_left 8 hLenLe
          omega)
      ipm have hPts consuming hElems by hTo
      ipm exit
      refine pure_sepConj_intro_right hVec (pure_sepConj_intro_left
        ⟨hx0, flatMap_length_pod8 hElemLen xs, hElemLen newElem, hLenLe, hCapLt,
          fun h => h.elim, fun _ => ⟨hOldNe, by omega⟩⟩ ?_)
      ipm enter
      ipm frame!
  · intro rb rb'
    dsimp only [vecPod8EmplaceBackSpec, AbiSpec.frame, vecPod8EmplaceBackRawSpec]
    ipm enter as [[hC0, hC8, hC16, hArg, [exists newBuf, [pure hNewBnd, hEnd, hB, hE, hC, hPts, hSpare, hBlk]], hAlloc], pure hVec]
    rcases hNewBnd with ⟨hNewNe, hNewLt63⟩
    have hNewCapGe : xs.length + 1 ≤ vecPod8NewCap cap xs.length := Nat.le_max_right _ _
    have hNewCapNe : vecPod8NewCap cap xs.length ≠ 0 := by omega
    have hFm : (xs ++ [newElem]).flatMap elemBytes = xs.flatMap elemBytes ++ elemBytes newElem := by
      simp
    have hFrom : ptsTo newBuf .full (xs.flatMap elemBytes ++ elemBytes newElem) ⊢
        CxxElemsAt 8 elemRep newBuf (xs ++ [newElem]) := by
      rw [← hFm]
      exact ptsTo_to_cxxElemsAt_pod8 hElemLen hElemFrom newBuf (xs ++ [newElem]) (by
        simp only [List.length_append, List.length_singleton]
        have : 8 * (xs.length + 1) ≤ 8 * vecPod8NewCap cap xs.length :=
          Nat.mul_le_mul_left 8 hNewCapGe
        omega)
    ipm have hElems consuming hPts by hFrom
    ipm exit
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ newBuf))))))
    unfold CxxVecAtPtr CxxVecBufOwn
    simp only [hNewCapNe, ↓reduceIte, List.length_append, List.length_singleton]
    have hBufPure : xs.length + 1 ≤ vecPod8NewCap cap xs.length ∧ newBuf ≠ 0#64 ∧
        newBuf.toNat + 8 * vecPod8NewCap cap xs.length < 2 ^ 63 :=
      ⟨hNewCapGe, hNewNe, hNewLt63⟩
    ipm enter
    ipm frame!

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` over `CxxVecAtPtr` for any LLVM 22 8-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod8EmplaceBackCanonAtom`, requiring only live-site veneers (`0x70`, `0x94`, `0xac`). -/
theorem libcxx_vecPod8_emplace_back_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * vecPod8NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (libcxx_vecPod8_emplace_back_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo hElemFrom
      block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
      dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
      hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod8_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod8_emplace_back_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * vecPod8NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod8_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod8EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod8_emplace_back_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod8_emplace_back_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * vecPod8NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod8_emplace_back_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod8EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Budgeted `CxxAbiIface` specialization of `vecPod8EmplaceBackSpec`. -/
@[expose] def vecPod8EmplaceBackCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  let reqBytes := 8 * vecPod8NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  vecPod8EmplaceBackSpec elemRep elemBytes cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (8 * cap)) slotsMid)
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed

/-- V2 `CallSpec` corresponding to `vecPod8EmplaceBackCxxAbiSpec`. -/
@[expose] def vecPod8EmplaceBackCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecPod8EmplaceBackCxxAbiSpec cxx elemRep elemBytes closurePtr endSlotPtr argPtr vecPtr
      dqClos dqArg cap oldBuf xs newElem oldEndVal physAvail slotsAvail)

end -- public section

private theorem cxxAbi_vecPod8New_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (reqBytes physAvail slotsAvail : Nat)
    (hPos : 1 ≤ reqBytes)
    (hMax : reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost reqBytes)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes))
        cxx.Block reqBytes cxx.newStackNeed) := by
  have hLt64 : reqBytes < 2 ^ 64 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
    omega
  have hNew := cxx.new_ok_in_ctx hCxx physAvail slotsAvail
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [vecPod8NewSpec]
  sym_open_inv as ⟨hx0⟩
  have hReqEq : max rb0.x0.toNat 1 = reqBytes := by
    rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]
    exact Nat.max_eq_left hPos
  have hCall := hNew rb0 cxx.newStackNeed hsp (Nat.le_refl _)
  dsimp only [cxxNewNonOomSpec] at hCall
  rw [hReqEq] at hCall
  refine Reaches.conseq ?_ (fun pc' => ?_) hCall
  · refine Entails.trans ?_ (by sep_perm :
      (⌜reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cxx.newStackNeed ∗
         cxx.Heap physAvail slotsAvail)) ⊢ _)
    exact pure_sepConj_intro_left ⟨hMax, hPhys, hSlots⟩ (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine pure_sepConj_elim_left fun ⟨hne, _, hva, _⟩ => ?_
    have hvaLt63 : rb'.x0.toNat + reqBytes < 2 ^ 63 := by
      have : USER_VA_LIMIT < 2 ^ 63 := by decide
      omega
    exact pure_sepConj_intro_left ⟨hne, hvaLt63⟩ Entails.rfl

private theorem cxxAbi_vecPod8Delete_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (oldBuf : BitVec 64) (oldBytes physMid slotsMid : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec (cxx.Heap physMid slotsMid)
        (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund oldBytes) slotsMid)
        cxx.Block oldBuf oldBytes cxx.deleteStackNeed) := by
  have hDel := AbiCallOk.mono_ctx hCxx
    (cxx.delete_sized_block_ok oldBuf oldBytes physMid slotsMid)
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec cxx.Heap cxx.Block oldBuf oldBytes physMid slotsMid cxx.deleteStackNeed)
    (spec' := vecPod8DeleteSpec (cxx.Heap physMid slotsMid)
      (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund oldBytes) slotsMid)
      cxx.Block oldBuf oldBytes cxx.deleteStackNeed)
    (Nat.le_refl _) ?_ ?_ hDel
  · intro rb
    dsimp only [vecPod8DeleteSpec, freeBlockBudgetSpec]
    exact pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ =>
      pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl
  · intro _ _; exact Entails.rfl

public section

/-- `CxxAbiIface` specialization of `libcxx_vecPod8_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod8_emplace_back_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 8 * vecPod8NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (8 * vecPod8NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (8 * vecPod8NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) := by
  let reqBytes := 8 * vecPod8NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  have hPos : 1 ≤ reqBytes := by
    have : xs.length + 1 ≤ vecPod8NewCap cap xs.length := Nat.le_max_right _ _
    dsimp only [reqBytes]; omega
  exact libcxx_vecPod8_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes
    hElemLen hElemTo hElemFrom cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (8 * cap)) slotsMid)
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed
    hMatch hCode hVenLive
    (cxxAbi_vecPod8New_ok cxx hCxx reqBytes physAvail slotsAvail hPos hMax hPhys hSlots)
    hmemcpy
    (fun _ => cxxAbi_vecPod8Delete_ok cxx hCxx oldBuf (8 * cap) physMid slotsMid)

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` wrapper for `vecPod8EmplaceBackCanonAtom`. -/
theorem libcxx_vecPod8_emplace_back_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 8 * vecPod8NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (8 * vecPod8NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (8 * vecPod8NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod8_emplace_back_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod8EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod8EmplaceBackCanonAtom` (live-only veneers). -/
theorem libcxx_vecPod8_emplace_back_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 8 * vecPod8NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (8 * vecPod8NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (8 * vecPod8NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod8_emplace_back_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
      hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
      cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
      hMatch hCode hVenLive hmemcpy)

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod8EmplaceBackCanonAtom` (`AtomVeneersLoaded`). -/
theorem libcxx_vecPod8_emplace_back_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 8 * vecPod8NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (8 * vecPod8NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (8 * vecPod8NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod8_emplace_back_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod8EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-! ## 5. `reserve(size_t n)` Specifications (`vecPod8ReserveCanonAtom`) -/

/-- Raw 24-byte-header AAPCS64 `AbiSpec` for LLVM 22 8-byte POD
    `std::__1::vector<T>::reserve(size_t n)` (`vecPod8ReserveCanonAtom`, `43` insns,
    `stackNeed := 80 + max newStack deleteStack`).
    Covers both `n ≤ cap` (no-op fast return, zero allocator/memcpy calls) and `cap < n < 2 ^ 61`
    (allocates `8 * n`, copies `8 * len` bytes, updates header, and tail-calls `_ZdlPvm` when
    `oldBuf ≠ 0`). -/
@[expose] def vecPod8ReserveRawSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (len cap n : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8))
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = BitVec.ofNat 64 n ∧
      oldBytes.length = 8 * len ∧
      len ≤ cap ∧ cap < 2 ^ 60 ∧ n < 2 ^ 61 ∧
      (cap = 0 → oldBuf = 0#64) ∧
      (cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 8 * cap ≤ 2 ^ 64)⌝ ∗
    ptsToU64 vecPtr .full oldBuf ∗
    ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (8 * len)) ∗
    ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (8 * cap)) ∗
    ptsTo oldBuf .full oldBytes ∗
    ptsToUninit (oldBuf + BitVec.ofNat 64 (8 * len)) (8 * (cap - len)) ∗
    (if cap = 0 then emp else block oldBuf (8 * cap)) ∗
    allocPre
  post := fun _ _ =>
    let finalCap := Nat.max cap n
    (∃ₛ finalBuf : BitVec 64,
      ⌜(finalCap = 0 → finalBuf = 0#64) ∧
       (finalCap ≠ 0 → finalBuf ≠ 0#64 ∧ finalBuf.toNat + 8 * finalCap ≤ 2 ^ 64) ∧
       (cap < n → finalBuf.toNat + 8 * finalCap < 2 ^ 63) ∧
       (n ≤ cap → finalBuf = oldBuf)⌝ ∗
      ptsToU64 vecPtr .full finalBuf ∗
      ptsToU64 (vecPtr + 8#64) .full (finalBuf + BitVec.ofNat 64 (8 * len)) ∗
      ptsToU64 (vecPtr + 16#64) .full (finalBuf + BitVec.ofNat 64 (8 * finalCap)) ∗
      ptsTo finalBuf .full oldBytes ∗
      ptsToUninit (finalBuf + BitVec.ofNat 64 (8 * len)) (8 * (finalCap - len)) ∗
      (if finalCap = 0 then emp else block finalBuf (8 * finalCap))) ∗
    (if n ≤ cap then allocPre else if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod8ReserveRawSpec

/-- V2 `CallSpec` (2 GPR args, void return) corresponding to `vecPod8ReserveRawSpec`. -/
@[expose] def vecPod8ReserveRawCallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (len cap n : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8))
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (80 + Nat.max newStack deleteStack) .sysv)
    (vecPod8ReserveRawSpec block allocPre allocMid allocPost
      vecPtr len cap n oldBuf oldBytes newStack deleteStack)

/-- High-level `CxxVecAtPtr` AAPCS64 `AbiSpec` for LLVM 22 8-byte POD
    `std::__1::vector<T>::reserve(size_t n)` (`vecPod8ReserveCanonAtom`, `43` insns,
    `stackNeed := 80 + max newStack deleteStack`). -/
@[expose] def vecPod8ReserveSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = BitVec.ofNat 64 n ∧ cap < 2 ^ 60 ∧ n < 2 ^ 61⌝ ∗
    CxxVecAtPtr block 8 elemRep vecPtr cap oldBuf xs ∗
    allocPre
  post := fun _ _ =>
    (∃ₛ finalBuf : BitVec 64,
      ⌜n ≤ cap → finalBuf = oldBuf⌝ ∗
      CxxVecAtPtr block 8 elemRep vecPtr (Nat.max cap n) finalBuf xs) ∗
    (if n ≤ cap then allocPre else if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod8ReserveSpec

/-- V2 `CallSpec` (2 GPR args, void return) corresponding to `vecPod8ReserveSpec`. -/
@[expose] def vecPod8ReserveCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (80 + Nat.max newStack deleteStack) .sysv)
    (vecPod8ReserveSpec elemRep block allocPre allocMid allocPost
      vecPtr cap n oldBuf xs newStack deleteStack)

end -- public section

/-! ## 6. Private V5 Environment, Live-Veneer Lowering, & `MidProg` Proof for `reserve` -/

private def reserveProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := vecPod8Reserve_l2, cc := 0 }

private def reserveSymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr "_Znwm"
  else if s == 1 then pl.symAddr "memcpy"
  else if s == 2 then pl.symAddr "_ZdlPvm"
  else entry

private def reserveStackOf (newStack deleteStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then newStack
  else if s == 1 then 0
  else if s == 2 then deleteStack
  else 80 + Nat.max newStack deleteStack

private theorem reserve_cc0 :
    vecPod8Reserve_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem reserve_cc1 :
    vecPod8Reserve_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem reserve_cc2 :
    vecPod8Reserve_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem reserve_cc3 :
    vecPod8Reserve_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem reserve_cc_eq :
    vecPod8Reserve_cc = aapcs64CallConv 2 0 0 0 false := by decide

private theorem reserve_frame_eq :
    vecPod8Reserve_hints.frameSize = 80 := by decide

private theorem reserve_noTls :
    fnUsesTlsBase vecPod8Reserve_l1 = false := by decide

private theorem reserve_liveOffsets_check :
    vecPod8ReserveCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecPod8Reserve_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x48 || r.offset == 0x60 || r.offset == 0x8c
        else true
      else true) = true := by
  decide

private theorem reserve_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true) :
    VecPod8ReserveLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod8ReserveCanonAtom vecPod8Reserve_hints
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod8ReserveId real.id)
          (vecPod8ThrowLenSymMap throwLenSym)) := by
  unfold isVecPod8ReserveAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := vectorIdMap1 canonVecPod8ReserveId real.id
  let symMap := vecPod8ThrowLenSymMap throwLenSym
  unfold VecPod8ReserveLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp reserve_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : vecPod8Reserve_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hOff : r.offset = 0x48 ∨ r.offset = 0x60 ∨ r.offset = 0x8c := by
    rcases hAll with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hMem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hKind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hKind
  have hOff' : (remapReloc0 idMap symMap r).offset = 0x48 ∨
      (remapReloc0 idMap symMap r).offset = 0x60 ∨
      (remapReloc0 idMap symMap r).offset = 0x8c := by
    simpa [remapReloc0, remapReloc0For] using hOff
  have hVen' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    simpa [pullPlacement0, idMap, vectorIdMap1, vecPod8ReserveCanonAtom,
      canonVecPod8ReserveId, remapReloc0, remapReloc0For] using hVen
  have hRes : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hRes]
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       (r0.offset = 0x48 ∨ r0.offset = 0x60 ∨ r0.offset = 0x8c) ∧
       pl.veneerAt real.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜remapReloc0 idMap symMap r ∈ real.relocs ∧
       ((remapReloc0 idMap symMap r).kind = .call26 ∨
        (remapReloc0 idMap symMap r).kind = .jump26) ∧
       ((remapReloc0 idMap symMap r).offset = 0x48 ∨
        (remapReloc0 idMap symMap r).offset = 0x60 ∨
        (remapReloc0 idMap symMap r).offset = 0x8c) ∧
       pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗
        VeneerLoaded v
          (pl.resolveTarget (remapReloc0 idMap symMap r).target
            (remapReloc0 idMap symMap r).addend))) :=
    Entails.trans (sepForall_elim _ (remapReloc0 idMap symMap r)) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem', hKind', hOff', hVen'⟩))
      (sepImp_mp _ _)))

private def reserveNewV4Spec (allocPre allocMid : SepProp)
    (block : BitVec 64 → Nat → SepProp) (cap n : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun
      | [reqBv] => ⌜cap < n ∧ reqBv = BitVec.ofNat 64 (8 * n)⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat + 8 * n < 2 ^ 63⌝ ∗
        ptsToUninit ptr (8 * n) ∗
        block ptr (8 * n) ∗
        allocMid
      | _ => ⌜False⌝)

private def reserveMemcpyV4Spec (cap n : Nat) (slice : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun
      | [dst, src, len] =>
        ⌜cap < n ∧ slice.length = len.toNat ∧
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

private def reserveDelV4Spec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (cap n : Nat) (oldBuf : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun
      | [p, sz] =>
        ⌜cap < n ∧ cap ≠ 0 ∧ p = oldBuf ∧ sz = BitVec.ofNat 64 (8 * cap) ∧ oldBuf ≠ 0#64⌝ ∗
        ptsToUninit oldBuf (8 * cap) ∗
        block oldBuf (8 * cap) ∗
        allocMid
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [] => allocPost
      | _ => ⌜False⌝)

private def reserveExt (pl : LinkPlacement) (entry : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (cap n : Nat) (slice : List (BitVec 8)) (oldBuf : BitVec 64) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (reserveSymAddr pl entry) vecPod8Reserve_ccTable
  let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1
    (reserveNewV4Spec allocPre allocMid block cap n)
  let e2 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e1 1 2
    (reserveMemcpyV4Spec cap n slice)
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall e2 2 3
    (reserveDelV4Spec allocMid allocPost block cap n oldBuf)

private theorem reserve_raw_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entry : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (len cap n : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8))
    (hOldLen : oldBytes.length = 8 * len)
    (hLenLe : len ≤ cap) (hCapLt : cap < 2 ^ 60) (hNLt : n < 2 ^ 61)
    (hCap0 : cap = 0 → oldBuf = 0#64)
    (hCapNz : cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 8 * cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full oldBuf ∗
      ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (8 * len)) ∗
      ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (8 * cap)) ∗
      ptsTo oldBuf .full oldBytes ∗
      ptsToUninit (oldBuf + BitVec.ofNat 64 (8 * len)) (8 * (cap - len)) ∗
      (if cap = 0 then emp else block oldBuf (8 * cap)) ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased reserveProg
        (reserveExt pl entry allocPre allocMid allocPost block cap n oldBytes oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0
        [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 n)]
        (fun rets =>
          match rets with
          | [] =>
            let finalCap := Nat.max cap n
            (∃ₛ finalBuf : BitVec 64,
              ⌜(finalCap = 0 → finalBuf = 0#64) ∧
               (finalCap ≠ 0 → finalBuf ≠ 0#64 ∧ finalBuf.toNat + 8 * finalCap ≤ 2 ^ 64) ∧
               (cap < n → finalBuf.toNat + 8 * finalCap < 2 ^ 63) ∧
               (n ≤ cap → finalBuf = oldBuf)⌝ ∗
              ptsToU64 vecPtr .full finalBuf ∗
              ptsToU64 (vecPtr + 8#64) .full (finalBuf + BitVec.ofNat 64 (8 * len)) ∗
              ptsToU64 (vecPtr + 16#64) .full (finalBuf + BitVec.ofNat 64 (8 * finalCap)) ∗
              ptsTo finalBuf .full oldBytes ∗
              ptsToUninit (finalBuf + BitVec.ofNat 64 (8 * len)) (8 * (finalCap - len)) ∗
              (if finalCap = 0 then emp else block finalBuf (8 * finalCap))) ∗
            (if n ≤ cap then allocPre else if cap = 0 then allocMid else allocPost)
          | _ => ⌜False⌝) := by
  prog_inline
  intro ab _
  prog_steps_block
  rw [bv64_add_sub_cancel oldBuf (BitVec.ofNat 64 (8 * cap)),
    bv64_sshiftRight_mul8_3 hCapLt]
  have hUle : (BitVec.ofNat 64 n).ule (BitVec.ofNat 64 cap) = decide (n ≤ cap) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
  rw [hUle]
  by_cases hLe : n ≤ cap
  · rw [decide_eq_true hLe]
    simp only [↓reduceIte]
    prog_steps_block
    have hMax : Nat.max cap n = cap := Nat.max_eq_left hLe
    dsimp only
    simp only [hMax, hLe, ↓reduceIte]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ oldBuf))
    have hPure : (cap = 0 → oldBuf = 0#64) ∧
        (cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 8 * cap ≤ 2 ^ 64) ∧
        (cap < n → oldBuf.toNat + 8 * cap < 2 ^ 63) ∧
        (True → oldBuf = oldBuf) :=
      ⟨hCap0, hCapNz, fun h => (by omega : False).elim, fun _ => rfl⟩
    ipm enter
    ipm frame!
  · have hLt : cap < n := by omega
    rw [decide_eq_false hLe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv64_lsr61_eq_zero hNLt]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv64_lsl3_eq_mul8 hNLt, bv64_add_sub_cancel oldBuf (BitVec.ofNat 64 (8 * len))]
    prog_ext_call! => newBuf
    ipm enter as [[pure hNewBnd, hNewUninit, hNewBlk, hAllocMid], hRest]
    rcases hNewBnd with ⟨hNewNe, hNewLt63⟩
    have hLenToNat : (BitVec.ofNat 64 (8 * len)).toNat = 8 * len := by
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hSplitNew : ptsToUninit newBuf (8 * n) =
        (ptsToUninit newBuf (BitVec.ofNat 64 (8 * len)).toNat ∗
         ptsToUninit (newBuf + BitVec.ofNat 64 (8 * len)) (8 * (n - len))) := by
      rw [hLenToNat]
      have h1 := ptsToUninit_add (addr := newBuf) (m := 8 * len)
        (n := 8 * (n - len)) (by omega)
      have hSum : 8 * len + 8 * (n - len) = 8 * n := by omega
      rw [hSum] at h1
      exact h1
    ipm have [hNewPre, hNewSpare] consuming hNewUninit by (Entails.of_eq hSplitNew)
    ipm exit
    have hOldBnd : oldBuf.toNat + 8 * len ≤ 2 ^ 64 := by
      by_cases h0 : cap = 0
      · have hlen0 : len = 0 := by omega
        have hbuf0 := hCap0 h0
        subst hlen0; subst hbuf0; simp
      · obtain ⟨_, hle64⟩ := hCapNz h0
        have : 8 * len ≤ 8 * cap := Nat.mul_le_mul_left 8 hLenLe
        omega
    have hMcPre :
        cap < n ∧ oldBytes.length = (BitVec.ofNat 64 (8 * len)).toNat ∧
        newBuf.toNat + (BitVec.ofNat 64 (8 * len)).toNat ≤ 2 ^ 64 ∧
        oldBuf.toNat + (BitVec.ofNat 64 (8 * len)).toNat ≤ 2 ^ 64 := by
      rw [hLenToNat, hOldLen]
      exact ⟨hLt, rfl, by omega, hOldBnd⟩
    prog_steps_block
    prog_ext_call! => _mcRet
    prog_steps_block
    have hMax : Nat.max cap n = n := Nat.max_eq_right (by omega)
    have hNNe : n ≠ 0 := by omega
    have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
    have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (8 * len))) =
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (8 * len)) := rfl
    have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (8 * n))) =
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (8 * n)) := rfl
    by_cases h0 : cap = 0
    · have hlen0 : len = 0 := by omega
      have hbuf0 := hCap0 h0
      have hOldNil : oldBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0; subst hlen0; subst hbuf0; subst hOldNil
      simp only [beq_self_eq_true, ↓reduceIte]
      prog_steps_block
      change _ ⊢ _
      dsimp only [Val.encodeLE, Val.as64]
      rw [hB0Eq, hE0Eq, hC0Eq]
      simp only [hMax, hLe, hNNe, Nat.mul_zero, BitVec.add_zero, ptsTo_nil, ↓reduceIte]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newBuf))
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨fun h => h.elim, fun _ => ⟨hNewNe, by omega⟩, fun _ => hNewLt63,
          fun h => h.elim⟩ Entails.rfl))
      ipm enter
      ipm frame!
    · obtain ⟨hOldNe, hOldLe64⟩ := hCapNz h0
      have hBeqFalse : (oldBuf == 0#64) = false := beq_false_of_ne hOldNe
      rw [hBeqFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      simp only [h0, ↓reduceIte]
      have hMergeOldEq :
          (ptsToUninit oldBuf (8 * len) ∗
            ptsToUninit (oldBuf + BitVec.ofNat 64 (8 * len)) (8 * (cap - len))) =
          ptsToUninit oldBuf (8 * cap) := by
        have h1 := ptsToUninit_add (addr := oldBuf) (m := 8 * len)
          (n := 8 * (cap - len)) (by omega)
        have hSum : 8 * len + 8 * (cap - len) = 8 * cap := by omega
        rw [hSum] at h1
        exact h1.symm
      ipm enter
      ipm update hOldPreU by stackFrame_ptsTo_to_uninit_len (addr := oldBuf) hOldLen
      ipm exit
      sep_rw [hMergeOldEq]
      prog_ext_call! => _
      change _ ⊢ _
      dsimp only [Val.encodeLE, Val.as64]
      rw [hB0Eq, hE0Eq, hC0Eq]
      simp only [hMax, hLe, hNNe, ↓reduceIte]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newBuf))
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨fun h => h.elim, fun _ => ⟨hNewNe, by omega⟩, fun _ => hNewLt63,
          fun h => h.elim⟩ Entails.rfl))
      ipm enter
      ipm frame!

private theorem reserveExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (cap n : Nat) (slice : List (BitVec 8)) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat)
    (hnew : cap < n → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * n) newStack))
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full slice))
    (hdel : cap < n → cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    Arm64ExtSound onExit ctx
      (reserveExt pl entry allocPre allocMid allocPost block cap n slice oldBuf)
      (reserveStackOf newStack deleteStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (reserveSymAddr pl entry) vecPod8Reserve_ccTable)
      (reserveStackOf newStack deleteStack) .sysv :=
    arm64ExtSound_empty (reserveSymAddr pl entry) vecPod8Reserve_ccTable
      (reserveStackOf newStack deleteStack)
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (reserveNewV4Spec allocPre allocMid block cap n)) := by
    by_cases hLt : cap < n
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hnew hLt)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, reserveNewV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, vecPod8NewSpec]
        exact pure_sepConj_elim_left fun ⟨_, h1⟩ => pure_sepConj_intro_left h1 Entails.rfl
      · intro _ rb' _
        dsimp only [V4CallSpec.toCallSpec, reserveNewV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod8NewSpec]
        exact Entails.rfl
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, reserveNewV4Spec, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hlt', _⟩
      exact (hLt hlt').elim
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := reserveNewV4Spec allocPre allocMid block cap n)
    reserve_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  have hMcFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (reserveMemcpyV4Spec cap n slice)) := by
    by_cases hLt : cap < n
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hmemcpy hLt)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, reserveMemcpyV4Spec, mkV4GprSpec, CallSig.c,
          CallSig.readArgs, RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
        exact pure_sepConj_elim_left fun ⟨_, h1, h2, h3⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl
      · intro rb rb' _
        dsimp only [V4CallSpec.toCallSpec, reserveMemcpyV4Spec, mkV4GprSpec, CallSig.c,
          CallSig.readArgs, CallSig.readRets, RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
        exact Entails.rfl
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, reserveMemcpyV4Spec, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 3 = [RegLoc.x 0, RegLoc.x 1, RegLoc.x 2] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hlt', _, _, _⟩
      exact (hLt hlt').elim
  have h2 := arm64ExtSound_withCall h1 (sym := 1) (ccId := 2)
    (spec := reserveMemcpyV4Spec cap n slice)
    reserve_cc2
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega))
    hMcFn
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (reserveDelV4Spec allocMid allocPost block cap n oldBuf)) := by
    by_cases hCond : cap < n ∧ cap ≠ 0
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hdel hCond.1 hCond.2)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, reserveDelV4Spec, mkV4GprSpec, CallSig.c,
          CallSig.readArgs, RegLoc.read, List.map, matchGprList, vecPod8DeleteSpec]
        exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, h3⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, reserveDelV4Spec, mkV4GprSpec, CallSig.c,
          CallSig.readArgs, CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod8DeleteSpec]
        exact Entails.rfl
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, reserveDelV4Spec, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hlt', hne', _, _, _⟩
      exact (hCond ⟨hlt', hne'⟩).elim
  exact arm64ExtSound_withCall h2 (sym := 2) (ccId := 3)
    (spec := reserveDelV4Spec allocMid allocPost block cap n oldBuf)
    reserve_cc3
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 deleteStack .sysv (by omega) (by omega))
    hDelFn

private theorem reserve_pull_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod8ReserveId realId)
      (vecPod8ThrowLenSymMap throwLenSym)).atomAddr
      vecPod8ReserveCanonAtom.id = pl.atomAddr realId := by
  simp [pullPlacement0, vectorIdMap1, vecPod8ReserveCanonAtom, canonVecPod8ReserveId]

private theorem reserve_pull_symAddr_std (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym : String) (sym : String) (h1 : sym ≠ vecPod8ThrowLengthErrorSym) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod8ReserveId realId)
      (vecPod8ThrowLenSymMap throwLenSym)).symAddr sym =
      pl.symAddr sym := by
  simp [pullPlacement0, vecPod8ThrowLenSymMap, h1]

private theorem reserve_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {throwLenSym : String}
    (envCtx : Arm64EnvCtx) (newStack deleteStack : Nat)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8ReserveLiveVeneersLoaded real pl)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      vecPod8Reserve_ccTable.lookup cId = some c →
      callConvToCallSig? c (reserveStackOf newStack deleteStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (reserveSymAddr pl (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 2 0 0 0 false) (80 + Nat.max newStack deleteStack) .sysv
      vecPod8Reserve_l2 := by
  let idMap := vectorIdMap1 canonVecPod8ReserveId real.id
  let symMap := vecPod8ThrowLenSymMap throwLenSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded vecPod8ReserveCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod8Reserve_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecPod8ReserveCanonAtom
      vecPod8Reserve_hints pl' :=
    Entails.trans hVenLive (reserve_pull_liveVeneers hMatch)
  let stackOf := reserveStackOf newStack deleteStack
  have hStackLe : ∀ d ∈ vecPod8Reserve_hints.callees,
      stackOf d.sym ≤ Nat.max newStack deleteStack := by
    intro d hd
    simp only [vecPod8Reserve_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_max_right _ _
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    vecPod8ReserveCanonAtom pl' ctx
    vecPod8Reserve_ccTable vecPod8Reserve_cc
    vecPod8Reserve_hints vecPod8Reserve_l1 envCtx
    (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) reserve_noTls hCode' hVen'
    vecPod8Reserve_atom_ok hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [vecPod8Reserve_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl.symAddr "_Znwm"
          rw [BitVec.add_zero]
          exact reserve_pull_symAddr_std pl real.id throwLenSym "_Znwm" (by decide)
        simpa [reserveSymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by
          change pl'.symAddr "memcpy" + 0#64 = pl.symAddr "memcpy"
          rw [BitVec.add_zero]
          exact reserve_pull_symAddr_std pl real.id throwLenSym "memcpy" (by decide)
        simpa [reserveSymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = pl.symAddr "_ZdlPvm" := by
          change pl'.symAddr "_ZdlPvm" + 0#64 = pl.symAddr "_ZdlPvm"
          rw [BitVec.add_zero]
          exact reserve_pull_symAddr_std pl real.id throwLenSym "_ZdlPvm" (by decide)
        simpa [reserveSymAddr, hSym] using hSpec)
  have hLo2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := vecPod8Reserve_l2)
    (fnLo := vecPod8Reserve_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecPod8Reserve_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1).forget
  have hEntryEq : pl'.atomAddr vecPod8ReserveCanonAtom.id = pl.atomAddr real.id :=
    reserve_pull_atomAddr pl real.id throwLenSym
  simpa only [hEntryEq, reserve_cc_eq, reserve_frame_eq] using hLo2

/-! ## 7. Public `reserve` Theorems (Raw, `CxxVecAtPtr`, & `CxxAbiIface`) -/

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` (raw 24-byte header) for any LLVM 22 8-byte POD
    `std::__1::vector<T>::reserve(size_t)` matching `vecPod8ReserveCanonAtom`, requiring only
    live-site veneers (`0x48`, `0x60`, `0x8c`). -/
theorem libcxx_vecPod8_reserve_raw_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (len cap n : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8ReserveLiveVeneersLoaded real pl)
    (hnew : cap < n → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * n) newStack))
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap < n → cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8ReserveRawCallSpec block allocPre allocMid allocPost
        vecPtr len cap n oldBuf oldBytes newStack deleteStack) := by
  let entry := pl.atomAddr real.id
  let ext := reserveExt pl entry allocPre allocMid allocPost block cap n oldBytes oldBuf
  let stackOf := reserveStackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    reserveExt_sound allocPre allocMid allocPost block cap n oldBytes oldBuf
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
        (aapcs64CallConv 2 0 0 0 false) (stackOf 3) .sysv vecPod8Reserve_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact reserve_lower_liveVeneers envCtx newStack deleteStack hMatch hCode hVenLive hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 2) (nRets := 0)
    (sn := 80 + Nat.max newStack deleteStack)
    (fn := vecPod8Reserve_l2)
    (spec := vecPod8ReserveRawCallSpec block allocPre allocMid allocPost
      vecPtr len cap n oldBuf oldBytes newStack deleteStack)
    hExt reserve_cc0 rfl (by simp [stackOf, reserveStackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecPod8ReserveRawCallSpec,
    CallSpec.ofAbiSpec, vecPod8ReserveRawSpec]
  refine matchGprList_elim 2 args _
    (fun a => wpProgCall arm64V4Arch .erased reserveProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 2 a fun _ => matchGprList 0 rets fun _ =>
        let finalCap := Nat.max cap n
        (∃ₛ finalBuf : BitVec 64,
          ⌜(finalCap = 0 → finalBuf = 0#64) ∧
           (finalCap ≠ 0 → finalBuf ≠ 0#64 ∧ finalBuf.toNat + 8 * finalCap ≤ 2 ^ 64) ∧
           (cap < n → finalBuf.toNat + 8 * finalCap < 2 ^ 63) ∧
           (n ≤ cap → finalBuf = oldBuf)⌝ ∗
          ptsToU64 vecPtr .full finalBuf ∗
          ptsToU64 (vecPtr + 8#64) .full (finalBuf + BitVec.ofNat 64 (8 * len)) ∗
          ptsToU64 (vecPtr + 16#64) .full (finalBuf + BitVec.ofNat 64 (8 * finalCap)) ∗
          ptsTo finalBuf .full oldBytes ∗
          ptsToUninit (finalBuf + BitVec.ofNat 64 (8 * len)) (8 * (finalCap - len)) ∗
          (if finalCap = 0 then emp else block finalBuf (8 * finalCap))) ∗
        (if n ≤ cap then allocPre else if cap = 0 then allocMid else allocPost)))
    fun vals hVals => ?_
  rcases vals with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try simp at hVals
  dsimp only [matchGprList, CallSig.c]
  rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
  dsimp only [CallSig.regsOfVals, RegLoc.write, writeGpr8, AbiVal.as64, List.map]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hOldLen, hLenLe, hCapLt, hNLt, hCap0, hCapNz⟩ => ?_
  subst x0; subst x1
  dsimp only [matchGprList]
  have hPostEq : ∀ P : SepProp, (fun rets => matchGprList 0 rets fun _ => P) =
      (fun rets => match rets with | [] => P | _ => ⌜False⌝) := fun P =>
    funext fun r => by cases r <;> rfl
  rw [hPostEq]
  exact reserve_raw_wp block allocPre allocMid allocPost vecPtr len cap n oldBuf oldBytes
    hOldLen hLenLe hCapLt hNLt hCap0 hCapNz

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` (raw 24-byte header) for any LLVM 22 8-byte POD
    `std::__1::vector<T>::reserve(size_t)` matching `vecPod8ReserveCanonAtom`, requiring only
    live-site veneers (`0x48`, `0x60`, `0x8c`). -/
theorem libcxx_vecPod8_reserve_raw_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (len cap n : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8ReserveLiveVeneersLoaded real pl)
    (hnew : cap < n → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * n) newStack))
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap < n → cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8ReserveRawSpec block allocPre allocMid allocPost
        vecPtr len cap n oldBuf oldBytes newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 2) (nRets := 0) (sn := 80 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod8_reserve_raw_liveVeneers_fnSpecAt block allocPre allocMid allocPost
      vecPtr len cap n oldBuf oldBytes newStack deleteStack
      hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod8_reserve_raw_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod8_reserve_raw_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (len cap n : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : cap < n → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * n) newStack))
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap < n → cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8ReserveRawCallSpec block allocPre allocMid allocPost
        vecPtr len cap n oldBuf oldBytes newStack deleteStack) :=
  libcxx_vecPod8_reserve_raw_liveVeneers_fnSpecAt block allocPre allocMid allocPost
    vecPtr len cap n oldBuf oldBytes newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod8ReserveLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod8_reserve_raw_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod8_reserve_raw_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (len cap n : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8))
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : cap < n → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * n) newStack))
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap < n → cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8ReserveRawSpec block allocPre allocMid allocPost
        vecPtr len cap n oldBuf oldBytes newStack deleteStack) :=
  libcxx_vecPod8_reserve_raw_liveVeneers_abi_ok block allocPre allocMid allocPost
    vecPtr len cap n oldBuf oldBytes newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod8ReserveLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` over `CxxVecAtPtr` for any LLVM 22 8-byte POD
    `std::__1::vector<T>::reserve(size_t)` matching `vecPod8ReserveCanonAtom`, requiring only
    live-site veneers (`0x48`, `0x60`, `0x8c`). -/
theorem libcxx_vecPod8_reserve_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8ReserveLiveVeneersLoaded real pl)
    (hnew : cap < n → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * n) newStack))
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap < n → cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8ReserveSpec elemRep block allocPre allocMid allocPost
        vecPtr cap n oldBuf xs newStack deleteStack) := by
  have hRaw := libcxx_vecPod8_reserve_raw_liveVeneers_abi_ok
    block allocPre allocMid allocPost vecPtr xs.length cap n oldBuf (xs.flatMap elemBytes)
    newStack deleteStack hMatch hCode hVenLive hnew hmemcpy hdel
  have hFrame := AbiCallOk.frame
    (⌜(vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64) ∧
      xs.length ≤ cap ∧
      (cap = 0 → xs = []) ∧
      (cap ≠ 0 → oldBuf.toNat + 8 * cap < 2 ^ 63)⌝) hRaw
  refine AbiCallOk.conseq
    (spec := (vecPod8ReserveRawSpec block allocPre allocMid allocPost
      vecPtr xs.length cap n oldBuf (xs.flatMap elemBytes) newStack deleteStack).frame
      ⌜(vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64) ∧
        xs.length ≤ cap ∧
        (cap = 0 → xs = []) ∧
        (cap ≠ 0 → oldBuf.toNat + 8 * cap < 2 ^ 63)⌝)
    (spec' := vecPod8ReserveSpec elemRep block allocPre allocMid allocPost
      vecPtr cap n oldBuf xs newStack deleteStack)
    (Nat.le_refl _) ?_ ?_ hFrame
  · intro rb
    dsimp only [vecPod8ReserveSpec, AbiSpec.frame, vecPod8ReserveRawSpec]
    unfold CxxVecAtPtr CxxVecBufOwn
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hCapLt, hNLt⟩ => ?_
    by_cases h0 : cap = 0
    · subst h0
      simp only [↓reduceIte]
      ipm enter as [[pure hVec, hB, hE, hC, pure hBuf0], hAlloc]
      rcases hBuf0 with ⟨hxs0, hbuf0⟩
      subst hxs0; subst hbuf0
      ipm exit
      simp only [List.length_nil, List.flatMap_nil, Nat.mul_zero, Nat.sub_self,
        BitVec.add_zero, ptsTo_nil, ptsToUninit_zero]
      refine pure_sepConj_intro_right
        ⟨hVec, Nat.le_refl 0, fun _ => trivial, fun h => (h rfl).elim⟩
        (pure_sepConj_intro_left
          ⟨hx0, hx1, trivial, Nat.le_refl 0, hCapLt, hNLt, fun _ => trivial,
            fun h => (h rfl).elim⟩ ?_)
      ipm enter
      ipm frame!
    · simp only [h0, ↓reduceIte]
      ipm enter as [[pure hVec, hB, hE, hC, [pure hBufNz, hElems, hSpare, hBlk]], hAlloc]
      rcases hBufNz with ⟨hLenLe, hOldNe, hOldLt63⟩
      have hTo : CxxElemsAt 8 elemRep oldBuf xs ⊢ ptsTo oldBuf .full (xs.flatMap elemBytes) :=
        cxxElemsAt_pod8_to_ptsTo hElemLen hElemTo oldBuf xs (by
          have : 8 * xs.length ≤ 8 * cap := Nat.mul_le_mul_left 8 hLenLe
          omega)
      ipm have hPts consuming hElems by hTo
      ipm exit
      refine pure_sepConj_intro_right
        ⟨hVec, hLenLe, fun h => h.elim, fun _ => hOldLt63⟩
        (pure_sepConj_intro_left
          ⟨hx0, hx1, flatMap_length_pod8 hElemLen xs, hLenLe, hCapLt, hNLt,
            fun h => h.elim, fun _ => ⟨hOldNe, by omega⟩⟩ ?_)
      ipm enter
      ipm frame!
  · intro rb rb'
    dsimp only [vecPod8ReserveSpec, AbiSpec.frame, vecPod8ReserveRawSpec]
    ipm enter as [[[exists finalBuf, [pure hFinBnd, hB, hE, hC, hPts, hSpare, hBlk]], hAlloc], pure hMeta]
    rcases hMeta with ⟨hVec, hLenLe, hCap0Xs, hCapNzLt63⟩
    rcases hFinBnd with ⟨hFin0, hFinNz, hFinGrowLt63, hFinKeep⟩
    by_cases hFinCap0 : Nat.max cap n = 0
    · have hCap0 : cap = 0 := by
        simp only [Nat.max_def] at hFinCap0
        split at hFinCap0 <;> omega
      have hXs0 : xs = [] := hCap0Xs hCap0
      have hBuf0 : finalBuf = 0#64 := hFin0 hFinCap0
      rw [hBuf0] at hFinKeep
      ipm exit
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ finalBuf))
      unfold CxxVecAtPtr CxxVecBufOwn
      simp only [hFinCap0, ↓reduceIte]
      rw [hXs0, hBuf0]
      simp only [List.length_nil, List.flatMap_nil, Nat.mul_zero, Nat.sub_self,
        BitVec.add_zero, ptsTo_nil, ptsToUninit_zero]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hFinKeep
        (pure_sepConj_intro_left hVec (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_right ⟨trivial, trivial⟩ Entails.rfl))))))
      ipm enter
      ipm frame!
    · have hFinLt63 : finalBuf.toNat + 8 * Nat.max cap n < 2 ^ 63 := by
        by_cases hLe : n ≤ cap
        · have hMax : Nat.max cap n = cap := Nat.max_eq_left hLe
          have hEq : finalBuf = oldBuf := hFinKeep hLe
          have hCapNe : cap ≠ 0 := by omega
          rw [hMax, hEq]
          exact hCapNzLt63 hCapNe
        · exact hFinGrowLt63 (by omega)
      have hFinNe : finalBuf ≠ 0#64 := (hFinNz hFinCap0).1
      have hLenLeFin : xs.length ≤ Nat.max cap n := Nat.le_trans hLenLe (Nat.le_max_left cap n)
      have hFrom : ptsTo finalBuf .full (xs.flatMap elemBytes) ⊢
          CxxElemsAt 8 elemRep finalBuf xs :=
        ptsTo_to_cxxElemsAt_pod8 hElemLen hElemFrom finalBuf xs (by
          have : 8 * xs.length ≤ 8 * Nat.max cap n := Nat.mul_le_mul_left 8 hLenLeFin
          omega)
      ipm have hElems consuming hPts by hFrom
      ipm exit
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ finalBuf))
      unfold CxxVecAtPtr CxxVecBufOwn
      simp only [hFinCap0, ↓reduceIte]
      have hBufPure : xs.length ≤ Nat.max cap n ∧ finalBuf ≠ 0#64 ∧
          finalBuf.toNat + 8 * Nat.max cap n < 2 ^ 63 :=
        ⟨hLenLeFin, hFinNe, hFinLt63⟩
      ipm enter
      ipm frame!

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` over `CxxVecAtPtr` for any LLVM 22 8-byte POD
    `std::__1::vector<T>::reserve(size_t)` matching `vecPod8ReserveCanonAtom`, requiring only
    live-site veneers (`0x48`, `0x60`, `0x8c`). -/
theorem libcxx_vecPod8_reserve_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8ReserveLiveVeneersLoaded real pl)
    (hnew : cap < n → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * n) newStack))
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap < n → cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8ReserveCallSpec elemRep block allocPre allocMid allocPost
        vecPtr cap n oldBuf xs newStack deleteStack) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec
    (CallSig.c 2 0 (80 + Nat.max newStack deleteStack) .sysv)
    (libcxx_vecPod8_reserve_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo hElemFrom
      block allocPre allocMid allocPost vecPtr cap n oldBuf xs newStack deleteStack
      hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod8_reserve_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod8_reserve_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : cap < n → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * n) newStack))
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap < n → cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8ReserveCallSpec elemRep block allocPre allocMid allocPost
        vecPtr cap n oldBuf xs newStack deleteStack) :=
  libcxx_vecPod8_reserve_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost vecPtr cap n oldBuf xs newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod8ReserveLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod8_reserve_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod8_reserve_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : cap < n → AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod8NewSpec allocPre allocMid block (8 * n) newStack))
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap < n → cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod8DeleteSpec allocMid allocPost block oldBuf (8 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8ReserveSpec elemRep block allocPre allocMid allocPost
        vecPtr cap n oldBuf xs newStack deleteStack) :=
  libcxx_vecPod8_reserve_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost vecPtr cap n oldBuf xs newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod8ReserveLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Budgeted `CxxAbiIface` specialization of `vecPod8ReserveSpec`. -/
@[expose] def vecPod8ReserveCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  let reqBytes := 8 * n
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  vecPod8ReserveSpec elemRep cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (8 * cap)) slotsMid)
    vecPtr cap n oldBuf xs cxx.newStackNeed cxx.deleteStackNeed

/-- V2 `CallSpec` corresponding to `vecPod8ReserveCxxAbiSpec`. -/
@[expose] def vecPod8ReserveCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecPod8ReserveCxxAbiSpec cxx elemRep vecPtr cap n oldBuf xs physAvail slotsAvail)

/-- `CxxAbiIface` specialization of `libcxx_vecPod8_reserve_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod8_reserve_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (physAvail slotsAvail : Nat)
    (hMax : cap < n → 8 * n ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : cap < n → Mallocng.Pure.mallocPhysCost (8 * n) ≤ physAvail)
    (hSlots : cap < n → Mallocng.Pure.mallocSlotsCost (8 * n) ≤ slotsAvail)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8ReserveLiveVeneersLoaded real pl)
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8ReserveCxxAbiCallSpec cxx elemRep vecPtr cap n oldBuf xs physAvail slotsAvail) := by
  let reqBytes := 8 * n
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  exact libcxx_vecPod8_reserve_liveVeneers_fnSpecAt elemRep elemBytes
    hElemLen hElemTo hElemFrom cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (8 * cap)) slotsMid)
    vecPtr cap n oldBuf xs cxx.newStackNeed cxx.deleteStackNeed
    hMatch hCode hVenLive
    (fun hLt => cxxAbi_vecPod8New_ok cxx hCxx reqBytes physAvail slotsAvail
      (by dsimp only [reqBytes]; omega) (hMax hLt) (hPhys hLt) (hSlots hLt))
    hmemcpy
    (fun _ _ => cxxAbi_vecPod8Delete_ok cxx hCxx oldBuf (8 * cap) physMid slotsMid)

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` wrapper for `vecPod8ReserveCanonAtom`. -/
theorem libcxx_vecPod8_reserve_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (physAvail slotsAvail : Nat)
    (hMax : cap < n → 8 * n ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : cap < n → Mallocng.Pure.mallocPhysCost (8 * n) ≤ physAvail)
    (hSlots : cap < n → Mallocng.Pure.mallocSlotsCost (8 * n) ≤ slotsAvail)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod8ReserveCxxAbiCallSpec cxx elemRep vecPtr cap n oldBuf xs physAvail slotsAvail) :=
  libcxx_vecPod8_reserve_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom vecPtr cap n oldBuf xs physAvail slotsAvail
    hMax hPhys hSlots hMatch hCode
    (Entails.trans hVen vecPod8ReserveLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod8ReserveCanonAtom` (live-only veneers). -/
theorem libcxx_vecPod8_reserve_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (physAvail slotsAvail : Nat)
    (hMax : cap < n → 8 * n ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : cap < n → Mallocng.Pure.mallocPhysCost (8 * n) ≤ physAvail)
    (hSlots : cap < n → Mallocng.Pure.mallocSlotsCost (8 * n) ≤ slotsAvail)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod8ReserveLiveVeneersLoaded real pl)
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8ReserveCxxAbiSpec cxx elemRep vecPtr cap n oldBuf xs physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 2) (nRets := 0)
    (sn := 80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod8_reserve_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
      hElemLen hElemTo hElemFrom vecPtr cap n oldBuf xs physAvail slotsAvail
      hMax hPhys hSlots hMatch hCode hVenLive hmemcpy)

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod8ReserveCanonAtom` (`AtomVeneersLoaded`). -/
theorem libcxx_vecPod8_reserve_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 8)
    (hElemTo : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 8 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (vecPtr : BitVec 64) (cap n : Nat) (oldBuf : BitVec 64) (xs : List α)
    (physAvail slotsAvail : Nat)
    (hMax : cap < n → 8 * n ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : cap < n → Mallocng.Pure.mallocPhysCost (8 * n) ≤ physAvail)
    (hSlots : cap < n → Mallocng.Pure.mallocSlotsCost (8 * n) ≤ slotsAvail)
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : cap < n → AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod8ReserveCxxAbiSpec cxx elemRep vecPtr cap n oldBuf xs physAvail slotsAvail) :=
  libcxx_vecPod8_reserve_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom vecPtr cap n oldBuf xs physAvail slotsAvail
    hMax hPhys hSlots hMatch hCode
    (Entails.trans hVen vecPod8ReserveLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

end -- public section

end VerifiedLibraries.Libcxx.Vector
