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
import VerifiedLibraries.Libcxx.Generated.VecPod4EmplaceBackDecomp
import VerifiedLibraries.Libcxx.Generated.VecPod4ZeroEmplaceBackDecomp

/-!
# LLVM 22 `libc++` 4-Byte POD `std::__1::vector<T>` Growth Proofs

Placement-generic **ProofLib V5 Tier 0 (`MidProg`)** machine-code proofs for arbitrary 4-byte
trivially-copyable POD element types `α`, exporting both raw 24-byte header contracts and
`CxxVecAtPtr` / `CxxAbiIface` specializations (under both exact symbol-remapped and
dead-reloc-agnostic matchers):

1. **`vecPod4EmplaceBackCanonAtom`** (`216` B / `54` insns, `isVecPod4EmplaceBackAtom` /
   `isVecPod4EmplaceBackDeadAgnosticAtom`):
   `-fno-exceptions` `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda (identical
   machine code for both value and const-ref 4-byte POD arguments) taking a 24-byte capture
   closure `{ T** __end_slot; const T* __arg; vector<T>* __this; }` in `x0`.
   Supports live-only veneers (`0x70`, `0x94`, `0xac`; dead throw sites `0xd0`, `0xd4`
   unconstrained), `AtomVeneersLoaded`, raw 24-byte headers, `CxxVecAtPtr`, and `CxxAbiIface`.
2. **`vecPod4ZeroEmplaceBackCanonAtom`** (`208` B / `52` insns, `isVecPod4ZeroEmplaceBackAtom` /
   `isVecPod4ZeroEmplaceBackDeadAgnosticAtom`):
   `-fno-exceptions` `std::__1::vector<T>::emplace_back()` 0-arg zero-initializing slow-path
   growth lambda taking a 16-byte capture closure `{ T** __end_slot; vector<T>* __this; }` in
   `x0` and zero-initializing the newly appended 4-byte slot (`[0#8, 0#8, 0#8, 0#8]`).
   Supports live-only veneers (`0x6c`, `0x8c`, `0xa4`; dead throw sites `0xc8`, `0xcc`
   unconstrained), `AtomVeneersLoaded`, raw 24-byte headers, `CxxVecAtPtr`, and `CxxAbiIface`.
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
open VerifiedLibraries.Libcxx.Generated.VecPod4EmplaceBackDecomp
open VerifiedLibraries.Libcxx.Generated.VecPod4ZeroEmplaceBackDecomp

/-! ## 1. Growth Capacity, Flat-POD4 Element Representation, & Live Veneers -/

public section

/-- New element capacity chosen by LLVM 22 `libc++` 4-byte POD `std::vector<T>::emplace_back`
    slow-path growth (`max (2 * cap) (len + 1)`). -/
@[expose] def vecPod4NewCap (cap len : Nat) : Nat :=
  Nat.max (2 * cap) (len + 1)

/-- Canonical 4-byte flat-POD element representation backed by `elemBytes : α → List (BitVec 8)`. -/
@[expose] def pod4ElemRep {α : Type} (elemBytes : α → List (BitVec 8))
    (p : BitVec 64) (a : α) : SepProp :=
  ptsTo p .full (elemBytes a)

theorem flatMap_length_pod4 {α : Type} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 4) (xs : List α) :
    (xs.flatMap elemBytes).length = 4 * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.length_append, hLen x, ih, List.length_cons]
      omega

/-- Collapse a 4-byte POD `CxxElemsAt 4 elemRep` array into a single contiguous `ptsTo` slice. -/
theorem cxxElemsAt_pod4_to_ptsTo {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 4)
    (hTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (ptr : BitVec 64) (xs : List α) (hbnd : ptr.toNat + 4 * xs.length ≤ 2 ^ 64) :
    CxxElemsAt 4 elemRep ptr xs ⊢ ptsTo ptr .full (xs.flatMap elemBytes) := by
  induction xs generalizing ptr with
  | nil =>
      simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]
      exact Entails.rfl
  | cons x rest ih =>
      simp only [List.length_cons] at hbnd
      simp only [CxxElemsAt, List.flatMap_cons]
      have hRest : CxxElemsAt 4 elemRep (ptr + BitVec.ofNat 64 4) rest ⊢
          ptsTo (ptr + BitVec.ofNat 64 4) .full (rest.flatMap elemBytes) := by
        cases rest with
        | nil => simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]; exact Entails.rfl
        | cons y ys =>
            refine ih (ptr + BitVec.ofNat 64 4) ?_
            simp only [List.length_cons] at hbnd ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 4 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            omega
      refine Entails.trans (sepConj_mono (hTo ptr x (by omega)) hRest) ?_
      have hApp := ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := elemBytes x) (bs2 := rest.flatMap elemBytes)
        (by rw [hLen x, flatMap_length_pod4 hLen]; omega)
      rw [hLen x] at hApp
      exact Entails.of_eq hApp.symm

/-- Expand a contiguous `ptsTo` byte slice into a 4-byte POD `CxxElemsAt 4 elemRep` array. -/
theorem ptsTo_to_cxxElemsAt_pod4 {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 4)
    (hFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (ptr : BitVec 64) (xs : List α) (hbnd : ptr.toNat + 4 * xs.length ≤ 2 ^ 64) :
    ptsTo ptr .full (xs.flatMap elemBytes) ⊢ CxxElemsAt 4 elemRep ptr xs := by
  induction xs generalizing ptr with
  | nil =>
      simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]
      exact Entails.rfl
  | cons x rest ih =>
      simp only [List.length_cons] at hbnd
      simp only [CxxElemsAt, List.flatMap_cons]
      have hApp := ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := elemBytes x) (bs2 := rest.flatMap elemBytes)
        (by rw [hLen x, flatMap_length_pod4 hLen]; omega)
      rw [hLen x] at hApp
      have hRest : ptsTo (ptr + BitVec.ofNat 64 4) .full (rest.flatMap elemBytes) ⊢
          CxxElemsAt 4 elemRep (ptr + BitVec.ofNat 64 4) rest := by
        cases rest with
        | nil => simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]; exact Entails.rfl
        | cons y ys =>
            refine ih (ptr + BitVec.ofNat 64 4) ?_
            simp only [List.length_cons] at hbnd ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 4 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            omega
      exact Entails.trans (Entails.of_eq hApp)
        (sepConj_mono (hFrom ptr x (by omega)) hRest)

/-- Persistent bundle asserting that any linker range-extension veneers at the live call sites
    (`0x70` `_Znwm`, `0x94` `memcpy`, `0xac` `_ZdlPvm`) of a `vecPod4EmplaceBack` atom `real`
    are 4-byte aligned and loaded in executable memory. Dead throw sites (`0xd0`, `0xd4`) are
    unconstrained. -/
@[expose] def VecPod4EmplaceBackLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x70 ∨ r.offset = 0x94 ∨ r.offset = 0xac) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecPod4EmplaceBackLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecPod4EmplaceBackLiveVeneersLoaded real pl) := by
  unfold VecPod4EmplaceBackLiveVeneersLoaded
  infer_instance

/-- Discharge `VecPod4EmplaceBackLiveVeneersLoaded` from `veneerAt = none` at the 3 live sites
    (`0x70`, `0x94`, `0xac`), leaving dead throw offsets (`0xd0`, `0xd4`) unconstrained. -/
theorem vecPod4EmplaceBackLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h70 : pl.veneerAt real.id 0x70 = none)
    (h94 : pl.veneerAt real.id 0x94 = none)
    (hac : pl.veneerAt real.id 0xac = none) :
    emp ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl := by
  unfold VecPod4EmplaceBackLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h | h
  · rw [h, h70] at hVen; cases hVen
  · rw [h, h94] at hVen; cases hVen
  · rw [h, hac] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `VecPod4EmplaceBackLiveVeneersLoaded real pl`. -/
theorem vecPod4EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl := by
  unfold AtomVeneersLoaded VecPod4EmplaceBackLiveVeneersLoaded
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

/-- Persistent bundle asserting that any linker range-extension veneers at the live call sites
    (`0x6c` `_Znwm`, `0x8c` `memcpy`, `0xa4` `_ZdlPvm`) of a `vecPod4ZeroEmplaceBack` atom `real`
    are 4-byte aligned and loaded in executable memory. Dead throw sites (`0xc8`, `0xcc`) are
    unconstrained. -/
@[expose] def VecPod4ZeroEmplaceBackLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x6c ∨ r.offset = 0x8c ∨ r.offset = 0xa4) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecPod4ZeroEmplaceBackLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl) := by
  unfold VecPod4ZeroEmplaceBackLiveVeneersLoaded
  infer_instance

/-- Discharge `VecPod4ZeroEmplaceBackLiveVeneersLoaded` from `veneerAt = none` at the 3 live sites
    (`0x6c`, `0x8c`, `0xa4`), leaving dead throw offsets (`0xc8`, `0xcc`) unconstrained. -/
theorem vecPod4ZeroEmplaceBackLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h6c : pl.veneerAt real.id 0x6c = none)
    (h8c : pl.veneerAt real.id 0x8c = none)
    (ha4 : pl.veneerAt real.id 0xa4 = none) :
    emp ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl := by
  unfold VecPod4ZeroEmplaceBackLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h | h
  · rw [h, h6c] at hVen; cases hVen
  · rw [h, h8c] at hVen; cases hVen
  · rw [h, ha4] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl`. -/
theorem vecPod4ZeroEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl := by
  unfold AtomVeneersLoaded VecPod4ZeroEmplaceBackLiveVeneersLoaded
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

/-! ## 2. Parametric Allocator & 1-Arg `emplace_back` Specifications -/

/-- Abstract allocator `_Znwm(reqBytes)` contract parameterized over arbitrary allocator states
    `(allocPre, allocMid)` and ownership predicate `block`. -/
@[expose] def vecPod4NewSpec (allocPre allocMid : SepProp)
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

#derive_abi_frames vecPod4NewSpec

/-- Abstract allocator `_ZdlPvm(oldBuf, oldBytes)` contract parameterized over arbitrary allocator
    states `(allocMid, allocPost)` and ownership predicate `block`. -/
@[expose] def vecPod4DeleteSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64)
    (oldBytes deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = oldBuf ∧ rb.x1 = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
    ptsToUninit oldBuf oldBytes ∗
    block oldBuf oldBytes ∗
    allocMid
  post := fun _ _ => allocPost

#derive_abi_frames vecPod4DeleteSpec

/-- Raw 24-byte-header AAPCS64 `AbiSpec` for LLVM 22 4-byte POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda
    (`vecPod4EmplaceBackCanonAtom`, `54` insns, `stackNeed := 80 + max newStack deleteStack`).
    Does not constrain `vecPtr ≠ 0` or `vecPtr % 8 = 0`, and threads `block` directly from
    `vecPod4NewSpec` to the postcondition so caller-defined allocator predicates pass through
    verbatim. -/
@[expose] def vecPod4EmplaceBackRawSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧
      oldBytes.length = 4 * len ∧
      newBytes.length = 4 ∧
      len ≤ cap ∧
      vecPod4NewCap cap len < 2 ^ 61 ∧
      (cap = 0 → oldBuf = 0#64) ∧
      (cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 4 * cap ≤ 2 ^ 64)⌝ ∗
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsToU64 endSlotPtr .full oldEndVal ∗
    ptsTo argPtr dqArg newBytes ∗
    ptsToU64 vecPtr .full oldBuf ∗
    ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (4 * len)) ∗
    ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (4 * cap)) ∗
    ptsTo oldBuf .full oldBytes ∗
    ptsToUninit (oldBuf + BitVec.ofNat 64 (4 * len)) (4 * (cap - len)) ∗
    (if cap = 0 then emp else block oldBuf (4 * cap)) ∗
    allocPre
  post := fun _ _ =>
    let newCap := vecPod4NewCap cap len
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsTo argPtr dqArg newBytes ∗
    (∃ₛ newBuf : BitVec 64,
      ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + 4 * newCap < 2 ^ 63⌝ ∗
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
      ptsToU64 vecPtr .full newBuf ∗
      ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
      ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (4 * newCap)) ∗
      ptsTo newBuf .full (oldBytes ++ newBytes) ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (4 * (len + 1))) (4 * (newCap - (len + 1))) ∗
      block newBuf (4 * newCap)) ∗
    (if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod4EmplaceBackRawSpec

/-- V2 `CallSpec` (1 GPR arg, void return) corresponding to `vecPod4EmplaceBackRawSpec`. -/
@[expose] def vecPod4EmplaceBackRawCallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (vecPod4EmplaceBackRawSpec block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
      oldEndVal newStack deleteStack)

/-- High-level `CxxVecAtPtr` AAPCS64 `AbiSpec` for LLVM 22 4-byte POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda
    (`vecPod4EmplaceBackCanonAtom`, `54` insns, `stackNeed := 80 + max newStack deleteStack`).
    The closure at `closurePtr` holds `{ T** __end_slot; const T* __arg; vector<T>* __this; }`. -/
@[expose] def vecPod4EmplaceBackSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧ vecPod4NewCap cap xs.length < 2 ^ 61⌝ ∗
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsToU64 endSlotPtr .full oldEndVal ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    CxxVecAtPtr block 4 elemRep vecPtr cap oldBuf xs ∗
    allocPre
  post := fun _ _ =>
    let newCap := vecPod4NewCap cap xs.length
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    (∃ₛ newBuf : BitVec 64,
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (4 * (xs.length + 1))) ∗
      CxxVecAtPtr block 4 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
    (if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod4EmplaceBackSpec

/-- V2 `CallSpec` (1 GPR arg, void return) corresponding to `vecPod4EmplaceBackSpec`. -/
@[expose] def vecPod4EmplaceBackCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (vecPod4EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      newStack deleteStack)

end -- public section

/-! ## 3. Private Shared Arithmetic, V5 Environment, & `MidProg` Proof for 1-Arg `emplace_back` -/

private def emplace4Prog : MidProg :=
  MidProg.add MidProg.empty 3 { fn := vecPod4EmplaceBack_l2, cc := 0 }

private def emplace4SymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr "_Znwm"
  else if s == 1 then pl.symAddr "memcpy"
  else if s == 2 then pl.symAddr "_ZdlPvm"
  else entry

private def emplace4StackOf (newStack deleteStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then newStack
  else if s == 1 then 0
  else if s == 2 then deleteStack
  else 80 + Nat.max newStack deleteStack

private theorem emplace4_cc0 :
    vecPod4EmplaceBack_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem emplace4_cc1 :
    vecPod4EmplaceBack_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem emplace4_cc2 :
    vecPod4EmplaceBack_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem emplace4_cc3 :
    vecPod4EmplaceBack_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem emplace4_cc_eq :
    vecPod4EmplaceBack_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem emplace4_frame_eq :
    vecPod4EmplaceBack_hints.frameSize = 80 := by decide

private theorem emplace4_noTls :
    fnUsesTlsBase vecPod4EmplaceBack_l1 = false := by decide

private theorem emplace4_liveOffsets_check :
    vecPod4EmplaceBackCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecPod4EmplaceBack_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x70 || r.offset == 0x94 || r.offset == 0xac
        else true
      else true) = true := by
  decide

private theorem emplace4_pull_liveVeneers_deadAgnostic {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isVecPod4EmplaceBackDeadAgnosticAtom real = true) :
    VecPod4EmplaceBackLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod4EmplaceBackCanonAtom vecPod4EmplaceBack_hints
        (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id
          (real.relocs.getD 3 vecPod4DummyReloc)
          (real.relocs.getD 4 vecPod4DummyReloc)) := by
  unfold isVecPod4EmplaceBackDeadAgnosticAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hLen⟩, hR0⟩, hR1⟩, hR2⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hMatch
  rcases hEq : real.relocs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩⟩
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp only [hEq, List.getD_cons_zero, List.getD_cons_succ] at hR0 hR1 hR2 ⊢
    subst hR0; subst hR1; subst hR2
    unfold VecPod4EmplaceBackLiveVeneersLoaded AtomLiveVeneersLoaded
    refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
    refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
    have hAll := List.all_eq_true.mp emplace4_liveOffsets_check r hMem
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hKind with h | h <;> simp [h]
    have hl : vecPod4EmplaceBack_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
      rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
      exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
    simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
    have hElim : ∀ (r' : RelocSite), r' ∈ real.relocs →
        (r'.kind = .call26 ∨ r'.kind = .jump26) →
        (r'.offset = 0x70 ∨ r'.offset = 0x94 ∨ r'.offset = 0xac) →
        pl.veneerAt real.id r'.offset = some v →
        (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
          ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
           (r0.offset = 0x70 ∨ r0.offset = 0x94 ∨ r0.offset = 0xac) ∧
           pl.veneerAt real.id r0.offset = some v0⌝ -∗
          (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
        (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r'.target r'.addend)) := by
      intro r' hM hK hO hV
      exact Entails.trans (Entails.trans (sepForall_elim _ r') (sepForall_elim _ v))
        (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hM, hK, hO, hV⟩)) (sepImp_mp _ _)))
    have hIdEq : vecPod4EmplaceBackCanonAtom.id = canonVecPod4EmplaceBackId := rfl
    rw [hIdEq, vecPod4DeadRelocPlacement_veneerAt] at hVen
    simp only [vecPod4EmplaceBackCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl <;> dsimp only [] at hAll hVen ⊢
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id r3 r4).resolveTarget (.sym "_Znwm" false) 0 =
          pl.resolveTarget (.sym "_Znwm" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0x70, kind := .call26, target := .sym "_Znwm" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) (Or.inl rfl) hVen
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id r3 r4).resolveTarget (.sym "memcpy" false) 0 =
          pl.resolveTarget (.sym "memcpy" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0x94, kind := .call26, target := .sym "memcpy" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) (Or.inr (Or.inl rfl)) hVen
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id r3 r4).resolveTarget (.sym "_ZdlPvm" false) 0 =
          pl.resolveTarget (.sym "_ZdlPvm" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0xac, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) (Or.inr (Or.inr rfl)) hVen
    · omega
    · omega
  · simp [hEq] at hLen

private def newV4Spec4 (ccId : CallConvId) (allocPre allocMid : SepProp)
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

private def memcpyV4Spec4 (ccId : CallConvId) (slice : List (BitVec 8)) : V4CallSpec SepProp :=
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

private def delV4Spec4 (ccId : CallConvId) (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (cap : Nat) (oldBuf : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 2 0
    (fun
      | [p, sz] =>
        ⌜cap ≠ 0 ∧ p = oldBuf ∧ sz = BitVec.ofNat 64 (4 * cap) ∧ oldBuf ≠ 0#64⌝ ∗
        ptsToUninit oldBuf (4 * cap) ∗
        block oldBuf (4 * cap) ∗
        allocMid
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [] => allocPost
      | _ => ⌜False⌝)

private def emplace4Ext (pl : LinkPlacement) (entry : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (emplace4SymAddr pl entry) vecPod4EmplaceBack_ccTable
  let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1 (newV4Spec4 1 allocPre allocMid block reqBytes)
  let e2 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e1 1 2 (memcpyV4Spec4 2 slice)
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall e2 2 3 (delV4Spec4 3 allocMid allocPost block cap oldBuf)

private theorem bv64_add_sub_cancel4 (a b : BitVec 64) : a + b - a = b := by bv_omega

private theorem bv64_ofNat_add1_4 (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [← BitVec.ofNat_add]

private theorem bv64_newBuf_add4 (newBuf : BitVec 64) (len : Nat) :
    newBuf + BitVec.ofNat 64 (4 * len) + 4#64 =
      newBuf + BitVec.ofNat 64 (4 * (len + 1)) := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
    ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]

private theorem bv64_newBuf_sub_cancel4 (newBuf : BitVec 64) (len : Nat) (hlen : len < 2 ^ 61) :
    newBuf + BitVec.ofNat 64 (4 * len) - (BitVec.ofNat 64 len <<< 2) = newBuf := by
  have hshl : BitVec.ofNat 64 len <<< 2 = BitVec.ofNat 64 (4 * len) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hshl]
  bv_omega

private theorem bv64_sshiftRight_mul4_2 {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.sshiftRight (BitVec.ofNat 64 (4 * n)) 2 = BitVec.ofNat 64 n := by
  have hmsb : (BitVec.ofNat 64 (4 * n)).msb = false := by
    rw [BitVec.msb_eq_toInt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    split <;> simp <;> omega
  have hshr : BitVec.sshiftRight (BitVec.ofNat 64 (4 * n)) 2 =
      BitVec.ofNat 64 (4 * n) >>> 2 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
    by_cases hlt : i + 2 < 64
    · simp [hlt, show 2 + i = i + 2 by omega]
    · have hge : 64 ≤ 2 + i := by omega
      simp [show ¬(2 + i < 64) by omega, hmsb,
        BitVec.getLsbD_of_ge (BitVec.ofNat 64 (4 * n)) (2 + i) hge]
  rw [hshr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem bv64_sshiftRight_mul4_1 {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.sshiftRight (BitVec.ofNat 64 (4 * n)) 1 = BitVec.ofNat 64 (2 * n) := by
  have hmsb : (BitVec.ofNat 64 (4 * n)).msb = false := by
    rw [BitVec.msb_eq_toInt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    split <;> simp <;> omega
  have hshr : BitVec.sshiftRight (BitVec.ofNat 64 (4 * n)) 1 =
      BitVec.ofNat 64 (4 * n) >>> 1 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
    by_cases hlt : i + 1 < 64
    · simp [hlt, show 1 + i = i + 1 by omega]
    · have hge : 64 ≤ 1 + i := by omega
      simp [show ¬(1 + i < 64) by omega, hmsb,
        BitVec.getLsbD_of_ge (BitVec.ofNat 64 (4 * n)) (1 + i) hge]
  rw [hshr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]
  omega

private theorem bv64_lsr62_eq_zero {n : Nat} (hn : n < 2 ^ 62) :
    BitVec.ofNat 64 n >>> 62 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem bv64_lsl2_eq_mul4 {n : Nat} (hn : n < 2 ^ 62) :
    BitVec.ofNat 64 n <<< 2 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * n < 2 ^ 64)]
  omega

private theorem emplace4_arith_len {oldBuf : BitVec 64} {cap len : Nat}
    (hCapLt : vecPod4NewCap cap len < 2 ^ 61) :
    BitVec.sshiftRight ((oldBuf + BitVec.ofNat 64 (4 * len)) - oldBuf) 2 = BitVec.ofNat 64 len ∧
    ((BitVec.ofNat 64 len + 1#64) >>> 62 != 0#64) = false := by
  have hLen1Lt : len + 1 < 2 ^ 61 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
  refine ⟨?_, ?_⟩
  · rw [bv64_add_sub_cancel4]
    exact bv64_sshiftRight_mul4_2 (by omega)
  · rw [bv64_ofNat_add1_4, bv64_lsr62_eq_zero (by omega)]
    rfl

private theorem emplace4_arith_cap {oldBuf : BitVec 64} {cap len : Nat}
    (hCapLt : vecPod4NewCap cap len < 2 ^ 61) :
    BitVec.sshiftRight ((oldBuf + BitVec.ofNat 64 (4 * cap)) - oldBuf) 1 =
      BitVec.ofNat 64 (2 * cap) ∧
    (BitVec.ofNat 64 (4 * cap)).ult 0x7ffffffffffffffc#64 = true ∧
    (if (BitVec.ofNat 64 (len + 1)).ult (BitVec.ofNat 64 (2 * cap)) = true
      then BitVec.ofNat 64 (2 * cap) else BitVec.ofNat 64 (len + 1)) =
      BitVec.ofNat 64 (vecPod4NewCap cap len) ∧
    ((BitVec.ofNat 64 (vecPod4NewCap cap len) >>> 62 != 0#64) = false) ∧
    (BitVec.ofNat 64 (vecPod4NewCap cap len) <<< 2) =
      BitVec.ofNat 64 (4 * vecPod4NewCap cap len) := by
  have h2CapLt : 2 * cap < 2 ^ 61 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCapLt
  have hLen1Lt : len + 1 < 2 ^ 61 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bv64_add_sub_cancel4]
    exact bv64_sshiftRight_mul4_1 (by omega)
  · simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega : 4 * cap < 2 ^ 64)]
    have hMax : (0x7ffffffffffffffc#64 : BitVec 64).toNat = 9223372036854775804 := rfl
    omega
  · unfold vecPod4NewCap
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
      Nat.mod_eq_of_lt (by omega : len + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * cap < 2 ^ 64)]
    split <;> (congr 1; simp only [Nat.max_def]; split <;> omega)
  · rw [bv64_lsr62_eq_zero (by omega)]
    rfl
  · exact bv64_lsl2_eq_mul4 (by omega)

private theorem emplace4_raw_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entry : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (hOldLen : oldBytes.length = 4 * len) (hNewLen : newBytes.length = 4)
    (hLenLe : len ≤ cap) (hCapLt : vecPod4NewCap cap len < 2 ^ 61)
    (hCap0 : cap = 0 → oldBuf = 0#64)
    (hCapNz : cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 4 * cap ≤ 2 ^ 64) :
    (ptsToU64 closurePtr dqClos endSlotPtr ∗
      ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
      ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
      ptsToU64 endSlotPtr .full oldEndVal ∗
      ptsTo argPtr dqArg newBytes ∗
      ptsToU64 vecPtr .full oldBuf ∗
      ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (4 * len)) ∗
      ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (4 * cap)) ∗
      ptsTo oldBuf .full oldBytes ∗
      ptsToUninit (oldBuf + BitVec.ofNat 64 (4 * len)) (4 * (cap - len)) ∗
      (if cap = 0 then emp else block oldBuf (4 * cap)) ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased emplace4Prog
        (emplace4Ext pl entry allocPre allocMid allocPost block
          (4 * vecPod4NewCap cap len) oldBytes cap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 [.int .w64 closurePtr]
        (fun rets =>
          match rets with
          | [] =>
            let newCap := vecPod4NewCap cap len
            ptsToU64 closurePtr dqClos endSlotPtr ∗
            ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
            ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
            ptsTo argPtr dqArg newBytes ∗
            (∃ₛ newBuf : BitVec 64,
              ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + 4 * newCap < 2 ^ 63⌝ ∗
              ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
              ptsToU64 vecPtr .full newBuf ∗
              ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
              ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (4 * newCap)) ∗
              ptsTo newBuf .full (oldBytes ++ newBytes) ∗
              ptsToUninit (newBuf + BitVec.ofNat 64 (4 * (len + 1))) (4 * (newCap - (len + 1))) ∗
              block newBuf (4 * newCap)) ∗
            (if cap = 0 then allocMid else allocPost)
          | _ => ⌜False⌝) := by
  prog_inline
  intro ab _
  obtain ⟨hAsr2, hOvf1⟩ := emplace4_arith_len (oldBuf := oldBuf) hCapLt
  obtain ⟨hAsr1, hCapLtMax, hSelCap, hOvf2, hShl2⟩ := emplace4_arith_cap (oldBuf := oldBuf) hCapLt
  prog_steps_block
  rw [hAsr2, hOvf1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hAsr1, bv64_ofNat_add1_4, bv64_add_sub_cancel4 oldBuf (BitVec.ofNat 64 (4 * cap)),
    hCapLtMax]
  simp only [↓reduceIte]
  rw [hSelCap, hOvf2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hShl2]
  prog_ext_call! => newBuf
  ipm enter as [[pure hNewBnd, hNewUninit, hNewBlk, hAllocMid], hRest]
  rcases hNewBnd with ⟨hNewNe, hNewLt63⟩
  let newCap := vecPod4NewCap cap len
  have hNewCapGe : len + 1 ≤ newCap := Nat.le_max_right _ _
  have hLenLt61 : len < 2 ^ 61 := by
    have : len + 1 < 2 ^ 61 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
    omega
  have hLenToNat : (BitVec.ofNat 64 (4 * len)).toNat = 4 * len := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hSplitNew : ptsToUninit newBuf (4 * newCap) =
      (ptsToUninit newBuf (BitVec.ofNat 64 (4 * len)).toNat ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (4 * len)) 4 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (4 * (len + 1))) (4 * (newCap - (len + 1)))) := by
    rw [hLenToNat]
    have h1 := ptsToUninit_add (addr := newBuf) (m := 4 * len)
      (n := 4 + 4 * (newCap - (len + 1))) (by omega)
    have h2 := ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (4 * len))
      (m := 4) (n := 4 * (newCap - (len + 1))) (by omega)
    have hSum : 4 * len + (4 + 4 * (newCap - (len + 1))) = 4 * newCap := by omega
    have hAdd : newBuf + BitVec.ofNat 64 (4 * len) + BitVec.ofNat 64 4 =
        newBuf + BitVec.ofNat 64 (4 * (len + 1)) :=
      bv64_newBuf_add4 newBuf len
    rw [hSum] at h1
    rw [hAdd] at h2
    rw [h1, h2]
  ipm have [hNewPre, hNewSlot, hNewSpare] consuming hNewUninit by (Entails.of_eq hSplitNew)
  ipm exit
  rw [bv64_add_sub_cancel4 oldBuf (BitVec.ofNat 64 (4 * len))]
  prog_steps_block
  have hTakeNew : (newBytes.drop 0).take MemW.w32.bytes = newBytes := by
    simp [MemW.bytes, ← hNewLen]
  rw [hTakeNew, Val.encodeLE_decodeLE .w32 hNewLen,
    bv64_newBuf_sub_cancel4 newBuf len hLenLt61,
    bv64_newBuf_add4 newBuf len]
  have hOldBnd : oldBuf.toNat + 4 * len ≤ 2 ^ 64 := by
    by_cases h0 : cap = 0
    · have hlen0 : len = 0 := by omega
      have hbuf0 := hCap0 h0
      subst hlen0; subst hbuf0; simp
    · obtain ⟨_, hle64⟩ := hCapNz h0
      have : 4 * len ≤ 4 * cap := Nat.mul_le_mul_left 4 hLenLe
      omega
  have hMcPre :
      oldBytes.length = (BitVec.ofNat 64 (4 * len)).toNat ∧
      newBuf.toNat + (BitVec.ofNat 64 (4 * len)).toNat ≤ 2 ^ 64 ∧
      oldBuf.toNat + (BitVec.ofNat 64 (4 * len)).toNat ≤ 2 ^ 64 := by
    rw [hLenToNat, hOldLen]
    exact ⟨rfl, by omega, hOldBnd⟩
  prog_ext_call! => _mcRet
  prog_steps_block
  have hMergeNew :
      (ptsTo newBuf .full oldBytes ∗
        ptsTo (newBuf + BitVec.ofNat 64 (4 * len)) .full newBytes) ⊢
      ptsTo newBuf .full (oldBytes ++ newBytes) := by
    have hApp := ptsTo_append (addr := newBuf) (dq := .full)
      (bs1 := oldBytes) (bs2 := newBytes)
      (by rw [hOldLen, hNewLen]; omega)
    rw [hOldLen] at hApp
    exact Entails.of_eq hApp.symm
  have hEndEq : ptsTo endSlotPtr .full (leBytes64 (newBuf + BitVec.ofNat 64 (4 * (len + 1)))) =
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) := rfl
  have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
  have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (4 * (len + 1)))) =
      ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) := rfl
  have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (4 * newCap))) =
      ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (4 * newCap)) := rfl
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
    have hPureNew : newBuf ≠ 0#64 ∧ newBuf.toNat + 4 * vecPod4NewCap 0 0 < 2 ^ 63 :=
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
        (ptsToUninit oldBuf (4 * len) ∗
          ptsToUninit (oldBuf + BitVec.ofNat 64 (4 * len)) (4 * (cap - len))) =
        ptsToUninit oldBuf (4 * cap) := by
      have h1 := ptsToUninit_add (addr := oldBuf) (m := 4 * len)
        (n := 4 * (cap - len)) (by omega)
      have hSum : 4 * len + 4 * (cap - len) = 4 * cap := by omega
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
    have hPureNew : newBuf ≠ 0#64 ∧ newBuf.toNat + 4 * vecPod4NewCap cap len < 2 ^ 63 :=
      ⟨hNewNe, hNewLt63⟩
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo newBuf .full oldBytes ∗
            ptsTo (newBuf + BitVec.ofNat 64 (4 * len)) .full newBytes) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hMergeNew) ?_
    ipm enter
    ipm frame!

private theorem emplace4Ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block reqBytes newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full slice))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    Arm64ExtSound onExit ctx
      (emplace4Ext pl entry allocPre allocMid allocPost block reqBytes slice cap oldBuf)
      (emplace4StackOf newStack deleteStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (emplace4SymAddr pl entry) vecPod4EmplaceBack_ccTable)
      (emplace4StackOf newStack deleteStack) .sysv :=
    arm64ExtSound_empty (emplace4SymAddr pl entry) vecPod4EmplaceBack_ccTable
      (emplace4StackOf newStack deleteStack)
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (newV4Spec4 1 allocPre allocMid block reqBytes)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hnew
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, newV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, vecPod4NewSpec]
      exact Entails.rfl
    · intro _ rb' _
      dsimp only [V4CallSpec.toCallSpec, newV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod4NewSpec]
      exact Entails.rfl
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := newV4Spec4 1 allocPre allocMid block reqBytes)
    emplace4_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  have hMcFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyV4Spec4 2 slice)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hmemcpy
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
    · intro rb rb' _
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
  have h2 := arm64ExtSound_withCall h1 (sym := 1) (ccId := 2)
    (spec := memcpyV4Spec4 2 slice)
    emplace4_cc2
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega))
    hMcFn
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (delV4Spec4 3 allocMid allocPost block cap oldBuf)) := by
    by_cases h0c : cap = 0
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, delV4Spec4, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hne, _, _, _⟩
      exact (hne h0c).elim
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hdel h0c)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, delV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, vecPod4DeleteSpec]
        exact pure_sepConj_elim_left fun ⟨_, h1, h2, h3⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, delV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod4DeleteSpec]
        exact Entails.rfl
  exact arm64ExtSound_withCall h2 (sym := 2) (ccId := 3)
    (spec := delV4Spec4 3 allocMid allocPost block cap oldBuf)
    emplace4_cc3
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 deleteStack .sysv (by omega) (by omega))
    hDelFn

private theorem emplace4_lower_liveVeneers_deadAgnostic {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom}
    (envCtx : Arm64EnvCtx) (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      vecPod4EmplaceBack_ccTable.lookup cId = some c →
      callConvToCallSig? c (emplace4StackOf newStack deleteStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (emplace4SymAddr pl (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 1 0 0 0 false) (80 + Nat.max newStack deleteStack) .sysv
      vecPod4EmplaceBack_l2 := by
  let r3 := real.relocs.getD 3 vecPod4DummyReloc
  let r4 := real.relocs.getD 4 vecPod4DummyReloc
  let pl' := vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id r3 r4
  have hCode' : ctx ⊢ CodeAtomLoaded vecPod4EmplaceBackCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod4EmplaceBackDeadAgnostic_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecPod4EmplaceBackCanonAtom
      vecPod4EmplaceBack_hints pl' :=
    Entails.trans hVenLive (emplace4_pull_liveVeneers_deadAgnostic hMatch)
  let stackOf := emplace4StackOf newStack deleteStack
  have hStackLe : ∀ d ∈ vecPod4EmplaceBack_hints.callees,
      stackOf d.sym ≤ Nat.max newStack deleteStack := by
    intro d hd
    simp only [vecPod4EmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_max_right _ _
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    vecPod4EmplaceBackCanonAtom pl' ctx
    vecPod4EmplaceBack_ccTable vecPod4EmplaceBack_cc
    vecPod4EmplaceBack_hints vecPod4EmplaceBack_l1 envCtx
    (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) emplace4_noTls hCode' hVen'
    vecPod4EmplaceBack_atom_ok hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [vecPod4EmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl.symAddr "_Znwm"
          rw [BitVec.add_zero]
          exact vecPod4DeadRelocPlacement_symAddr_new pl canonVecPod4EmplaceBackId real.id r3 r4
        simpa [emplace4SymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by
          change pl'.symAddr "memcpy" + 0#64 = pl.symAddr "memcpy"
          rw [BitVec.add_zero]
          exact vecPod4DeadRelocPlacement_symAddr_memcpy pl canonVecPod4EmplaceBackId real.id r3 r4
        simpa [emplace4SymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = pl.symAddr "_ZdlPvm" := by
          change pl'.symAddr "_ZdlPvm" + 0#64 = pl.symAddr "_ZdlPvm"
          rw [BitVec.add_zero]
          exact vecPod4DeadRelocPlacement_symAddr_delete pl canonVecPod4EmplaceBackId real.id r3 r4
        simpa [emplace4SymAddr, hSym] using hSpec)
  have hLo2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := vecPod4EmplaceBack_l2)
    (fnLo := vecPod4EmplaceBack_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecPod4EmplaceBack_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1).forget
  have hEntryEq : pl'.atomAddr vecPod4EmplaceBackCanonAtom.id = pl.atomAddr real.id :=
    vecPod4DeadRelocPlacement_atomAddr pl canonVecPod4EmplaceBackId real.id r3 r4
  simpa only [hEntryEq, emplace4_cc_eq, emplace4_frame_eq] using hLo2

/-! ## 4. Public 1-Arg `emplace_back` Theorems (Raw, `CxxVecAtPtr`, & `CxxAbiIface`) -/

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` (raw 24-byte header) for any LLVM 22 4-byte POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda matching
    `isVecPod4EmplaceBackDeadAgnosticAtom`, requiring only live-site veneers (`0x70`, `0x94`,
    `0xac`). -/
theorem libcxx_vecPod4_emplace_back_deadAgnostic_raw_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4EmplaceBackRawCallSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
        oldEndVal newStack deleteStack) := by
  let entry := pl.atomAddr real.id
  let ext := emplace4Ext pl entry allocPre allocMid allocPost block
    (4 * vecPod4NewCap cap len) oldBytes cap oldBuf
  let stackOf := emplace4StackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    emplace4Ext_sound allocPre allocMid allocPost block
      (4 * vecPod4NewCap cap len) oldBytes cap oldBuf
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
        (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv vecPod4EmplaceBack_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact emplace4_lower_liveVeneers_deadAgnostic envCtx newStack deleteStack hMatch hCode hVenLive
      hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max newStack deleteStack)
    (fn := vecPod4EmplaceBack_l2)
    (spec := vecPod4EmplaceBackRawCallSpec block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
      oldEndVal newStack deleteStack)
    hExt emplace4_cc0 rfl (by simp [stackOf, emplace4StackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecPod4EmplaceBackRawCallSpec,
    CallSpec.ofAbiSpec, vecPod4EmplaceBackRawSpec]
  refine matchGprList_elim 1 args _
    (fun a => wpProgCall arm64V4Arch .erased emplace4Prog ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 1 a fun _ => matchGprList 0 rets fun _ =>
        let newCap := vecPod4NewCap cap len
        ptsToU64 closurePtr dqClos endSlotPtr ∗
        ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
        ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
        ptsTo argPtr dqArg newBytes ∗
        (∃ₛ newBuf : BitVec 64,
          ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + 4 * newCap < 2 ^ 63⌝ ∗
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
          ptsToU64 vecPtr .full newBuf ∗
          ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
          ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (4 * newCap)) ∗
          ptsTo newBuf .full (oldBytes ++ newBytes) ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (4 * (len + 1))) (4 * (newCap - (len + 1))) ∗
          block newBuf (4 * newCap)) ∗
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
  exact emplace4_raw_wp block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg len cap oldBuf oldBytes newBytes oldEndVal
    hOldLen hNewLen hLenLe hCapLt hCap0 hCapNz

/-- Dead-reloc-agnostic `AbiCallOk` wrapper (raw 24-byte header, live-only veneers). -/
theorem libcxx_vecPod4_emplace_back_deadAgnostic_raw_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4EmplaceBackRawSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
        oldEndVal newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0) (sn := 80 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod4_emplace_back_deadAgnostic_raw_liveVeneers_fnSpecAt block allocPre allocMid
      allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
      oldEndVal newStack deleteStack hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` (raw 24-byte header) for any LLVM 22 4-byte POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda matching
    `isVecPod4EmplaceBackAtom`, requiring only live-site veneers (`0x70`, `0x94`, `0xac`). -/
theorem libcxx_vecPod4_emplace_back_raw_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4EmplaceBackRawCallSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
        oldEndVal newStack deleteStack) :=
  libcxx_vecPod4_emplace_back_deadAgnostic_raw_liveVeneers_fnSpecAt block allocPre allocMid
    allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
    oldEndVal newStack deleteStack
    (isVecPod4EmplaceBackDeadAgnosticAtom_of_exact hMatch) hCode hVenLive hnew hmemcpy hdel

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` (raw 24-byte header, live-only veneers). -/
theorem libcxx_vecPod4_emplace_back_raw_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4EmplaceBackRawSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
        oldEndVal newStack deleteStack) :=
  libcxx_vecPod4_emplace_back_deadAgnostic_raw_liveVeneers_abi_ok block allocPre allocMid allocPost
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes oldEndVal
    newStack deleteStack
    (isVecPod4EmplaceBackDeadAgnosticAtom_of_exact hMatch) hCode hVenLive hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod4_emplace_back_raw_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod4_emplace_back_raw_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4EmplaceBackRawCallSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
        oldEndVal newStack deleteStack) :=
  libcxx_vecPod4_emplace_back_raw_liveVeneers_fnSpecAt block allocPre allocMid allocPost
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
    oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod4EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod4_emplace_back_raw_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod4_emplace_back_raw_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes newBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4EmplaceBackRawSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
        oldEndVal newStack deleteStack) :=
  libcxx_vecPod4_emplace_back_raw_liveVeneers_abi_ok block allocPre allocMid allocPost
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg len cap oldBuf oldBytes newBytes
    oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod4EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` over `CxxVecAtPtr` for any LLVM 22 4-byte POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda matching
    `isVecPod4EmplaceBackDeadAgnosticAtom`, requiring only live-site veneers (`0x70`, `0x94`,
    `0xac`). -/
theorem libcxx_vecPod4_emplace_back_deadAgnostic_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) := by
  have hRaw := libcxx_vecPod4_emplace_back_deadAgnostic_raw_liveVeneers_abi_ok
    block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg xs.length cap oldBuf (xs.flatMap elemBytes) (elemBytes newElem)
    oldEndVal newStack deleteStack hMatch hCode hVenLive hnew hmemcpy hdel
  have hFrame := AbiCallOk.frame
    (⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝) hRaw
  refine AbiCallOk.conseq
    (spec := (vecPod4EmplaceBackRawSpec block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg xs.length cap oldBuf
      (xs.flatMap elemBytes) (elemBytes newElem) oldEndVal newStack deleteStack).frame
      ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝)
    (spec' := vecPod4EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      newStack deleteStack)
    (Nat.le_refl _) ?_ ?_ hFrame
  · intro rb
    dsimp only [vecPod4EmplaceBackSpec, AbiSpec.frame, vecPod4EmplaceBackRawSpec]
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
      have hTo : CxxElemsAt 4 elemRep oldBuf xs ⊢ ptsTo oldBuf .full (xs.flatMap elemBytes) :=
        cxxElemsAt_pod4_to_ptsTo hElemLen hElemTo oldBuf xs (by
          have : 4 * xs.length ≤ 4 * cap := Nat.mul_le_mul_left 4 hLenLe
          omega)
      ipm have hPts consuming hElems by hTo
      ipm exit
      refine pure_sepConj_intro_right hVec (pure_sepConj_intro_left
        ⟨hx0, flatMap_length_pod4 hElemLen xs, hElemLen newElem, hLenLe, hCapLt,
          fun h => h.elim, fun _ => ⟨hOldNe, by omega⟩⟩ ?_)
      ipm enter
      ipm frame!
  · intro rb rb'
    dsimp only [vecPod4EmplaceBackSpec, AbiSpec.frame, vecPod4EmplaceBackRawSpec]
    ipm enter as [[hC0, hC8, hC16, hArg, [exists newBuf, [pure hNewBnd, hEnd, hB, hE, hC, hPts, hSpare, hBlk]], hAlloc], pure hVec]
    rcases hNewBnd with ⟨hNewNe, hNewLt63⟩
    have hNewCapGe : xs.length + 1 ≤ vecPod4NewCap cap xs.length := Nat.le_max_right _ _
    have hNewCapNe : vecPod4NewCap cap xs.length ≠ 0 := by omega
    have hFm : (xs ++ [newElem]).flatMap elemBytes = xs.flatMap elemBytes ++ elemBytes newElem := by
      simp
    have hFrom : ptsTo newBuf .full (xs.flatMap elemBytes ++ elemBytes newElem) ⊢
        CxxElemsAt 4 elemRep newBuf (xs ++ [newElem]) := by
      rw [← hFm]
      exact ptsTo_to_cxxElemsAt_pod4 hElemLen hElemFrom newBuf (xs ++ [newElem]) (by
        simp only [List.length_append, List.length_singleton]
        have : 4 * (xs.length + 1) ≤ 4 * vecPod4NewCap cap xs.length :=
          Nat.mul_le_mul_left 4 hNewCapGe
        omega)
    ipm have hElems consuming hPts by hFrom
    ipm exit
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ newBuf))))))
    unfold CxxVecAtPtr CxxVecBufOwn
    simp only [hNewCapNe, ↓reduceIte, List.length_append, List.length_singleton]
    have hBufPure : xs.length + 1 ≤ vecPod4NewCap cap xs.length ∧ newBuf ≠ 0#64 ∧
        newBuf.toNat + 4 * vecPod4NewCap cap xs.length < 2 ^ 63 :=
      ⟨hNewCapGe, hNewNe, hNewLt63⟩
    ipm enter
    ipm frame!

/-- Dead-reloc-agnostic `FnSpecAt` wrapper over `CxxVecAtPtr` (live-only veneers). -/
theorem libcxx_vecPod4_emplace_back_deadAgnostic_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (libcxx_vecPod4_emplace_back_deadAgnostic_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo
      hElemFrom block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
      cap oldBuf xs newElem oldEndVal newStack deleteStack hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` over `CxxVecAtPtr` (live-only veneers). -/
theorem libcxx_vecPod4_emplace_back_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod4_emplace_back_deadAgnostic_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo
    hElemFrom block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal newStack deleteStack
    (isVecPod4EmplaceBackDeadAgnosticAtom_of_exact hMatch) hCode hVenLive hnew hmemcpy hdel

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` over `CxxVecAtPtr` (live-only veneers). -/
theorem libcxx_vecPod4_emplace_back_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (libcxx_vecPod4_emplace_back_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo hElemFrom
      block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
      dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
      hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod4_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod4_emplace_back_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod4_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod4EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod4_emplace_back_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod4_emplace_back_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod4_emplace_back_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod4EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Budgeted `CxxAbiIface` specialization of `vecPod4EmplaceBackSpec`. -/
@[expose] def vecPod4EmplaceBackCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  let reqBytes := 4 * vecPod4NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  vecPod4EmplaceBackSpec elemRep elemBytes cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (4 * cap)) slotsMid)
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed

/-- V2 `CallSpec` corresponding to `vecPod4EmplaceBackCxxAbiSpec`. -/
@[expose] def vecPod4EmplaceBackCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecPod4EmplaceBackCxxAbiSpec cxx elemRep elemBytes closurePtr endSlotPtr argPtr vecPtr
      dqClos dqArg cap oldBuf xs newElem oldEndVal physAvail slotsAvail)

end -- public section

private theorem cxxAbi_vecPod4New_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (reqBytes physAvail slotsAvail : Nat)
    (hPos : 1 ≤ reqBytes)
    (hMax : reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost reqBytes)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes))
        cxx.Block reqBytes cxx.newStackNeed) := by
  have hLt64 : reqBytes < 2 ^ 64 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
    omega
  have hNew := cxx.new_ok_in_ctx hCxx physAvail slotsAvail
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [vecPod4NewSpec]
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

private theorem cxxAbi_vecPod4Delete_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (oldBuf : BitVec 64) (oldBytes physMid slotsMid : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec (cxx.Heap physMid slotsMid)
        (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund oldBytes) slotsMid)
        cxx.Block oldBuf oldBytes cxx.deleteStackNeed) := by
  have hDel := AbiCallOk.mono_ctx hCxx
    (cxx.delete_sized_block_ok oldBuf oldBytes physMid slotsMid)
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec cxx.Heap cxx.Block oldBuf oldBytes physMid slotsMid cxx.deleteStackNeed)
    (spec' := vecPod4DeleteSpec (cxx.Heap physMid slotsMid)
      (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund oldBytes) slotsMid)
      cxx.Block oldBuf oldBytes cxx.deleteStackNeed)
    (Nat.le_refl _) ?_ ?_ hDel
  · intro rb
    dsimp only [vecPod4DeleteSpec, freeBlockBudgetSpec]
    exact pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ =>
      pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl
  · intro _ _; exact Entails.rfl

public section

/-- Dead-reloc-agnostic `CxxAbiIface` specialization of `vecPod4EmplaceBack` (`FnSpecAt`,
    live-only veneers). -/
theorem libcxx_vecPod4_emplace_back_deadAgnostic_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4EmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) := by
  let reqBytes := 4 * vecPod4NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  have hPos : 1 ≤ reqBytes := by
    have : xs.length + 1 ≤ vecPod4NewCap cap xs.length := Nat.le_max_right _ _
    dsimp only [reqBytes]; omega
  exact libcxx_vecPod4_emplace_back_deadAgnostic_liveVeneers_fnSpecAt elemRep elemBytes
    hElemLen hElemTo hElemFrom cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (4 * cap)) slotsMid)
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed
    hMatch hCode hVenLive
    (cxxAbi_vecPod4New_ok cxx hCxx reqBytes physAvail slotsAvail hPos hMax hPhys hSlots)
    hmemcpy
    (fun _ => cxxAbi_vecPod4Delete_ok cxx hCxx oldBuf (4 * cap) physMid slotsMid)

/-- Dead-reloc-agnostic `CxxAbiIface` specialization of `vecPod4EmplaceBack` (`AbiCallOk`,
    live-only veneers). -/
theorem libcxx_vecPod4_emplace_back_deadAgnostic_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4EmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod4_emplace_back_deadAgnostic_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
      hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
      cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
      hMatch hCode hVenLive hmemcpy)

/-- `CxxAbiIface` specialization of `libcxx_vecPod4_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod4_emplace_back_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod4_emplace_back_deadAgnostic_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
    (isVecPod4EmplaceBackDeadAgnosticAtom_of_exact hMatch) hCode hVenLive hmemcpy

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` wrapper for `vecPod4EmplaceBackCanonAtom`. -/
theorem libcxx_vecPod4_emplace_back_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod4_emplace_back_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod4EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod4EmplaceBackCanonAtom` (live-only veneers). -/
theorem libcxx_vecPod4_emplace_back_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod4_emplace_back_deadAgnostic_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
    (isVecPod4EmplaceBackDeadAgnosticAtom_of_exact hMatch) hCode hVenLive hmemcpy

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod4EmplaceBackCanonAtom` (`AtomVeneersLoaded`). -/
theorem libcxx_vecPod4_emplace_back_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod4_emplace_back_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod4EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-! ## 5. 0-Arg Zero-Init `emplace_back()` Specifications -/

/-- Raw 24-byte-header AAPCS64 `AbiSpec` for LLVM 22 4-byte POD
    `std::__1::vector<T>::emplace_back()` 0-arg zero-initializing slow-path growth lambda
    (`vecPod4ZeroEmplaceBackCanonAtom`, `52` insns, `stackNeed := 80 + max newStack deleteStack`).
    The 16-byte capture closure at `closurePtr` holds `{ T** __end_slot; vector<T>* __this; }`,
    and the newly appended 4-byte slot is zero-initialized (`[0#8, 0#8, 0#8, 0#8]`). -/
@[expose] def vecPod4ZeroEmplaceBackRawSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧
      oldBytes.length = 4 * len ∧
      len ≤ cap ∧
      vecPod4NewCap cap len < 2 ^ 61 ∧
      (cap = 0 → oldBuf = 0#64) ∧
      (cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 4 * cap ≤ 2 ^ 64)⌝ ∗
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos vecPtr ∗
    ptsToU64 endSlotPtr .full oldEndVal ∗
    ptsToU64 vecPtr .full oldBuf ∗
    ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (4 * len)) ∗
    ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (4 * cap)) ∗
    ptsTo oldBuf .full oldBytes ∗
    ptsToUninit (oldBuf + BitVec.ofNat 64 (4 * len)) (4 * (cap - len)) ∗
    (if cap = 0 then emp else block oldBuf (4 * cap)) ∗
    allocPre
  post := fun _ _ =>
    let newCap := vecPod4NewCap cap len
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos vecPtr ∗
    (∃ₛ newBuf : BitVec 64,
      ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + 4 * newCap < 2 ^ 63⌝ ∗
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
      ptsToU64 vecPtr .full newBuf ∗
      ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
      ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (4 * newCap)) ∗
      ptsTo newBuf .full (oldBytes ++ [0#8, 0#8, 0#8, 0#8]) ∗
      ptsToUninit (newBuf + BitVec.ofNat 64 (4 * (len + 1))) (4 * (newCap - (len + 1))) ∗
      block newBuf (4 * newCap)) ∗
    (if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod4ZeroEmplaceBackRawSpec

/-- V2 `CallSpec` (1 GPR arg, void return) corresponding to `vecPod4ZeroEmplaceBackRawSpec`. -/
@[expose] def vecPod4ZeroEmplaceBackRawCallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (vecPod4ZeroEmplaceBackRawSpec block allocPre allocMid allocPost
      closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal
      newStack deleteStack)

/-- High-level `CxxVecAtPtr` AAPCS64 `AbiSpec` for LLVM 22 4-byte POD
    `std::__1::vector<T>::emplace_back()` 0-arg zero-initializing slow-path growth lambda
    (`vecPod4ZeroEmplaceBackCanonAtom`, `52` insns, `stackNeed := 80 + max newStack deleteStack`).
    The 16-byte closure at `closurePtr` holds `{ T** __end_slot; vector<T>* __this; }`, and
    `zeroVal` is any element value whose 4-byte representation is `[0#8, 0#8, 0#8, 0#8]`. -/
@[expose] def vecPod4ZeroEmplaceBackSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧ vecPod4NewCap cap xs.length < 2 ^ 61⌝ ∗
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos vecPtr ∗
    ptsToU64 endSlotPtr .full oldEndVal ∗
    CxxVecAtPtr block 4 elemRep vecPtr cap oldBuf xs ∗
    allocPre
  post := fun _ _ =>
    let newCap := vecPod4NewCap cap xs.length
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos vecPtr ∗
    (∃ₛ newBuf : BitVec 64,
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (4 * (xs.length + 1))) ∗
      CxxVecAtPtr block 4 elemRep vecPtr newCap newBuf (xs ++ [zeroVal])) ∗
    (if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod4ZeroEmplaceBackSpec

/-- V2 `CallSpec` (1 GPR arg, void return) corresponding to `vecPod4ZeroEmplaceBackSpec`. -/
@[expose] def vecPod4ZeroEmplaceBackCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (vecPod4ZeroEmplaceBackSpec elemRep block allocPre allocMid allocPost
      closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
      newStack deleteStack)

end -- public section

/-! ## 6. Private V5 Environment & `MidProg` Proof for 0-Arg Zero-Init `emplace_back()` -/

private def zeroEmplace4Prog : MidProg :=
  MidProg.add MidProg.empty 3 { fn := vecPod4ZeroEmplaceBack_l2, cc := 0 }

private theorem zeroEmplace4_cc0 :
    vecPod4ZeroEmplaceBack_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem zeroEmplace4_cc1 :
    vecPod4ZeroEmplaceBack_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem zeroEmplace4_cc2 :
    vecPod4ZeroEmplaceBack_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem zeroEmplace4_cc3 :
    vecPod4ZeroEmplaceBack_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem zeroEmplace4_cc_eq :
    vecPod4ZeroEmplaceBack_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem zeroEmplace4_frame_eq :
    vecPod4ZeroEmplaceBack_hints.frameSize = 80 := by decide

private theorem zeroEmplace4_noTls :
    fnUsesTlsBase vecPod4ZeroEmplaceBack_l1 = false := by decide

private theorem zeroEmplace4_liveOffsets_check :
    vecPod4ZeroEmplaceBackCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecPod4ZeroEmplaceBack_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x6c || r.offset == 0x8c || r.offset == 0xa4
        else true
      else true) = true := by
  decide

private theorem zeroEmplace4_pull_liveVeneers_deadAgnostic {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isVecPod4ZeroEmplaceBackDeadAgnosticAtom real = true) :
    VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod4ZeroEmplaceBackCanonAtom vecPod4ZeroEmplaceBack_hints
        (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id
          (real.relocs.getD 3 vecPod4DummyReloc)
          (real.relocs.getD 4 vecPod4DummyReloc)) := by
  unfold isVecPod4ZeroEmplaceBackDeadAgnosticAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hLen⟩, hR0⟩, hR1⟩, hR2⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hMatch
  rcases hEq : real.relocs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩⟩
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp only [hEq, List.getD_cons_zero, List.getD_cons_succ] at hR0 hR1 hR2 ⊢
    subst hR0; subst hR1; subst hR2
    unfold VecPod4ZeroEmplaceBackLiveVeneersLoaded AtomLiveVeneersLoaded
    refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
    refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
    have hAll := List.all_eq_true.mp zeroEmplace4_liveOffsets_check r hMem
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hKind with h | h <;> simp [h]
    have hl : vecPod4ZeroEmplaceBack_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
      rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
      exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
    simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
    have hElim : ∀ (r' : RelocSite), r' ∈ real.relocs →
        (r'.kind = .call26 ∨ r'.kind = .jump26) →
        (r'.offset = 0x6c ∨ r'.offset = 0x8c ∨ r'.offset = 0xa4) →
        pl.veneerAt real.id r'.offset = some v →
        (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
          ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
           (r0.offset = 0x6c ∨ r0.offset = 0x8c ∨ r0.offset = 0xa4) ∧
           pl.veneerAt real.id r0.offset = some v0⌝ -∗
          (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
        (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r'.target r'.addend)) := by
      intro r' hM hK hO hV
      exact Entails.trans (Entails.trans (sepForall_elim _ r') (sepForall_elim _ v))
        (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hM, hK, hO, hV⟩)) (sepImp_mp _ _)))
    have hIdEq : vecPod4ZeroEmplaceBackCanonAtom.id = canonVecPod4ZeroEmplaceBackId := rfl
    rw [hIdEq, vecPod4DeadRelocPlacement_veneerAt] at hVen
    simp only [vecPod4ZeroEmplaceBackCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl <;> dsimp only [] at hAll hVen ⊢
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id r3 r4).resolveTarget (.sym "_Znwm" false) 0 =
          pl.resolveTarget (.sym "_Znwm" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0x6c, kind := .call26, target := .sym "_Znwm" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) (Or.inl rfl) hVen
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id r3 r4).resolveTarget (.sym "memcpy" false) 0 =
          pl.resolveTarget (.sym "memcpy" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0x8c, kind := .call26, target := .sym "memcpy" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) (Or.inr (Or.inl rfl)) hVen
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id r3 r4).resolveTarget (.sym "_ZdlPvm" false) 0 =
          pl.resolveTarget (.sym "_ZdlPvm" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0xa4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) (Or.inr (Or.inr rfl)) hVen
    · omega
    · omega
  · simp [hEq] at hLen

private def zeroEmplace4Ext (pl : LinkPlacement) (entry : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (emplace4SymAddr pl entry) vecPod4ZeroEmplaceBack_ccTable
  let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1 (newV4Spec4 1 allocPre allocMid block reqBytes)
  let e2 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e1 1 2 (memcpyV4Spec4 2 slice)
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall e2 2 3 (delV4Spec4 3 allocMid allocPost block cap oldBuf)

private theorem zeroEmplace4_raw_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entry : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (hOldLen : oldBytes.length = 4 * len)
    (hLenLe : len ≤ cap) (hCapLt : vecPod4NewCap cap len < 2 ^ 61)
    (hCap0 : cap = 0 → oldBuf = 0#64)
    (hCapNz : cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 4 * cap ≤ 2 ^ 64) :
    (ptsToU64 closurePtr dqClos endSlotPtr ∗
      ptsToU64 (closurePtr + 8#64) dqClos vecPtr ∗
      ptsToU64 endSlotPtr .full oldEndVal ∗
      ptsToU64 vecPtr .full oldBuf ∗
      ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (4 * len)) ∗
      ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (4 * cap)) ∗
      ptsTo oldBuf .full oldBytes ∗
      ptsToUninit (oldBuf + BitVec.ofNat 64 (4 * len)) (4 * (cap - len)) ∗
      (if cap = 0 then emp else block oldBuf (4 * cap)) ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased zeroEmplace4Prog
        (zeroEmplace4Ext pl entry allocPre allocMid allocPost block
          (4 * vecPod4NewCap cap len) oldBytes cap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 [.int .w64 closurePtr]
        (fun rets =>
          match rets with
          | [] =>
            let newCap := vecPod4NewCap cap len
            ptsToU64 closurePtr dqClos endSlotPtr ∗
            ptsToU64 (closurePtr + 8#64) dqClos vecPtr ∗
            (∃ₛ newBuf : BitVec 64,
              ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + 4 * newCap < 2 ^ 63⌝ ∗
              ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
              ptsToU64 vecPtr .full newBuf ∗
              ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
              ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (4 * newCap)) ∗
              ptsTo newBuf .full (oldBytes ++ [0#8, 0#8, 0#8, 0#8]) ∗
              ptsToUninit (newBuf + BitVec.ofNat 64 (4 * (len + 1))) (4 * (newCap - (len + 1))) ∗
              block newBuf (4 * newCap)) ∗
            (if cap = 0 then allocMid else allocPost)
          | _ => ⌜False⌝) := by
  prog_inline
  intro ab _
  obtain ⟨hAsr2, hOvf1⟩ := emplace4_arith_len (oldBuf := oldBuf) hCapLt
  obtain ⟨hAsr1, hCapLtMax, hSelCap, hOvf2, hShl2⟩ := emplace4_arith_cap (oldBuf := oldBuf) hCapLt
  prog_steps_block
  rw [hAsr2, hOvf1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hAsr1, bv64_ofNat_add1_4, bv64_add_sub_cancel4 oldBuf (BitVec.ofNat 64 (4 * cap)),
    hCapLtMax]
  simp only [↓reduceIte]
  rw [hSelCap, hOvf2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hShl2]
  prog_ext_call! => newBuf
  ipm enter as [[pure hNewBnd, hNewUninit, hNewBlk, hAllocMid], hRest]
  rcases hNewBnd with ⟨hNewNe, hNewLt63⟩
  let newCap := vecPod4NewCap cap len
  have hNewCapGe : len + 1 ≤ newCap := Nat.le_max_right _ _
  have hLenLt61 : len < 2 ^ 61 := by
    have : len + 1 < 2 ^ 61 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
    omega
  have hLenToNat : (BitVec.ofNat 64 (4 * len)).toNat = 4 * len := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hSplitNew : ptsToUninit newBuf (4 * newCap) =
      (ptsToUninit newBuf (BitVec.ofNat 64 (4 * len)).toNat ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (4 * len)) 4 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (4 * (len + 1))) (4 * (newCap - (len + 1)))) := by
    rw [hLenToNat]
    have h1 := ptsToUninit_add (addr := newBuf) (m := 4 * len)
      (n := 4 + 4 * (newCap - (len + 1))) (by omega)
    have h2 := ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (4 * len))
      (m := 4) (n := 4 * (newCap - (len + 1))) (by omega)
    have hSum : 4 * len + (4 + 4 * (newCap - (len + 1))) = 4 * newCap := by omega
    have hAdd : newBuf + BitVec.ofNat 64 (4 * len) + BitVec.ofNat 64 4 =
        newBuf + BitVec.ofNat 64 (4 * (len + 1)) :=
      bv64_newBuf_add4 newBuf len
    rw [hSum] at h1
    rw [hAdd] at h2
    rw [h1, h2]
  ipm have [hNewPre, hNewSlot, hNewSpare] consuming hNewUninit by (Entails.of_eq hSplitNew)
  ipm exit
  rw [bv64_add_sub_cancel4 oldBuf (BitVec.ofNat 64 (4 * len))]
  prog_steps_block
  have hZeroEnc : Val.encodeLE .w32 (.int .w32 0#32) = [0#8, 0#8, 0#8, 0#8] := by decide
  rw [hZeroEnc,
    bv64_newBuf_sub_cancel4 newBuf len hLenLt61,
    bv64_newBuf_add4 newBuf len]
  have hOldBnd : oldBuf.toNat + 4 * len ≤ 2 ^ 64 := by
    by_cases h0 : cap = 0
    · have hlen0 : len = 0 := by omega
      have hbuf0 := hCap0 h0
      subst hlen0; subst hbuf0; simp
    · obtain ⟨_, hle64⟩ := hCapNz h0
      have : 4 * len ≤ 4 * cap := Nat.mul_le_mul_left 4 hLenLe
      omega
  have hMcPre :
      oldBytes.length = (BitVec.ofNat 64 (4 * len)).toNat ∧
      newBuf.toNat + (BitVec.ofNat 64 (4 * len)).toNat ≤ 2 ^ 64 ∧
      oldBuf.toNat + (BitVec.ofNat 64 (4 * len)).toNat ≤ 2 ^ 64 := by
    rw [hLenToNat, hOldLen]
    exact ⟨rfl, by omega, hOldBnd⟩
  prog_ext_call! => _mcRet
  prog_steps_block
  have hMergeNew :
      (ptsTo newBuf .full oldBytes ∗
        ptsTo (newBuf + BitVec.ofNat 64 (4 * len)) .full [0#8, 0#8, 0#8, 0#8]) ⊢
      ptsTo newBuf .full (oldBytes ++ [0#8, 0#8, 0#8, 0#8]) := by
    have hApp := ptsTo_append (addr := newBuf) (dq := .full)
      (bs1 := oldBytes) (bs2 := [0#8, 0#8, 0#8, 0#8])
      (by simp [hOldLen]; omega)
    rw [hOldLen] at hApp
    exact Entails.of_eq hApp.symm
  have hEndEq : ptsTo endSlotPtr .full (leBytes64 (newBuf + BitVec.ofNat 64 (4 * (len + 1)))) =
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) := rfl
  have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
  have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (4 * (len + 1)))) =
      ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) := rfl
  have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (4 * newCap))) =
      ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (4 * newCap)) := rfl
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
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (sepExists_intro _ newBuf))))
    have hPureNew : newBuf ≠ 0#64 ∧ newBuf.toNat + 4 * vecPod4NewCap 0 0 < 2 ^ 63 :=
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
        (ptsToUninit oldBuf (4 * len) ∗
          ptsToUninit (oldBuf + BitVec.ofNat 64 (4 * len)) (4 * (cap - len))) =
        ptsToUninit oldBuf (4 * cap) := by
      have h1 := ptsToUninit_add (addr := oldBuf) (m := 4 * len)
        (n := 4 * (cap - len)) (by omega)
      have hSum : 4 * len + 4 * (cap - len) = 4 * cap := by omega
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
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (sepExists_intro _ newBuf))))
    have hPureNew : newBuf ≠ 0#64 ∧ newBuf.toNat + 4 * vecPod4NewCap cap len < 2 ^ 63 :=
      ⟨hNewNe, hNewLt63⟩
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo newBuf .full oldBytes ∗
            ptsTo (newBuf + BitVec.ofNat 64 (4 * len)) .full [0#8, 0#8, 0#8, 0#8]) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hMergeNew) ?_
    ipm enter
    ipm frame!

private theorem zeroEmplace4Ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block reqBytes newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full slice))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    Arm64ExtSound onExit ctx
      (zeroEmplace4Ext pl entry allocPre allocMid allocPost block reqBytes slice cap oldBuf)
      (emplace4StackOf newStack deleteStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (emplace4SymAddr pl entry) vecPod4ZeroEmplaceBack_ccTable)
      (emplace4StackOf newStack deleteStack) .sysv :=
    arm64ExtSound_empty (emplace4SymAddr pl entry) vecPod4ZeroEmplaceBack_ccTable
      (emplace4StackOf newStack deleteStack)
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (newV4Spec4 1 allocPre allocMid block reqBytes)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hnew
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, newV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, vecPod4NewSpec]
      exact Entails.rfl
    · intro _ rb' _
      dsimp only [V4CallSpec.toCallSpec, newV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod4NewSpec]
      exact Entails.rfl
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := newV4Spec4 1 allocPre allocMid block reqBytes)
    zeroEmplace4_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  have hMcFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyV4Spec4 2 slice)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hmemcpy
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
    · intro rb rb' _
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
  have h2 := arm64ExtSound_withCall h1 (sym := 1) (ccId := 2)
    (spec := memcpyV4Spec4 2 slice)
    zeroEmplace4_cc2
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega))
    hMcFn
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (delV4Spec4 3 allocMid allocPost block cap oldBuf)) := by
    by_cases h0c : cap = 0
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, delV4Spec4, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hne, _, _, _⟩
      exact (hne h0c).elim
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hdel h0c)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, delV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, vecPod4DeleteSpec]
        exact pure_sepConj_elim_left fun ⟨_, h1, h2, h3⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, delV4Spec4, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod4DeleteSpec]
        exact Entails.rfl
  exact arm64ExtSound_withCall h2 (sym := 2) (ccId := 3)
    (spec := delV4Spec4 3 allocMid allocPost block cap oldBuf)
    zeroEmplace4_cc3
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 deleteStack .sysv (by omega) (by omega))
    hDelFn

private theorem zeroEmplace4_lower_liveVeneers_deadAgnostic {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom}
    (envCtx : Arm64EnvCtx) (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      vecPod4ZeroEmplaceBack_ccTable.lookup cId = some c →
      callConvToCallSig? c (emplace4StackOf newStack deleteStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (emplace4SymAddr pl (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 1 0 0 0 false) (80 + Nat.max newStack deleteStack) .sysv
      vecPod4ZeroEmplaceBack_l2 := by
  let r3 := real.relocs.getD 3 vecPod4DummyReloc
  let r4 := real.relocs.getD 4 vecPod4DummyReloc
  let pl' := vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id r3 r4
  have hCode' : ctx ⊢ CodeAtomLoaded vecPod4ZeroEmplaceBackCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod4ZeroEmplaceBackDeadAgnostic_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecPod4ZeroEmplaceBackCanonAtom
      vecPod4ZeroEmplaceBack_hints pl' :=
    Entails.trans hVenLive (zeroEmplace4_pull_liveVeneers_deadAgnostic hMatch)
  let stackOf := emplace4StackOf newStack deleteStack
  have hStackLe : ∀ d ∈ vecPod4ZeroEmplaceBack_hints.callees,
      stackOf d.sym ≤ Nat.max newStack deleteStack := by
    intro d hd
    simp only [vecPod4ZeroEmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_max_right _ _
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    vecPod4ZeroEmplaceBackCanonAtom pl' ctx
    vecPod4ZeroEmplaceBack_ccTable vecPod4ZeroEmplaceBack_cc
    vecPod4ZeroEmplaceBack_hints vecPod4ZeroEmplaceBack_l1 envCtx
    (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) zeroEmplace4_noTls hCode' hVen'
    vecPod4ZeroEmplaceBack_atom_ok hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [vecPod4ZeroEmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl.symAddr "_Znwm"
          rw [BitVec.add_zero]
          exact vecPod4DeadRelocPlacement_symAddr_new pl canonVecPod4ZeroEmplaceBackId real.id r3 r4
        simpa [emplace4SymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by
          change pl'.symAddr "memcpy" + 0#64 = pl.symAddr "memcpy"
          rw [BitVec.add_zero]
          exact vecPod4DeadRelocPlacement_symAddr_memcpy pl canonVecPod4ZeroEmplaceBackId real.id r3 r4
        simpa [emplace4SymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = pl.symAddr "_ZdlPvm" := by
          change pl'.symAddr "_ZdlPvm" + 0#64 = pl.symAddr "_ZdlPvm"
          rw [BitVec.add_zero]
          exact vecPod4DeadRelocPlacement_symAddr_delete pl canonVecPod4ZeroEmplaceBackId real.id r3 r4
        simpa [emplace4SymAddr, hSym] using hSpec)
  have hLo2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := vecPod4ZeroEmplaceBack_l2)
    (fnLo := vecPod4ZeroEmplaceBack_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecPod4ZeroEmplaceBack_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1).forget
  have hEntryEq : pl'.atomAddr vecPod4ZeroEmplaceBackCanonAtom.id = pl.atomAddr real.id :=
    vecPod4DeadRelocPlacement_atomAddr pl canonVecPod4ZeroEmplaceBackId real.id r3 r4
  simpa only [hEntryEq, zeroEmplace4_cc_eq, zeroEmplace4_frame_eq] using hLo2

/-! ## 7. Public 0-Arg Zero-Init `emplace_back()` Theorems (Raw, `CxxVecAtPtr`, & `CxxAbiIface`) -/

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` (raw 24-byte header) for any LLVM 22 4-byte POD
    `std::__1::vector<T>::emplace_back()` 0-arg zero-initializing slow-path growth lambda matching
    `isVecPod4ZeroEmplaceBackDeadAgnosticAtom`, requiring only live-site veneers (`0x6c`, `0x8c`,
    `0xa4`). -/
theorem libcxx_vecPod4_zero_emplace_back_deadAgnostic_raw_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4ZeroEmplaceBackRawCallSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal
        newStack deleteStack) := by
  let entry := pl.atomAddr real.id
  let ext := zeroEmplace4Ext pl entry allocPre allocMid allocPost block
    (4 * vecPod4NewCap cap len) oldBytes cap oldBuf
  let stackOf := emplace4StackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    zeroEmplace4Ext_sound allocPre allocMid allocPost block
      (4 * vecPod4NewCap cap len) oldBytes cap oldBuf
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
        (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv vecPod4ZeroEmplaceBack_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact zeroEmplace4_lower_liveVeneers_deadAgnostic envCtx newStack deleteStack hMatch hCode
      hVenLive hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max newStack deleteStack)
    (fn := vecPod4ZeroEmplaceBack_l2)
    (spec := vecPod4ZeroEmplaceBackRawCallSpec block allocPre allocMid allocPost
      closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal
      newStack deleteStack)
    hExt zeroEmplace4_cc0 rfl (by simp [stackOf, emplace4StackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecPod4ZeroEmplaceBackRawCallSpec,
    CallSpec.ofAbiSpec, vecPod4ZeroEmplaceBackRawSpec]
  refine matchGprList_elim 1 args _
    (fun a => wpProgCall arm64V4Arch .erased zeroEmplace4Prog ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 1 a fun _ => matchGprList 0 rets fun _ =>
        let newCap := vecPod4NewCap cap len
        ptsToU64 closurePtr dqClos endSlotPtr ∗
        ptsToU64 (closurePtr + 8#64) dqClos vecPtr ∗
        (∃ₛ newBuf : BitVec 64,
          ⌜newBuf ≠ 0#64 ∧ newBuf.toNat + 4 * newCap < 2 ^ 63⌝ ∗
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
          ptsToU64 vecPtr .full newBuf ∗
          ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (4 * (len + 1))) ∗
          ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (4 * newCap)) ∗
          ptsTo newBuf .full (oldBytes ++ [0#8, 0#8, 0#8, 0#8]) ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (4 * (len + 1))) (4 * (newCap - (len + 1))) ∗
          block newBuf (4 * newCap)) ∗
        (if cap = 0 then allocMid else allocPost)))
    fun vals hVals => ?_
  rcases vals with _ | ⟨x0, _ | _⟩ <;> try simp at hVals
  dsimp only [matchGprList, CallSig.c]
  rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
  dsimp only [CallSig.regsOfVals, RegLoc.write, writeGpr8, AbiVal.as64, List.map]
  refine pure_sepConj_elim_left fun ⟨hx0, hOldLen, hLenLe, hCapLt, hCap0, hCapNz⟩ => ?_
  subst x0
  dsimp only [matchGprList]
  have hPostEq : ∀ P : SepProp, (fun rets => matchGprList 0 rets fun _ => P) =
      (fun rets => match rets with | [] => P | _ => ⌜False⌝) := fun P =>
    funext fun r => by cases r <;> rfl
  rw [hPostEq]
  exact zeroEmplace4_raw_wp block allocPre allocMid allocPost closurePtr endSlotPtr vecPtr
    dqClos len cap oldBuf oldBytes oldEndVal
    hOldLen hLenLe hCapLt hCap0 hCapNz

/-- Dead-reloc-agnostic `AbiCallOk` wrapper for 0-arg zero-init `emplace_back()` (raw 24-byte
    header, live-only veneers). -/
theorem libcxx_vecPod4_zero_emplace_back_deadAgnostic_raw_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4ZeroEmplaceBackRawSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal
        newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0) (sn := 80 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod4_zero_emplace_back_deadAgnostic_raw_liveVeneers_fnSpecAt block allocPre allocMid
      allocPost closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal
      newStack deleteStack hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` (raw 24-byte header) for 0-arg zero-init
    `emplace_back()` matching `isVecPod4ZeroEmplaceBackAtom`, requiring only live-site veneers. -/
theorem libcxx_vecPod4_zero_emplace_back_raw_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4ZeroEmplaceBackRawCallSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod4_zero_emplace_back_deadAgnostic_raw_liveVeneers_fnSpecAt block allocPre allocMid
    allocPost closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal
    newStack deleteStack
    (isVecPod4ZeroEmplaceBackDeadAgnosticAtom_of_exact hMatch) hCode hVenLive hnew hmemcpy hdel

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` (raw 24-byte header, live-only veneers). -/
theorem libcxx_vecPod4_zero_emplace_back_raw_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4ZeroEmplaceBackRawSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod4_zero_emplace_back_deadAgnostic_raw_liveVeneers_abi_ok block allocPre allocMid
    allocPost closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal
    newStack deleteStack
    (isVecPod4ZeroEmplaceBackDeadAgnosticAtom_of_exact hMatch) hCode hVenLive hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod4_zero_emplace_back_raw_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod4_zero_emplace_back_raw_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4ZeroEmplaceBackRawCallSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod4_zero_emplace_back_raw_liveVeneers_fnSpecAt block allocPre allocMid allocPost
    closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod4ZeroEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod4_zero_emplace_back_raw_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod4_zero_emplace_back_raw_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (len cap : Nat) (oldBuf : BitVec 64)
    (oldBytes : List (BitVec 8)) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap len) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full oldBytes))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4ZeroEmplaceBackRawSpec block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod4_zero_emplace_back_raw_liveVeneers_abi_ok block allocPre allocMid allocPost
    closurePtr endSlotPtr vecPtr dqClos len cap oldBuf oldBytes oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod4ZeroEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` over `CxxVecAtPtr` for 0-arg zero-init
    `emplace_back()` matching `isVecPod4ZeroEmplaceBackDeadAgnosticAtom`, for any `zeroVal : α`
    satisfying `elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8]`. -/
theorem libcxx_vecPod4_zero_emplace_back_deadAgnostic_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4ZeroEmplaceBackSpec elemRep block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        newStack deleteStack) := by
  have hRaw := libcxx_vecPod4_zero_emplace_back_deadAgnostic_raw_liveVeneers_abi_ok
    block allocPre allocMid allocPost closurePtr endSlotPtr vecPtr
    dqClos xs.length cap oldBuf (xs.flatMap elemBytes) oldEndVal
    newStack deleteStack hMatch hCode hVenLive hnew hmemcpy hdel
  have hFrame := AbiCallOk.frame
    (⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝) hRaw
  refine AbiCallOk.conseq
    (spec := (vecPod4ZeroEmplaceBackRawSpec block allocPre allocMid allocPost
      closurePtr endSlotPtr vecPtr dqClos xs.length cap oldBuf
      (xs.flatMap elemBytes) oldEndVal newStack deleteStack).frame
      ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝)
    (spec' := vecPod4ZeroEmplaceBackSpec elemRep block allocPre allocMid allocPost
      closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
      newStack deleteStack)
    (Nat.le_refl _) ?_ ?_ hFrame
  · intro rb
    dsimp only [vecPod4ZeroEmplaceBackSpec, AbiSpec.frame, vecPod4ZeroEmplaceBackRawSpec]
    unfold CxxVecAtPtr CxxVecBufOwn
    refine pure_sepConj_elim_left fun ⟨hx0, hCapLt⟩ => ?_
    by_cases h0 : cap = 0
    · subst h0
      simp only [↓reduceIte]
      ipm enter as [hC0, hC8, hEnd, [pure hVec, hB, hE, hC, pure hBuf0], hAlloc]
      rcases hBuf0 with ⟨hxs0, hbuf0⟩
      subst hxs0; subst hbuf0
      ipm exit
      simp only [List.length_nil, List.flatMap_nil, Nat.mul_zero, Nat.sub_self,
        BitVec.add_zero, ptsTo_nil, ptsToUninit_zero]
      refine pure_sepConj_intro_right hVec (pure_sepConj_intro_left
        ⟨hx0, trivial, Nat.le_refl 0, hCapLt, fun _ => trivial, fun h => (h rfl).elim⟩ ?_)
      ipm enter
      ipm frame!
    · simp only [h0, ↓reduceIte]
      ipm enter as [hC0, hC8, hEnd, [pure hVec, hB, hE, hC, [pure hBufNz, hElems, hSpare, hBlk]], hAlloc]
      rcases hBufNz with ⟨hLenLe, hOldNe, hOldLt63⟩
      have hTo : CxxElemsAt 4 elemRep oldBuf xs ⊢ ptsTo oldBuf .full (xs.flatMap elemBytes) :=
        cxxElemsAt_pod4_to_ptsTo hElemLen hElemTo oldBuf xs (by
          have : 4 * xs.length ≤ 4 * cap := Nat.mul_le_mul_left 4 hLenLe
          omega)
      ipm have hPts consuming hElems by hTo
      ipm exit
      refine pure_sepConj_intro_right hVec (pure_sepConj_intro_left
        ⟨hx0, flatMap_length_pod4 hElemLen xs, hLenLe, hCapLt,
          fun h => h.elim, fun _ => ⟨hOldNe, by omega⟩⟩ ?_)
      ipm enter
      ipm frame!
  · intro rb rb'
    dsimp only [vecPod4ZeroEmplaceBackSpec, AbiSpec.frame, vecPod4ZeroEmplaceBackRawSpec]
    ipm enter as [[hC0, hC8, [exists newBuf, [pure hNewBnd, hEnd, hB, hE, hC, hPts, hSpare, hBlk]], hAlloc], pure hVec]
    rcases hNewBnd with ⟨hNewNe, hNewLt63⟩
    have hNewCapGe : xs.length + 1 ≤ vecPod4NewCap cap xs.length := Nat.le_max_right _ _
    have hNewCapNe : vecPod4NewCap cap xs.length ≠ 0 := by omega
    have hFm : (xs ++ [zeroVal]).flatMap elemBytes =
        xs.flatMap elemBytes ++ [0#8, 0#8, 0#8, 0#8] := by
      simp [hZero]
    have hFrom : ptsTo newBuf .full (xs.flatMap elemBytes ++ [0#8, 0#8, 0#8, 0#8]) ⊢
        CxxElemsAt 4 elemRep newBuf (xs ++ [zeroVal]) := by
      rw [← hFm]
      exact ptsTo_to_cxxElemsAt_pod4 hElemLen hElemFrom newBuf (xs ++ [zeroVal]) (by
        simp only [List.length_append, List.length_singleton]
        have : 4 * (xs.length + 1) ≤ 4 * vecPod4NewCap cap xs.length :=
          Nat.mul_le_mul_left 4 hNewCapGe
        omega)
    ipm have hElems consuming hPts by hFrom
    ipm exit
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (sepExists_intro _ newBuf))))
    unfold CxxVecAtPtr CxxVecBufOwn
    simp only [hNewCapNe, ↓reduceIte, List.length_append, List.length_singleton]
    have hBufPure : xs.length + 1 ≤ vecPod4NewCap cap xs.length ∧ newBuf ≠ 0#64 ∧
        newBuf.toNat + 4 * vecPod4NewCap cap xs.length < 2 ^ 63 :=
      ⟨hNewCapGe, hNewNe, hNewLt63⟩
    ipm enter
    ipm frame!

/-- Dead-reloc-agnostic `FnSpecAt` wrapper over `CxxVecAtPtr` for 0-arg zero-init `emplace_back()`. -/
theorem libcxx_vecPod4_zero_emplace_back_deadAgnostic_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4ZeroEmplaceBackCallSpec elemRep block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        newStack deleteStack) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (libcxx_vecPod4_zero_emplace_back_deadAgnostic_liveVeneers_abi_ok elemRep elemBytes hElemLen
      hElemTo hElemFrom block allocPre allocMid allocPost closurePtr endSlotPtr vecPtr dqClos cap
      oldBuf xs zeroVal hZero oldEndVal newStack deleteStack hMatch hCode hVenLive hnew hmemcpy
      hdel)

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` over `CxxVecAtPtr` for 0-arg zero-init
    `emplace_back()` (live-only veneers). -/
theorem libcxx_vecPod4_zero_emplace_back_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4ZeroEmplaceBackSpec elemRep block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod4_zero_emplace_back_deadAgnostic_liveVeneers_abi_ok elemRep elemBytes hElemLen
    hElemTo hElemFrom block allocPre allocMid allocPost closurePtr endSlotPtr vecPtr dqClos cap
    oldBuf xs zeroVal hZero oldEndVal newStack deleteStack
    (isVecPod4ZeroEmplaceBackDeadAgnosticAtom_of_exact hMatch) hCode hVenLive hnew hmemcpy hdel

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` over `CxxVecAtPtr` for 0-arg zero-init
    `emplace_back()` (live-only veneers). -/
theorem libcxx_vecPod4_zero_emplace_back_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4ZeroEmplaceBackCallSpec elemRep block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        newStack deleteStack) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (libcxx_vecPod4_zero_emplace_back_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo
      hElemFrom block allocPre allocMid allocPost closurePtr endSlotPtr vecPtr dqClos cap oldBuf
      xs zeroVal hZero oldEndVal newStack deleteStack hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod4_zero_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod4_zero_emplace_back_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4ZeroEmplaceBackCallSpec elemRep block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod4_zero_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo
    hElemFrom block allocPre allocMid allocPost closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs
    zeroVal hZero oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod4ZeroEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod4_zero_emplace_back_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod4_zero_emplace_back_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod4NewSpec allocPre allocMid block (4 * vecPod4NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod4DeleteSpec allocMid allocPost block oldBuf (4 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4ZeroEmplaceBackSpec elemRep block allocPre allocMid allocPost
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod4_zero_emplace_back_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal
    hZero oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod4ZeroEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Budgeted `CxxAbiIface` specialization of `vecPod4ZeroEmplaceBackSpec`. -/
@[expose] def vecPod4ZeroEmplaceBackCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  let reqBytes := 4 * vecPod4NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  vecPod4ZeroEmplaceBackSpec elemRep cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (4 * cap)) slotsMid)
    closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed

/-- V2 `CallSpec` corresponding to `vecPod4ZeroEmplaceBackCxxAbiSpec`. -/
@[expose] def vecPod4ZeroEmplaceBackCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecPod4ZeroEmplaceBackCxxAbiSpec cxx elemRep closurePtr endSlotPtr vecPtr
      dqClos cap oldBuf xs zeroVal oldEndVal physAvail slotsAvail)

/-- Dead-reloc-agnostic `CxxAbiIface` specialization of `vecPod4ZeroEmplaceBack` (`FnSpecAt`,
    live-only veneers). -/
theorem libcxx_vecPod4_zero_emplace_back_deadAgnostic_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4ZeroEmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4ZeroEmplaceBackCxxAbiCallSpec cxx elemRep
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        physAvail slotsAvail) := by
  let reqBytes := 4 * vecPod4NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  have hPos : 1 ≤ reqBytes := by
    have : xs.length + 1 ≤ vecPod4NewCap cap xs.length := Nat.le_max_right _ _
    dsimp only [reqBytes]; omega
  exact libcxx_vecPod4_zero_emplace_back_deadAgnostic_liveVeneers_fnSpecAt elemRep elemBytes
    hElemLen hElemTo hElemFrom cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (4 * cap)) slotsMid)
    closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal hZero oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed
    hMatch hCode hVenLive
    (cxxAbi_vecPod4New_ok cxx hCxx reqBytes physAvail slotsAvail hPos hMax hPhys hSlots)
    hmemcpy
    (fun _ => cxxAbi_vecPod4Delete_ok cxx hCxx oldBuf (4 * cap) physMid slotsMid)

/-- Dead-reloc-agnostic `CxxAbiIface` specialization of `vecPod4ZeroEmplaceBack` (`AbiCallOk`,
    live-only veneers). -/
theorem libcxx_vecPod4_zero_emplace_back_deadAgnostic_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4ZeroEmplaceBackDeadAgnosticAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4ZeroEmplaceBackCxxAbiSpec cxx elemRep
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod4_zero_emplace_back_deadAgnostic_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep
      elemBytes hElemLen hElemTo hElemFrom closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs
      zeroVal hZero oldEndVal physAvail slotsAvail hMax hPhys hSlots hMatch hCode hVenLive hmemcpy)

/-- `CxxAbiIface` specialization of `libcxx_vecPod4_zero_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod4_zero_emplace_back_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4ZeroEmplaceBackCxxAbiCallSpec cxx elemRep
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod4_zero_emplace_back_deadAgnostic_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep
    elemBytes hElemLen hElemTo hElemFrom closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal
    hZero oldEndVal physAvail slotsAvail hMax hPhys hSlots
    (isVecPod4ZeroEmplaceBackDeadAgnosticAtom_of_exact hMatch) hCode hVenLive hmemcpy

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` wrapper for `vecPod4ZeroEmplaceBackCanonAtom`. -/
theorem libcxx_vecPod4_zero_emplace_back_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod4ZeroEmplaceBackCxxAbiCallSpec cxx elemRep
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod4_zero_emplace_back_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal hZero
    oldEndVal physAvail slotsAvail hMax hPhys hSlots hMatch hCode
    (Entails.trans hVen vecPod4ZeroEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded) hmemcpy

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod4ZeroEmplaceBackCanonAtom` (live-only veneers). -/
theorem libcxx_vecPod4_zero_emplace_back_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod4ZeroEmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4ZeroEmplaceBackCxxAbiSpec cxx elemRep
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod4_zero_emplace_back_deadAgnostic_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep
    elemBytes hElemLen hElemTo hElemFrom closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal
    hZero oldEndVal physAvail slotsAvail hMax hPhys hSlots
    (isVecPod4ZeroEmplaceBackDeadAgnosticAtom_of_exact hMatch) hCode hVenLive hmemcpy

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod4ZeroEmplaceBackCanonAtom` (`AtomVeneersLoaded`). -/
theorem libcxx_vecPod4_zero_emplace_back_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 4)
    (hElemTo : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 4 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr vecPtr : BitVec 64)
    (dqClos : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (zeroVal : α) (hZero : elemBytes zeroVal = [0#8, 0#8, 0#8, 0#8])
    (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 4 * vecPod4NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (4 * vecPod4NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (4 * vecPod4NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod4ZeroEmplaceBackCxxAbiSpec cxx elemRep
        closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod4_zero_emplace_back_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr vecPtr dqClos cap oldBuf xs zeroVal hZero
    oldEndVal physAvail slotsAvail hMax hPhys hSlots hMatch hCode
    (Entails.trans hVen vecPod4ZeroEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded) hmemcpy

end -- public section

end VerifiedLibraries.Libcxx.Vector
