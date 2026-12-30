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
import VerifiedLibraries.Libcxx.Generated.VecPod32EmplaceBackDecomp
import VerifiedLibraries.Libcxx.Generated.VecPod32PairEmplaceBackSlowDecomp
import VerifiedLibraries.Libcxx.Generated.VecPod32PairEmplaceBackDecomp

/-!
# LLVM 22 `libc++` 32-Byte POD `std::__1::vector<T>` Growth & `emplace_back` Proofs

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs for arbitrary 32-byte
trivially-copyable POD element types `α` over `CxxVecAt` / `CxxVecAtPtr` + `CxxElemsAt`:

1. **`vecPod32EmplaceBackCanonAtom`** (`220` B / `55` insns, `isVecPod32EmplaceBackAtom`):
   1-argument 32-byte POD slow-path growth lambda (`24`-byte closure
   `{ T** __end_slot; const T* __arg; vector<T>* __this; }`), proved via ProofLib V5 Tier 0
   (`MidProg`) over `VecPod32EmplaceBackDecomp`. Parameterized over arbitrary allocator predicates
   `(block, allocPre, allocMid, allocPost)` and arbitrary `_Znwm`, `memcpy`, and `_ZdlPvm`
   contracts, supporting live-only veneers (`0x70`, `0x98`, `0xb0`; dead throw sites `0xd4`, `0xd8`
   unconstrained) plus `AtomVeneersLoaded` and `CxxAbiIface` specializations.
2. **`vecPod32PairEmplaceBackSlowCanonAtom`** (`236` B / `59` insns,
   `isVecPod32PairEmplaceBackSlowAtom`):
   2-argument `std::pair<Pod16, Pod16>` slow-path growth lambda (`32`-byte closure
   `{ pair** __end_slot; const Pod16* __first; const Pod16* __second; vector* __this; }`), proved
   via ProofLib V5 Tier 0 (`MidProg`) over `VecPod32PairEmplaceBackSlowDecomp`, supporting live-only
   veneers (`0x74`, `0xa4`, `0xbc`; dead throw sites `0xe4`, `0xe8` unconstrained) plus
   `AtomVeneersLoaded` and `CxxAbiIface` specializations.
3. **`vecPod32PairEmplaceBackCanonAtom`** (`108` B / `27` insns, `isVecPod32PairEmplaceBackAtom`):
   2-argument `std::__1::vector<std::pair<Pod16, Pod16>>::emplace_back(const Pod16&, const Pod16&)`
   fast+slow wrapper returning `T&` in `x0`, proved via ProofLib V5 Tier 0 (`MidProg`) over
   `VecPod32PairEmplaceBackDecomp`, exporting slow-hook-parametric, bundled, and `CxxAbiIface`
   end-to-end theorems.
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
open VerifiedLibraries.Libcxx.Generated.VecPod32EmplaceBackDecomp
open VerifiedLibraries.Libcxx.Generated.VecPod32PairEmplaceBackSlowDecomp
open VerifiedLibraries.Libcxx.Generated.VecPod32PairEmplaceBackDecomp

/-! ## 1. Growth Capacity, Flat-POD Element Representation, & Live Veneers -/

public section

/-- New element capacity chosen by LLVM 22 `libc++` 32-byte POD `std::vector<T>::emplace_back`
    slow-path growth (`max (2 * cap) (len + 1)`). -/
@[expose] def vecPod32NewCap (cap len : Nat) : Nat :=
  Nat.max (2 * cap) (len + 1)

/-- New element capacity chosen when `std::vector<T>::emplace_back` enters the slow path
    (`cap = len`, giving `1` when `len = 0` and `2 * len` when `len > 0`). -/
@[expose] def vecPod32EmplaceGrowCap (len : Nat) : Nat :=
  vecPod32NewCap len len

/-- Canonical 32-byte flat-POD element representation backed by `elemBytes : α → List (BitVec 8)`. -/
@[expose] def pod32ElemRep {α : Type} (elemBytes : α → List (BitVec 8))
    (p : BitVec 64) (a : α) : SepProp :=
  ptsTo p .full (elemBytes a)

theorem flatMap_length_pod32 {α : Type} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 32) (xs : List α) :
    (xs.flatMap elemBytes).length = 32 * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.length_append, hLen x, ih, List.length_cons]
      omega

/-- Collapse a 32-byte POD `CxxElemsAt 32 elemRep` array into a single contiguous `ptsTo` slice. -/
theorem cxxElemsAt_pod32_to_ptsTo {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 32)
    (hTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (ptr : BitVec 64) (xs : List α) (hbnd : ptr.toNat + 32 * xs.length ≤ 2 ^ 64) :
    CxxElemsAt 32 elemRep ptr xs ⊢ ptsTo ptr .full (xs.flatMap elemBytes) := by
  induction xs generalizing ptr with
  | nil =>
      simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]
      exact Entails.rfl
  | cons x rest ih =>
      simp only [List.length_cons] at hbnd
      simp only [CxxElemsAt, List.flatMap_cons]
      have hRest : CxxElemsAt 32 elemRep (ptr + BitVec.ofNat 64 32) rest ⊢
          ptsTo (ptr + BitVec.ofNat 64 32) .full (rest.flatMap elemBytes) := by
        cases rest with
        | nil => simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]; exact Entails.rfl
        | cons y ys =>
            refine ih (ptr + BitVec.ofNat 64 32) ?_
            simp only [List.length_cons] at hbnd ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 32 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            omega
      refine Entails.trans (sepConj_mono (hTo ptr x (by omega)) hRest) ?_
      have hApp := ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := elemBytes x) (bs2 := rest.flatMap elemBytes)
        (by rw [hLen x, flatMap_length_pod32 hLen]; omega)
      rw [hLen x] at hApp
      exact Entails.of_eq hApp.symm

/-- Expand a contiguous `ptsTo` byte slice into a 32-byte POD `CxxElemsAt 32 elemRep` array. -/
theorem ptsTo_to_cxxElemsAt_pod32 {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 32)
    (hFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (ptr : BitVec 64) (xs : List α) (hbnd : ptr.toNat + 32 * xs.length ≤ 2 ^ 64) :
    ptsTo ptr .full (xs.flatMap elemBytes) ⊢ CxxElemsAt 32 elemRep ptr xs := by
  induction xs generalizing ptr with
  | nil =>
      simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]
      exact Entails.rfl
  | cons x rest ih =>
      simp only [List.length_cons] at hbnd
      simp only [CxxElemsAt, List.flatMap_cons]
      have hApp := ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := elemBytes x) (bs2 := rest.flatMap elemBytes)
        (by rw [hLen x, flatMap_length_pod32 hLen]; omega)
      rw [hLen x] at hApp
      have hRest : ptsTo (ptr + BitVec.ofNat 64 32) .full (rest.flatMap elemBytes) ⊢
          CxxElemsAt 32 elemRep (ptr + BitVec.ofNat 64 32) rest := by
        cases rest with
        | nil => simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]; exact Entails.rfl
        | cons y ys =>
            refine ih (ptr + BitVec.ofNat 64 32) ?_
            simp only [List.length_cons] at hbnd ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 32 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            omega
      exact Entails.trans (Entails.of_eq hApp)
        (sepConj_mono (hFrom ptr x (by omega)) hRest)

/-- Persistent bundle asserting that any linker range-extension veneers at the live call sites
    (`0x70` `_Znwm`, `0x98` `memcpy`, `0xb0` `_ZdlPvm`) of a `vecPod32EmplaceBack` atom `real`
    are 4-byte aligned and loaded in executable memory. Dead throw sites (`0xd4`, `0xd8`) are
    unconstrained. -/
@[expose] def VecPod32EmplaceBackLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x70 ∨ r.offset = 0x98 ∨ r.offset = 0xb0) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecPod32EmplaceBackLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecPod32EmplaceBackLiveVeneersLoaded real pl) := by
  unfold VecPod32EmplaceBackLiveVeneersLoaded
  infer_instance

/-- Discharge `VecPod32EmplaceBackLiveVeneersLoaded` from `veneerAt = none` at the 3 live sites
    (`0x70`, `0x98`, `0xb0`), leaving dead throw offsets (`0xd4`, `0xd8`) unconstrained. -/
theorem vecPod32EmplaceBackLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h70 : pl.veneerAt real.id 0x70 = none)
    (h98 : pl.veneerAt real.id 0x98 = none)
    (hb0 : pl.veneerAt real.id 0xb0 = none) :
    emp ⊢ VecPod32EmplaceBackLiveVeneersLoaded real pl := by
  unfold VecPod32EmplaceBackLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h | h
  · rw [h, h70] at hVen; cases hVen
  · rw [h, h98] at hVen; cases hVen
  · rw [h, hb0] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `VecPod32EmplaceBackLiveVeneersLoaded real pl`. -/
theorem vecPod32EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecPod32EmplaceBackLiveVeneersLoaded real pl := by
  unfold AtomVeneersLoaded VecPod32EmplaceBackLiveVeneersLoaded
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
    (`0x74` `_Znwm`, `0xa4` `memcpy`, `0xbc` `_ZdlPvm`) of a `vecPod32PairEmplaceBackSlow` atom
    `real` are 4-byte aligned and loaded in executable memory. Dead throw sites (`0xe4`, `0xe8`)
    are unconstrained. -/
@[expose] def VecPod32PairSlowLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x74 ∨ r.offset = 0xa4 ∨ r.offset = 0xbc) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecPod32PairSlowLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecPod32PairSlowLiveVeneersLoaded real pl) := by
  unfold VecPod32PairSlowLiveVeneersLoaded
  infer_instance

/-- Discharge `VecPod32PairSlowLiveVeneersLoaded` from `veneerAt = none` at the 3 live sites
    (`0x74`, `0xa4`, `0xbc`), leaving dead throw offsets (`0xe4`, `0xe8`) unconstrained. -/
theorem vecPod32PairSlowLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h74 : pl.veneerAt real.id 0x74 = none)
    (ha4 : pl.veneerAt real.id 0xa4 = none)
    (hbc : pl.veneerAt real.id 0xbc = none) :
    emp ⊢ VecPod32PairSlowLiveVeneersLoaded real pl := by
  unfold VecPod32PairSlowLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h | h
  · rw [h, h74] at hVen; cases hVen
  · rw [h, ha4] at hVen; cases hVen
  · rw [h, hbc] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `VecPod32PairSlowLiveVeneersLoaded real pl`. -/
theorem vecPod32PairSlowLiveVeneersLoaded_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecPod32PairSlowLiveVeneersLoaded real pl := by
  unfold AtomVeneersLoaded VecPod32PairSlowLiveVeneersLoaded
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

/-- Persistent bundle asserting that any linker range-extension veneer at the single live call site
    (`0x60` slow-path lambda) of a `vecPod32PairEmplaceBack` wrapper atom `real` is 4-byte aligned
    and loaded in executable memory. -/
@[expose] def VecPod32PairEmplaceBackLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     r.offset = 0x60 ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecPod32PairEmplaceBackLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecPod32PairEmplaceBackLiveVeneersLoaded real pl) := by
  unfold VecPod32PairEmplaceBackLiveVeneersLoaded
  infer_instance

/-- Discharge `VecPod32PairEmplaceBackLiveVeneersLoaded` from `veneerAt = none` at `0x60`. -/
theorem vecPod32PairEmplaceBackLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h60 : pl.veneerAt real.id 0x60 = none) :
    emp ⊢ VecPod32PairEmplaceBackLiveVeneersLoaded real pl := by
  unfold VecPod32PairEmplaceBackLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rw [hOff, h60] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `VecPod32PairEmplaceBackLiveVeneersLoaded real pl`. -/
theorem vecPod32PairEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecPod32PairEmplaceBackLiveVeneersLoaded real pl := by
  unfold AtomVeneersLoaded VecPod32PairEmplaceBackLiveVeneersLoaded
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

/-! ## 2. Shared Parametric Allocator Contracts & 1-Arg `emplace_back` Specifications -/

/-- Abstract allocator `_Znwm(reqBytes)` contract parameterized over arbitrary allocator states
    `(allocPre, allocMid)` and ownership predicate `block`. -/
@[expose] def vecPod32NewSpec (allocPre allocMid : SepProp)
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

#derive_abi_frames vecPod32NewSpec

/-- Abstract allocator `_ZdlPvm(oldBuf, oldBytes)` contract parameterized over arbitrary allocator
    states `(allocMid, allocPost)` and ownership predicate `block`. -/
@[expose] def vecPod32DeleteSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64)
    (oldBytes deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = oldBuf ∧ rb.x1 = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
    ptsToUninit oldBuf oldBytes ∗
    block oldBuf oldBytes ∗
    allocMid
  post := fun _ _ => allocPost

#derive_abi_frames vecPod32DeleteSpec

/-- Parametric AAPCS64 `AbiSpec` for LLVM 22 32-byte POD 1-argument
    `std::__1::vector<T>::emplace_back` slow-path growth lambda (`vecPod32EmplaceBackCanonAtom`,
    `55` insns, `stackNeed := 80 + max newStack deleteStack`).
    The closure at `closurePtr` holds `{ T** __end_slot; const T* __arg; vector<T>* __this; }`. -/
@[expose] def vecPod32EmplaceBackSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧ vecPod32NewCap cap xs.length < 2 ^ 58⌝ ∗
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsToU64 endSlotPtr .full oldEndVal ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    CxxVecAtPtr block 32 elemRep vecPtr cap oldBuf xs ∗
    allocPre
  post := fun _ _ =>
    let newCap := vecPod32NewCap cap xs.length
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    (∃ₛ newBuf : BitVec 64,
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) ∗
      CxxVecAtPtr block 32 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
    (if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod32EmplaceBackSpec

/-- V2 `CallSpec` (1 GPR arg, void return) corresponding to `vecPod32EmplaceBackSpec`. -/
@[expose] def vecPod32EmplaceBackCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (vecPod32EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      newStack deleteStack)

end -- public section

/-! ## 3. Shared Private Arithmetic, V4 Callee Specs, & `CxxAbiIface` Adapter -/

private def newV4Spec32 (allocPre allocMid : SepProp) (block : BitVec 64 → Nat → SepProp)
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

private def memcpyV4Spec32 (slice : List (BitVec 8)) : V4CallSpec SepProp :=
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

private def delV4Spec32 (allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (oldBuf : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun
      | [p, sz] =>
        ⌜cap ≠ 0 ∧ p = oldBuf ∧ sz = BitVec.ofNat 64 (32 * cap) ∧ oldBuf ≠ 0#64⌝ ∗
        ptsToUninit oldBuf (32 * cap) ∗
        block oldBuf (32 * cap) ∗
        allocMid
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [] => allocPost
      | _ => ⌜False⌝)

private theorem bv64_add_sub_cancel32 (a b : BitVec 64) : a + b - a = b := by bv_omega

private theorem bv64_ofNat_add1_32 (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [← BitVec.ofNat_add]

private theorem bv64_newBuf32_sub_cancel (newBuf : BitVec 64) (len : Nat) (hlen : len < 2 ^ 58) :
    newBuf + BitVec.ofNat 64 (32 * len) - (BitVec.ofNat 64 len <<< 5) = newBuf := by
  have hshl : BitVec.ofNat 64 len <<< 5 = BitVec.ofNat 64 (32 * len) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hshl]; bv_omega

private theorem bv64_newBuf32_add32 (newBuf : BitVec 64) (len : Nat) :
    newBuf + BitVec.ofNat 64 (32 * len) + 32#64 =
      newBuf + BitVec.ofNat 64 (32 * (len + 1)) := by
  bv_omega

private theorem bv64_newBuf32_add16_add16 (newBuf : BitVec 64) (len : Nat) :
    newBuf + BitVec.ofNat 64 (32 * len) + 16#64 + 16#64 =
      newBuf + BitVec.ofNat 64 (32 * (len + 1)) := by
  bv_omega

private theorem vecPod32_arith_len {oldBuf : BitVec 64} {len cap : Nat}
    (hlenLe : len ≤ cap) (hCapLt : vecPod32NewCap cap len < 2 ^ 58) :
    ((oldBuf + BitVec.ofNat 64 (32 * len) - oldBuf).sshiftRight 5) = BitVec.ofNat 64 len ∧
    (((BitVec.ofNat 64 len + 1#64) >>> 59 != 0#64) = false) := by
  have hmax1 : 2 * cap < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCapLt
  have hmax2 : len + 1 < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
  have hsub : oldBuf + BitVec.ofNat 64 (32 * len) - oldBuf = BitVec.ofNat 64 (32 * len) := by
    bv_omega
  rw [hsub]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sshiftRight_of_msb_false (by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
      have : (32 * len) % 2 ^ 64 = 32 * len := Nat.mod_eq_of_lt (by omega)
      rw [this]; exact decide_eq_false (by omega))]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · suffices h : (BitVec.ofNat 64 len + 1#64) >>> 59 = 0#64 by simp [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem vecPod32_arith_cap {oldBuf : BitVec 64} {len cap : Nat}
    (hCapLt : vecPod32NewCap cap len < 2 ^ 58) :
    ((oldBuf + BitVec.ofNat 64 (32 * cap) - oldBuf).sshiftRight 4) = BitVec.ofNat 64 (2 * cap) ∧
    (BitVec.ult (BitVec.ofNat 64 (32 * cap)) 0x7fffffffffffffe0#64) = true ∧
    (if BitVec.ult (BitVec.ofNat 64 (len + 1)) (BitVec.ofNat 64 (2 * cap)) = true
      then BitVec.ofNat 64 (2 * cap) else BitVec.ofNat 64 (len + 1)) =
      BitVec.ofNat 64 (vecPod32NewCap cap len) ∧
    ((BitVec.ofNat 64 (vecPod32NewCap cap len) >>> 59 != 0#64) = false) ∧
    (BitVec.ofNat 64 (vecPod32NewCap cap len) <<< 5) =
      BitVec.ofNat 64 (32 * vecPod32NewCap cap len) := by
  have hmax1 : 2 * cap < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCapLt
  have hmax2 : len + 1 < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
  have hsub : oldBuf + BitVec.ofNat 64 (32 * cap) - oldBuf = BitVec.ofNat 64 (32 * cap) := by
    bv_omega
  rw [hsub]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sshiftRight_of_msb_false (by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
      have : (32 * cap) % 2 ^ 64 = 32 * cap := Nat.mod_eq_of_lt (by omega)
      rw [this]; exact decide_eq_false (by omega))]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · unfold vecPod32NewCap
    by_cases hlt : len + 1 < 2 * cap
    · have hbv : BitVec.ult (BitVec.ofNat 64 (len + 1)) (BitVec.ofNat 64 (2 * cap)) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
      rw [hbv]; simp only [↓reduceIte, Nat.max_eq_left (by omega : len + 1 ≤ 2 * cap)]
    · have hbv : BitVec.ult (BitVec.ofNat 64 (len + 1)) (BitVec.ofNat 64 (2 * cap)) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
      rw [hbv]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.max_eq_right (by omega : 2 * cap ≤ len + 1)]
  · suffices h : BitVec.ofNat 64 (vecPod32NewCap cap len) >>> 59 = 0#64 by simp [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem cxxAbi_vecPod32New_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (reqBytes physAvail slotsAvail : Nat)
    (hPos : 1 ≤ reqBytes)
    (hMax : reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost reqBytes)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes))
        cxx.Block reqBytes cxx.newStackNeed) := by
  have hLt64 : reqBytes < 2 ^ 64 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
    omega
  have hNew := cxx.new_ok_in_ctx hCxx physAvail slotsAvail
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [vecPod32NewSpec]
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

private theorem vecPod32_bufUnpack {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (block : BitVec 64 → Nat → SepProp) (cap : Nat) (oldBuf : BitVec 64) (xs : List α) :
    CxxVecBufOwn block 32 elemRep cap oldBuf xs ⊢
      ⌜xs.length ≤ cap ∧
       (cap = 0 → xs = [] ∧ oldBuf = 0#64) ∧
       (cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 32 * cap < 2 ^ 63)⌝ ∗
      ptsTo oldBuf .full (xs.flatMap elemBytes) ∗
      (if cap = 0 then emp
       else
         ptsToUninit (oldBuf + BitVec.ofNat 64 (32 * xs.length)) (32 * (cap - xs.length)) ∗
         block oldBuf (32 * cap)) := by
  unfold CxxVecBufOwn
  by_cases h0 : cap = 0
  · subst h0; simp only [↓reduceIte]
    refine pure_elim fun ⟨hxs, hbuf⟩ => ?_
    subst hxs; subst hbuf
    simp only [List.length_nil, Nat.le_refl, true_and, List.flatMap_nil, ptsTo_nil, sepConj_emp]
    exact pure_intro ⟨fun _ => trivial, fun h => (h rfl).elim⟩
  · simp only [h0, ↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨hlen, hne, hbnd⟩ => ?_
    have hTo : CxxElemsAt 32 elemRep oldBuf xs ⊢ ptsTo oldBuf .full (xs.flatMap elemBytes) :=
      cxxElemsAt_pod32_to_ptsTo hElemLen hElemTo oldBuf xs (by
        have : 32 * xs.length ≤ 32 * cap := Nat.mul_le_mul_left 32 hlen
        omega)
    refine pure_sepConj_intro_left ⟨hlen, fun h => h.elim, fun _ => ⟨hne, hbnd⟩⟩ ?_
    exact sepConj_mono_left _ hTo

/-! ## 4. Private V5 Environment & `MidProg` Proof for 1-Arg `vecPod32EmplaceBackCanonAtom` -/

private def emplace32Prog : MidProg :=
  MidProg.add MidProg.empty 3 { fn := vecPod32EmplaceBack_l2, cc := 0 }

private def emplace32SymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr "_Znwm"
  else if s == 1 then pl.symAddr "memcpy"
  else if s == 2 then pl.symAddr "_ZdlPvm"
  else entry

private def emplace32StackOf (newStack deleteStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then newStack
  else if s == 1 then 0
  else if s == 2 then deleteStack
  else 80 + Nat.max newStack deleteStack

private theorem emplace32_cc0 :
    vecPod32EmplaceBack_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem emplace32_cc1 :
    vecPod32EmplaceBack_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem emplace32_cc2 :
    vecPod32EmplaceBack_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem emplace32_cc3 :
    vecPod32EmplaceBack_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem emplace32_cc_eq :
    vecPod32EmplaceBack_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem emplace32_frame_eq :
    vecPod32EmplaceBack_hints.frameSize = 80 := by decide

private theorem emplace32_noTls :
    fnUsesTlsBase vecPod32EmplaceBack_l1 = false := by decide

private theorem emplace32_liveOffsets_check :
    vecPod32EmplaceBackCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecPod32EmplaceBack_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x70 || r.offset == 0x98 || r.offset == 0xb0
        else true
      else true) = true := by
  decide

private theorem emplace32_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    VecPod32EmplaceBackLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod32EmplaceBackCanonAtom vecPod32EmplaceBack_hints
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod32EmplaceBackId real.id)
          (vecPod32EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod32EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := vectorIdMap1 canonVecPod32EmplaceBackId real.id
  let symMap := vecPod32EmplaceBackSymMap throwLenSym throwBadArraySym
  unfold VecPod32EmplaceBackLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp emplace32_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : vecPod32EmplaceBack_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hOff : r.offset = 0x70 ∨ r.offset = 0x98 ∨ r.offset = 0xb0 := by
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
      (remapReloc0 idMap symMap r).offset = 0x98 ∨
      (remapReloc0 idMap symMap r).offset = 0xb0 := by
    simpa [remapReloc0, remapReloc0For] using hOff
  have hVen' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    simpa [pullPlacement0, idMap, vectorIdMap1, vecPod32EmplaceBackCanonAtom,
      canonVecPod32EmplaceBackId, remapReloc0, remapReloc0For] using hVen
  have hRes : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hRes]
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       (r0.offset = 0x70 ∨ r0.offset = 0x98 ∨ r0.offset = 0xb0) ∧
       pl.veneerAt real.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜remapReloc0 idMap symMap r ∈ real.relocs ∧
       ((remapReloc0 idMap symMap r).kind = .call26 ∨
        (remapReloc0 idMap symMap r).kind = .jump26) ∧
       ((remapReloc0 idMap symMap r).offset = 0x70 ∨
        (remapReloc0 idMap symMap r).offset = 0x98 ∨
        (remapReloc0 idMap symMap r).offset = 0xb0) ∧
       pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗
        VeneerLoaded v
          (pl.resolveTarget (remapReloc0 idMap symMap r).target
            (remapReloc0 idMap symMap r).addend))) :=
    Entails.trans (sepForall_elim _ (remapReloc0 idMap symMap r)) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem', hKind', hOff', hVen'⟩))
      (sepImp_mp _ _)))

private def emplace32Ext (pl : LinkPlacement) (entry : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (emplace32SymAddr pl entry) vecPod32EmplaceBack_ccTable
  let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1 (newV4Spec32 allocPre allocMid block reqBytes)
  let e2 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e1 1 2 (memcpyV4Spec32 slice)
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall e2 2 3 (delV4Spec32 allocMid allocPost block cap oldBuf)

private theorem emplace32_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (hCapLt : vecPod32NewCap cap xs.length < 2 ^ 58) :
    (ptsToU64 closurePtr dqClos endSlotPtr ∗
      ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
      ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
      ptsToU64 endSlotPtr .full oldEndVal ∗
      ptsTo argPtr dqArg (elemBytes newElem) ∗
      CxxVecAtPtr block 32 elemRep vecPtr cap oldBuf xs ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased emplace32Prog
        (emplace32Ext pl entry allocPre allocMid allocPost block
          (32 * vecPod32NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 [.int .w64 closurePtr]
        (fun rets =>
          match rets with
          | [] =>
            ptsToU64 closurePtr dqClos endSlotPtr ∗
            ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
            ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
            ptsTo argPtr dqArg (elemBytes newElem) ∗
            (∃ₛ newBuf : BitVec 64,
              ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) ∗
              CxxVecAtPtr block 32 elemRep vecPtr (vecPod32NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
            (if cap = 0 then allocMid else allocPost)
          | _ => ⌜False⌝) := by
  prog_inline
  intro ab _
  unfold CxxVecAtPtr
  ipm enter as [hC0, hC8, hC16, hEnd, hArg, [pure hVec, hB, hE, hCap, hBuf], hAlloc]
  ipm have [pure hBufPure, hOldPts, hOldTail] consuming hBuf by
    vecPod32_bufUnpack hElemLen hElemTo block cap oldBuf xs
  rcases hBufPure with ⟨hLenLe, hCap0, hCapNz⟩
  ipm exit
  obtain ⟨hAsr5, hOvf1⟩ := vecPod32_arith_len (oldBuf := oldBuf) hLenLe hCapLt
  obtain ⟨hAsr4, hCapLtMax, hSelCap, hOvf2, hShl5⟩ := vecPod32_arith_cap (oldBuf := oldBuf) hCapLt
  prog_steps_block
  rw [hAsr5, hOvf1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hAsr4, bv64_ofNat_add1_32, bv64_add_sub_cancel32 oldBuf (BitVec.ofNat 64 (32 * cap)),
    hCapLtMax]
  simp only [↓reduceIte]
  rw [hSelCap, hOvf2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hShl5]
  prog_ext_call! => newBuf
  ipm enter as [[pure hNewBnd, hNewUninit, hNewBlk, hAllocMid], hRest]
  rcases hNewBnd with ⟨hNewNe, hNewLt63⟩
  let newCap := vecPod32NewCap cap xs.length
  have hNewCapGe : xs.length + 1 ≤ newCap := Nat.le_max_right _ _
  have hLenLt58 : xs.length < 2 ^ 58 := by
    have : xs.length + 1 < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
    omega
  have hLenToNat : (BitVec.ofNat 64 (32 * xs.length)).toNat = 32 * xs.length := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hNewBytesLen : (elemBytes newElem).length = 32 := hElemLen newElem
  have hSplitArg : ptsTo argPtr dqArg (elemBytes newElem) =
      (ptsTo argPtr dqArg ((elemBytes newElem).take 16) ∗
       ptsTo (argPtr + 16#64) dqArg ((elemBytes newElem).drop 16)) :=
    AtomSep.ptsTo_split_at (addr := argPtr) (dq := dqArg) (bs := elemBytes newElem) (n := 16)
      (by omega) (by omega)
  have hSplitNew : ptsToUninit newBuf (32 * newCap) =
      (ptsToUninit newBuf (BitVec.ofNat 64 (32 * xs.length)).toNat ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (32 * xs.length)) 16 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64) 16 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) (32 * (newCap - (xs.length + 1)))) := by
    rw [hLenToNat]
    have h1 := ptsToUninit_add (addr := newBuf) (m := 32 * xs.length)
      (n := 16 + (16 + 32 * (newCap - (xs.length + 1)))) (by omega)
    have h2 := ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (32 * xs.length))
      (m := 16) (n := 16 + 32 * (newCap - (xs.length + 1))) (by omega)
    have h3 := ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64)
      (m := 16) (n := 32 * (newCap - (xs.length + 1))) (by omega)
    have hSum : 32 * xs.length + (16 + (16 + 32 * (newCap - (xs.length + 1)))) = 32 * newCap := by omega
    have hAdd : newBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64 + BitVec.ofNat 64 16 =
        newBuf + BitVec.ofNat 64 (32 * (xs.length + 1)) :=
      bv64_newBuf32_add16_add16 newBuf xs.length
    rw [hSum] at h1
    rw [hAdd] at h3
    rw [h1, h2, h3]
  ipm have [hNewPre, hNewSlot0, hNewSlot1, hNewSpare] consuming hNewUninit by
    (Entails.of_eq hSplitNew)
  ipm exit
  sep_rw [hSplitArg]
  have hTakeLoLen : ((elemBytes newElem).take 16).length = 16 := by simp [hNewBytesLen]
  have hDropHiLen : ((elemBytes newElem).drop 16).length = 16 := by simp [hNewBytesLen]
  rw [bv64_add_sub_cancel32 oldBuf (BitVec.ofNat 64 (32 * xs.length))]
  prog_steps_block
  have hTakeNew0 : (((elemBytes newElem).take 16).drop 0).take MemW.w128.bytes =
      (elemBytes newElem).take 16 := by
    rw [List.drop_zero, show MemW.w128.bytes = 16 from rfl, List.take_of_length_le (by omega)]
  have hTakeNew1 : (((elemBytes newElem).drop 16).drop 0).take MemW.w128.bytes =
      (elemBytes newElem).drop 16 := by
    rw [List.drop_zero, show MemW.w128.bytes = 16 from rfl, List.take_of_length_le (by omega)]
  rw [hTakeNew0, hTakeNew1,
    Val.encodeLE_decodeLE .w128 hTakeLoLen,
    Val.encodeLE_decodeLE .w128 hDropHiLen,
    bv64_newBuf32_sub_cancel newBuf xs.length hLenLt58,
    bv64_newBuf32_add32 newBuf xs.length]
  have hMergeNewElem :
      (ptsTo (newBuf + BitVec.ofNat 64 (32 * xs.length)) .full ((elemBytes newElem).take 16) ∗
       ptsTo (newBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64) .full ((elemBytes newElem).drop 16)) =
      ptsTo (newBuf + BitVec.ofNat 64 (32 * xs.length)) .full (elemBytes newElem) :=
    (AtomSep.ptsTo_split_at (addr := newBuf + BitVec.ofNat 64 (32 * xs.length))
      (dq := .full) (bs := elemBytes newElem) (n := 16) (by omega) (by omega)).symm
  sep_rw [hMergeNewElem, hSplitArg.symm]
  have hOldBnd : oldBuf.toNat + 32 * xs.length ≤ 2 ^ 64 := by
    by_cases h0 : cap = 0
    · obtain ⟨hxs0, hbuf0⟩ := hCap0 h0
      subst hxs0; subst hbuf0; simp
    · obtain ⟨_, hlt63⟩ := hCapNz h0
      have : 32 * xs.length ≤ 32 * cap := Nat.mul_le_mul_left 32 hLenLe
      omega
  have hMcPre :
      (xs.flatMap elemBytes).length = (BitVec.ofNat 64 (32 * xs.length)).toNat ∧
      newBuf.toNat + (BitVec.ofNat 64 (32 * xs.length)).toNat ≤ 2 ^ 64 ∧
      oldBuf.toNat + (BitVec.ofNat 64 (32 * xs.length)).toNat ≤ 2 ^ 64 := by
    rw [hLenToNat, flatMap_length_pod32 hElemLen]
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
        CxxElemsAt 32 elemRep newBuf [newElem] := by
      rw [cxxElemsAt_singleton]
      exact hElemFrom newBuf newElem (by omega)
    change _ ⊢ _
    dsimp only [Val.encodeLE, Val.as64, newCap]
    unfold CxxVecBufOwn
    simp only [List.nil_append, List.length_singleton, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.flatMap_nil, ptsTo_nil, Nat.zero_add]
    have hCap1 : vecPod32NewCap 0 0 = 1 := rfl
    simp only [hCap1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, Nat.mul_zero,
      Nat.mul_one]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ newBuf))))))
    have hPureNew : (1 : Nat) ≤ 1 ∧ newBuf ≠ 0#64 ∧ newBuf.toNat + 32 < 2 ^ 63 := by
      simp only [List.length_nil, hCap1, Nat.mul_one] at hNewLt63
      exact ⟨Nat.le_refl 1, hNewNe, hNewLt63⟩
    have hEndEq : ptsTo endSlotPtr .full (leBytes64 (newBuf + BitVec.ofNat 64 32)) =
        ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 32) := rfl
    have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
    have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 32)) =
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 32) := rfl
    have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 32)) =
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 32) := rfl
    rw [hEndEq, hB0Eq, hE0Eq, hC0Eq]
    ipm enter
    ipm have hE' by hNewElems
    ipm frame!
  · obtain ⟨hOldNe, hOldLt63⟩ := hCapNz h0
    have hBeqFalse : (oldBuf == 0#64) = false := beq_false_of_ne hOldNe
    rw [hBeqFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    simp only [h0, ↓reduceIte]
    have hOldPreLen : (xs.flatMap elemBytes).length = 32 * xs.length :=
      flatMap_length_pod32 hElemLen xs
    have hMergeOldEq :
        (ptsToUninit oldBuf (32 * xs.length) ∗
          ptsToUninit (oldBuf + BitVec.ofNat 64 (32 * xs.length)) (32 * (cap - xs.length))) =
        ptsToUninit oldBuf (32 * cap) := by
      have h1 := ptsToUninit_add (addr := oldBuf) (m := 32 * xs.length)
        (n := 32 * (cap - xs.length)) (by omega)
      have hSum : 32 * xs.length + 32 * (cap - xs.length) = 32 * cap := by omega
      rw [hSum] at h1
      exact h1.symm
    ipm enter
    ipm update hOldPreU by stackFrame_ptsTo_to_uninit_len (addr := oldBuf) hOldPreLen
    ipm exit
    sep_rw [hMergeOldEq]
    prog_ext_call! => _
    prog_steps_block
    have hNewCapNe : vecPod32NewCap cap xs.length ≠ 0 := by omega
    have hNewElems :
        (ptsTo newBuf .full (xs.flatMap elemBytes) ∗
          ptsTo (newBuf + BitVec.ofNat 64 (32 * xs.length)) .full (elemBytes newElem)) ⊢
        CxxElemsAt 32 elemRep newBuf (xs ++ [newElem]) := by
      rw [cxxElemsAt_snoc]
      refine sepConj_mono (ptsTo_to_cxxElemsAt_pod32 hElemLen hElemFrom newBuf xs (by omega))
        (hElemFrom _ newElem ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 32 * xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    change _ ⊢ _
    dsimp only [Val.encodeLE, Val.as64, newCap]
    unfold CxxVecBufOwn
    simp only [hNewCapNe, ↓reduceIte, List.length_append, List.length_singleton]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ newBuf))))))
    have hPureNew : xs.length + 1 ≤ vecPod32NewCap cap xs.length ∧ newBuf ≠ 0#64 ∧
        newBuf.toNat + 32 * vecPod32NewCap cap xs.length < 2 ^ 63 :=
      ⟨hNewCapGe, hNewNe, hNewLt63⟩
    have hEndEq : ptsTo endSlotPtr .full (leBytes64 (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1)))) =
        ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) := rfl
    have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
    have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1)))) =
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) := rfl
    have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (32 * vecPod32NewCap cap xs.length))) =
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (32 * vecPod32NewCap cap xs.length)) := rfl
    rw [hEndEq, hB0Eq, hE0Eq, hC0Eq]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo newBuf .full (xs.flatMap elemBytes) ∗
            ptsTo (newBuf + BitVec.ofNat 64 (32 * xs.length)) .full (elemBytes newElem)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hNewElems) ?_
    ipm enter
    ipm frame!

private theorem emplace32Ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block reqBytes newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full slice))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * cap) deleteStack)) :
    Arm64ExtSound onExit ctx
      (emplace32Ext pl entry allocPre allocMid allocPost block reqBytes slice cap oldBuf)
      (emplace32StackOf newStack deleteStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (emplace32SymAddr pl entry) vecPod32EmplaceBack_ccTable)
      (emplace32StackOf newStack deleteStack) .sysv :=
    arm64ExtSound_empty (emplace32SymAddr pl entry) vecPod32EmplaceBack_ccTable
      (emplace32StackOf newStack deleteStack)
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (newV4Spec32 allocPre allocMid block reqBytes)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hnew
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, newV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, vecPod32NewSpec]
      exact Entails.rfl
    · intro _ rb' _
      dsimp only [V4CallSpec.toCallSpec, newV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod32NewSpec]
      exact Entails.rfl
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := newV4Spec32 allocPre allocMid block reqBytes)
    emplace32_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  have hMcFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyV4Spec32 slice)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hmemcpy
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
    · intro rb rb' _
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
  have h2 := arm64ExtSound_withCall h1 (sym := 1) (ccId := 2)
    (spec := memcpyV4Spec32 slice)
    emplace32_cc2
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega))
    hMcFn
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (delV4Spec32 allocMid allocPost block cap oldBuf)) := by
    by_cases h0c : cap = 0
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, delV4Spec32, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hne, _, _, _⟩
      exact (hne h0c).elim
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hdel h0c)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, delV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, vecPod32DeleteSpec]
        exact pure_sepConj_elim_left fun ⟨_, h1, h2, h3⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, delV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod32DeleteSpec]
        exact Entails.rfl
  exact arm64ExtSound_withCall h2 (sym := 2) (ccId := 3)
    (spec := delV4Spec32 allocMid allocPost block cap oldBuf)
    emplace32_cc3
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 deleteStack .sysv (by omega) (by omega))
    hDelFn

private theorem emplace32_pull_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym throwBadArraySym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod32EmplaceBackId realId)
      (vecPod32EmplaceBackSymMap throwLenSym throwBadArraySym)).atomAddr
      vecPod32EmplaceBackCanonAtom.id = pl.atomAddr realId := by
  simp [pullPlacement0, vectorIdMap1, vecPod32EmplaceBackCanonAtom, canonVecPod32EmplaceBackId]

private theorem emplace32_pull_symAddr_std (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym throwBadArraySym : String)
    (sym : String) (h1 : sym ≠ vecPod32ThrowLengthErrorSym)
    (h2 : sym ≠ stdThrowBadArrayNewLengthSym) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod32EmplaceBackId realId)
      (vecPod32EmplaceBackSymMap throwLenSym throwBadArraySym)).symAddr sym =
      pl.symAddr sym := by
  simp [pullPlacement0, vecPod32EmplaceBackSymMap, h1, h2]

private theorem emplace32_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String}
    (envCtx : Arm64EnvCtx) (newStack deleteStack : Nat)
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32EmplaceBackLiveVeneersLoaded real pl)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      vecPod32EmplaceBack_ccTable.lookup cId = some c →
      callConvToCallSig? c (emplace32StackOf newStack deleteStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (emplace32SymAddr pl (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 1 0 0 0 false) (80 + Nat.max newStack deleteStack) .sysv
      vecPod32EmplaceBack_l2 := by
  let idMap := vectorIdMap1 canonVecPod32EmplaceBackId real.id
  let symMap := vecPod32EmplaceBackSymMap throwLenSym throwBadArraySym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded vecPod32EmplaceBackCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod32EmplaceBack_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecPod32EmplaceBackCanonAtom
      vecPod32EmplaceBack_hints pl' :=
    Entails.trans hVenLive (emplace32_pull_liveVeneers hMatch)
  let stackOf := emplace32StackOf newStack deleteStack
  have hStackLe : ∀ d ∈ vecPod32EmplaceBack_hints.callees,
      stackOf d.sym ≤ Nat.max newStack deleteStack := by
    intro d hd
    simp only [vecPod32EmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_max_right _ _
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    vecPod32EmplaceBackCanonAtom pl' ctx
    vecPod32EmplaceBack_ccTable vecPod32EmplaceBack_cc
    vecPod32EmplaceBack_hints vecPod32EmplaceBack_l1 envCtx
    (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) emplace32_noTls hCode' hVen'
    vecPod32EmplaceBack_atom_ok hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [vecPod32EmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl.symAddr "_Znwm"
          rw [BitVec.add_zero]
          exact emplace32_pull_symAddr_std pl real.id throwLenSym throwBadArraySym "_Znwm"
            (by decide) (by decide)
        simpa [emplace32SymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by
          change pl'.symAddr "memcpy" + 0#64 = pl.symAddr "memcpy"
          rw [BitVec.add_zero]
          exact emplace32_pull_symAddr_std pl real.id throwLenSym throwBadArraySym "memcpy"
            (by decide) (by decide)
        simpa [emplace32SymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = pl.symAddr "_ZdlPvm" := by
          change pl'.symAddr "_ZdlPvm" + 0#64 = pl.symAddr "_ZdlPvm"
          rw [BitVec.add_zero]
          exact emplace32_pull_symAddr_std pl real.id throwLenSym throwBadArraySym "_ZdlPvm"
            (by decide) (by decide)
        simpa [emplace32SymAddr, hSym] using hSpec)
  have hLo2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := vecPod32EmplaceBack_l2)
    (fnLo := vecPod32EmplaceBack_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecPod32EmplaceBack_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1).forget
  have hEntryEq : pl'.atomAddr vecPod32EmplaceBackCanonAtom.id = pl.atomAddr real.id :=
    emplace32_pull_atomAddr pl real.id throwLenSym throwBadArraySym
  simpa only [hEntryEq, emplace32_cc_eq, emplace32_frame_eq] using hLo2

/-! ## 5. Public 1-Arg `emplace_back` Theorems (Parametric, Live-Veneers, `AtomVeneersLoaded`, & `CxxAbiIface`) -/

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for any LLVM 22 32-byte POD 1-argument
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod32EmplaceBackCanonAtom`, requiring only live-site veneers (`0x70`, `0x98`, `0xb0`;
    dead throw sites `0xd4`, `0xd8` unconstrained). -/
theorem libcxx_vecPod32_emplace_back_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) := by
  let entry := pl.atomAddr real.id
  let ext := emplace32Ext pl entry allocPre allocMid allocPost block
    (32 * vecPod32NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf
  let stackOf := emplace32StackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    emplace32Ext_sound allocPre allocMid allocPost block
      (32 * vecPod32NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf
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
        (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv vecPod32EmplaceBack_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact emplace32_lower_liveVeneers envCtx newStack deleteStack hMatch hCode hVenLive hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max newStack deleteStack)
    (fn := vecPod32EmplaceBack_l2)
    (spec := vecPod32EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      newStack deleteStack)
    hExt emplace32_cc0 rfl (by simp [stackOf, emplace32StackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecPod32EmplaceBackCallSpec,
    CallSpec.ofAbiSpec, vecPod32EmplaceBackSpec]
  refine matchGprList_elim 1 args _
    (fun a => wpProgCall arm64V4Arch .erased emplace32Prog ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 1 a fun _ => matchGprList 0 rets fun _ =>
        ptsToU64 closurePtr dqClos endSlotPtr ∗
        ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
        ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
        ptsTo argPtr dqArg (elemBytes newElem) ∗
        (∃ₛ newBuf : BitVec 64,
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) ∗
          CxxVecAtPtr block 32 elemRep vecPtr (vecPod32NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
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
  exact emplace32_wp elemRep elemBytes hElemLen hElemTo hElemFrom block
    allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg cap oldBuf xs newElem oldEndVal hCapLt

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` for any LLVM 22 32-byte POD 1-argument
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod32EmplaceBackCanonAtom`, requiring only live-site veneers (`0x70`, `0x98`, `0xb0`). -/
theorem libcxx_vecPod32_emplace_back_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0) (sn := 80 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod32_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo hElemFrom
      block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
      dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
      hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod32_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod32_emplace_back_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod32_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod32EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod32_emplace_back_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod32_emplace_back_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod32_emplace_back_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod32EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Budgeted `CxxAbiIface` specialization of `vecPod32EmplaceBackSpec`. -/
@[expose] def vecPod32EmplaceBackCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  let reqBytes := 32 * vecPod32NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  vecPod32EmplaceBackSpec elemRep elemBytes cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (32 * cap)) slotsMid)
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed

/-- V2 `CallSpec` corresponding to `vecPod32EmplaceBackCxxAbiSpec`. -/
@[expose] def vecPod32EmplaceBackCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecPod32EmplaceBackCxxAbiSpec cxx elemRep elemBytes closurePtr endSlotPtr argPtr vecPtr
      dqClos dqArg cap oldBuf xs newElem oldEndVal physAvail slotsAvail)

/-- `CxxAbiIface` specialization of `libcxx_vecPod32_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod32_emplace_back_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 32 * vecPod32NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (32 * vecPod32NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (32 * vecPod32NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) := by
  let reqBytes := 32 * vecPod32NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  have hPos : 1 ≤ reqBytes := by
    have : 1 ≤ vecPod32NewCap cap xs.length := by
      have : xs.length + 1 ≤ vecPod32NewCap cap xs.length := Nat.le_max_right _ _
      omega
    dsimp only [reqBytes]; omega
  refine libcxx_vecPod32_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes
    hElemLen hElemTo hElemFrom cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (32 * cap)) slotsMid)
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed
    hMatch hCode hVenLive
    (cxxAbi_vecPod32New_ok cxx hCxx reqBytes physAvail slotsAvail hPos hMax hPhys hSlots)
    hmemcpy
    (fun _ => by
      have hDel := AbiCallOk.mono_ctx hCxx
        (cxx.delete_sized_block_ok oldBuf (32 * cap) physMid slotsMid)
      refine AbiCallOk.conseq
        (spec := freeBlockBudgetSpec cxx.Heap cxx.Block oldBuf (32 * cap) physMid slotsMid cxx.deleteStackNeed)
        (spec' := vecPod32DeleteSpec (cxx.Heap physMid slotsMid)
          (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (32 * cap)) slotsMid)
          cxx.Block oldBuf (32 * cap) cxx.deleteStackNeed)
        (Nat.le_refl _) ?_ ?_ hDel
      · intro rb
        dsimp only [vecPod32DeleteSpec, freeBlockBudgetSpec]
        exact pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ =>
          pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl
      · intro _ _; exact Entails.rfl)

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` wrapper for `vecPod32EmplaceBackCanonAtom`. -/
theorem libcxx_vecPod32_emplace_back_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 32 * vecPod32NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (32 * vecPod32NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (32 * vecPod32NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod32_emplace_back_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod32EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod32EmplaceBackCanonAtom` (live-only veneers). -/
theorem libcxx_vecPod32_emplace_back_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 32 * vecPod32NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (32 * vecPod32NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (32 * vecPod32NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod32_emplace_back_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
      hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
      cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
      hMatch hCode hVenLive hmemcpy)

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod32EmplaceBackCanonAtom` (`AtomVeneersLoaded`). -/
theorem libcxx_vecPod32_emplace_back_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 32 * vecPod32NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (32 * vecPod32NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (32 * vecPod32NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod32_emplace_back_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod32EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-! ## 6. 2-Arg Pair Slow-Path Specifications (`vecPod32PairEmplaceBackSlowCanonAtom`) -/

/-- Parametric AAPCS64 `AbiSpec` for LLVM 22 32-byte 2-argument `std::pair<Pod16, Pod16>`
    `std::__1::vector<T>::emplace_back` slow-path growth lambda
    (`vecPod32PairEmplaceBackSlowCanonAtom`, `59` insns, `stackNeed := 96 + max newStack deleteStack`).
    The 32-byte closure at `closurePtr` holds
    `{ pair** __end_slot; const Pod16* __first; const Pod16* __second; vector* __this; }`. -/
@[expose] def vecPod32PairEmplaceBackSlowSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (oldEndVal : BitVec 64) (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 96 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧ vecPod32NewCap cap xs.length < 2 ^ 58⌝ ∗
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos firstPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos secondPtr ∗
    ptsToU64 (closurePtr + 24#64) dqClos vecPtr ∗
    ptsToU64 endSlotPtr .full oldEndVal ∗
    ptsTo firstPtr dqFirst firstBytes ∗
    ptsTo secondPtr dqSecond secondBytes ∗
    CxxVecAtPtr block 32 elemRep vecPtr cap oldBuf xs ∗
    allocPre
  post := fun _ _ =>
    let newCap := vecPod32NewCap cap xs.length
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos firstPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos secondPtr ∗
    ptsToU64 (closurePtr + 24#64) dqClos vecPtr ∗
    ptsTo firstPtr dqFirst firstBytes ∗
    ptsTo secondPtr dqSecond secondBytes ∗
    (∃ₛ newBuf : BitVec 64,
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) ∗
      CxxVecAtPtr block 32 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
    (if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod32PairEmplaceBackSlowSpec

/-- V2 `CallSpec` (1 GPR arg, void return) corresponding to `vecPod32PairEmplaceBackSlowSpec`. -/
@[expose] def vecPod32PairEmplaceBackSlowCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (oldEndVal : BitVec 64) (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (96 + Nat.max newStack deleteStack) .sysv)
    (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
      closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
      xs newElem firstBytes secondBytes oldEndVal newStack deleteStack)

end -- public section

/-! ## 7. Private V5 Environment & `MidProg` Proof for `vecPod32PairEmplaceBackSlowCanonAtom` -/

private def pairSlowProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := vecPod32PairEmplaceBackSlow_l2, cc := 0 }

private def pairSlowSymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr "_Znwm"
  else if s == 1 then pl.symAddr "memcpy"
  else if s == 2 then pl.symAddr "_ZdlPvm"
  else entry

private def pairSlowStackOf (newStack deleteStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then newStack
  else if s == 1 then 0
  else if s == 2 then deleteStack
  else 96 + Nat.max newStack deleteStack

private theorem pairSlow_cc0 :
    vecPod32PairEmplaceBackSlow_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem pairSlow_cc1 :
    vecPod32PairEmplaceBackSlow_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem pairSlow_cc2 :
    vecPod32PairEmplaceBackSlow_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem pairSlow_cc3 :
    vecPod32PairEmplaceBackSlow_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem pairSlow_cc_eq :
    vecPod32PairEmplaceBackSlow_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem pairSlow_frame_eq :
    vecPod32PairEmplaceBackSlow_hints.frameSize = 96 := by decide

private theorem pairSlow_noTls :
    fnUsesTlsBase vecPod32PairEmplaceBackSlow_l1 = false := by decide

private theorem pairSlow_liveOffsets_check :
    vecPod32PairEmplaceBackSlowCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecPod32PairEmplaceBackSlow_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x74 || r.offset == 0xa4 || r.offset == 0xbc
        else true
      else true) = true := by
  decide

private theorem pairSlow_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true) :
    VecPod32PairSlowLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod32PairEmplaceBackSlowCanonAtom vecPod32PairEmplaceBackSlow_hints
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod32PairEmplaceBackSlowId real.id)
          (vecPod32PairEmplaceBackSlowSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod32PairEmplaceBackSlowAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := vectorIdMap1 canonVecPod32PairEmplaceBackSlowId real.id
  let symMap := vecPod32PairEmplaceBackSlowSymMap throwLenSym throwBadArraySym
  unfold VecPod32PairSlowLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp pairSlow_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : vecPod32PairEmplaceBackSlow_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hOff : r.offset = 0x74 ∨ r.offset = 0xa4 ∨ r.offset = 0xbc := by
    rcases hAll with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hMem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hKind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hKind
  have hOff' : (remapReloc0 idMap symMap r).offset = 0x74 ∨
      (remapReloc0 idMap symMap r).offset = 0xa4 ∨
      (remapReloc0 idMap symMap r).offset = 0xbc := by
    simpa [remapReloc0, remapReloc0For] using hOff
  have hVen' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    have hAtomId : vecPod32PairEmplaceBackSlowCanonAtom.id = canonVecPod32PairEmplaceBackSlowId := rfl
    rw [hAtomId] at hVen
    simpa [pullPlacement0, idMap, vectorIdMap1, remapReloc0, remapReloc0For] using hVen
  have hRes : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hRes]
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       (r0.offset = 0x74 ∨ r0.offset = 0xa4 ∨ r0.offset = 0xbc) ∧
       pl.veneerAt real.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜remapReloc0 idMap symMap r ∈ real.relocs ∧
       ((remapReloc0 idMap symMap r).kind = .call26 ∨
        (remapReloc0 idMap symMap r).kind = .jump26) ∧
       ((remapReloc0 idMap symMap r).offset = 0x74 ∨
        (remapReloc0 idMap symMap r).offset = 0xa4 ∨
        (remapReloc0 idMap symMap r).offset = 0xbc) ∧
       pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗
        VeneerLoaded v
          (pl.resolveTarget (remapReloc0 idMap symMap r).target
            (remapReloc0 idMap symMap r).addend))) :=
    Entails.trans (sepForall_elim _ (remapReloc0 idMap symMap r)) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem', hKind', hOff', hVen'⟩))
      (sepImp_mp _ _)))

private def pairSlowExt (pl : LinkPlacement) (entry : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (pairSlowSymAddr pl entry) vecPod32PairEmplaceBackSlow_ccTable
  let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1 (newV4Spec32 allocPre allocMid block reqBytes)
  let e2 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e1 1 2 (memcpyV4Spec32 slice)
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall e2 2 3 (delV4Spec32 allocMid allocPost block cap oldBuf)

private theorem pairSlow_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (oldEndVal : BitVec 64)
    (hCapLt : vecPod32NewCap cap xs.length < 2 ^ 58) :
    (ptsToU64 closurePtr dqClos endSlotPtr ∗
      ptsToU64 (closurePtr + 8#64) dqClos firstPtr ∗
      ptsToU64 (closurePtr + 16#64) dqClos secondPtr ∗
      ptsToU64 (closurePtr + 24#64) dqClos vecPtr ∗
      ptsToU64 endSlotPtr .full oldEndVal ∗
      ptsTo firstPtr dqFirst firstBytes ∗
      ptsTo secondPtr dqSecond secondBytes ∗
      CxxVecAtPtr block 32 elemRep vecPtr cap oldBuf xs ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased pairSlowProg
        (pairSlowExt pl entry allocPre allocMid allocPost block
          (32 * vecPod32NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 [.int .w64 closurePtr]
        (fun rets =>
          match rets with
          | [] =>
            ptsToU64 closurePtr dqClos endSlotPtr ∗
            ptsToU64 (closurePtr + 8#64) dqClos firstPtr ∗
            ptsToU64 (closurePtr + 16#64) dqClos secondPtr ∗
            ptsToU64 (closurePtr + 24#64) dqClos vecPtr ∗
            ptsTo firstPtr dqFirst firstBytes ∗
            ptsTo secondPtr dqSecond secondBytes ∗
            (∃ₛ newBuf : BitVec 64,
              ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) ∗
              CxxVecAtPtr block 32 elemRep vecPtr (vecPod32NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
            (if cap = 0 then allocMid else allocPost)
          | _ => ⌜False⌝) := by
  prog_inline
  intro ab _
  unfold CxxVecAtPtr
  ipm enter as [hC0, hC8, hC16, hC24, hEnd, hFst, hSnd, [pure hVec, hB, hE, hCap, hBuf], hAlloc]
  ipm have [pure hBufPure, hOldPts, hOldTail] consuming hBuf by
    vecPod32_bufUnpack hElemLen hElemTo block cap oldBuf xs
  rcases hBufPure with ⟨hLenLe, hCap0, hCapNz⟩
  ipm exit
  obtain ⟨hAsr5, hOvf1⟩ := vecPod32_arith_len (oldBuf := oldBuf) hLenLe hCapLt
  obtain ⟨hAsr4, hCapLtMax, hSelCap, hOvf2, hShl5⟩ := vecPod32_arith_cap (oldBuf := oldBuf) hCapLt
  prog_steps_block
  rw [hAsr5, hOvf1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hAsr4, bv64_ofNat_add1_32, bv64_add_sub_cancel32 oldBuf (BitVec.ofNat 64 (32 * cap)),
    hCapLtMax]
  simp only [↓reduceIte]
  rw [hSelCap, hOvf2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hShl5]
  prog_ext_call! => newBuf
  ipm enter as [[pure hNewBnd, hNewUninit, hNewBlk, hAllocMid], hRest]
  rcases hNewBnd with ⟨hNewNe, hNewLt63⟩
  let newCap := vecPod32NewCap cap xs.length
  have hNewCapGe : xs.length + 1 ≤ newCap := Nat.le_max_right _ _
  have hLenLt58 : xs.length < 2 ^ 58 := by
    have : xs.length + 1 < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
    omega
  have hLenToNat : (BitVec.ofNat 64 (32 * xs.length)).toNat = 32 * xs.length := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hSplitNew : ptsToUninit newBuf (32 * newCap) =
      (ptsToUninit newBuf (BitVec.ofNat 64 (32 * xs.length)).toNat ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (32 * xs.length)) 16 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64) 16 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) (32 * (newCap - (xs.length + 1)))) := by
    rw [hLenToNat]
    have h1 := ptsToUninit_add (addr := newBuf) (m := 32 * xs.length)
      (n := 16 + (16 + 32 * (newCap - (xs.length + 1)))) (by omega)
    have h2 := ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (32 * xs.length))
      (m := 16) (n := 16 + 32 * (newCap - (xs.length + 1))) (by omega)
    have h3 := ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64)
      (m := 16) (n := 32 * (newCap - (xs.length + 1))) (by omega)
    have hSum : 32 * xs.length + (16 + (16 + 32 * (newCap - (xs.length + 1)))) = 32 * newCap := by omega
    have hAdd : newBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64 + BitVec.ofNat 64 16 =
        newBuf + BitVec.ofNat 64 (32 * (xs.length + 1)) :=
      bv64_newBuf32_add16_add16 newBuf xs.length
    rw [hSum] at h1
    rw [hAdd] at h3
    rw [h1, h2, h3]
  ipm have [hNewPre, hNewSlot0, hNewSlot1, hNewSpare] consuming hNewUninit by
    (Entails.of_eq hSplitNew)
  ipm exit
  rw [bv64_add_sub_cancel32 oldBuf (BitVec.ofNat 64 (32 * xs.length))]
  prog_steps_block
  have hTakeFst : (firstBytes.drop 0).take MemW.w128.bytes = firstBytes := by
    rw [List.drop_zero, show MemW.w128.bytes = 16 from rfl, List.take_of_length_le (by omega)]
  have hTakeSnd : (secondBytes.drop 0).take MemW.w128.bytes = secondBytes := by
    rw [List.drop_zero, show MemW.w128.bytes = 16 from rfl, List.take_of_length_le (by omega)]
  rw [hTakeFst, hTakeSnd,
    Val.encodeLE_decodeLE .w128 hFirstLen,
    Val.encodeLE_decodeLE .w128 hSecondLen,
    bv64_newBuf32_sub_cancel newBuf xs.length hLenLt58,
    bv64_newBuf32_add32 newBuf xs.length]
  have hMergeNewElem :
      (ptsTo (newBuf + BitVec.ofNat 64 (32 * xs.length)) .full firstBytes ∗
       ptsTo (newBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64) .full secondBytes) =
      ptsTo (newBuf + BitVec.ofNat 64 (32 * xs.length)) .full (elemBytes newElem) := by
    have hSp := AtomSep.ptsTo_split_at (addr := newBuf + BitVec.ofNat 64 (32 * xs.length))
      (dq := .full) (bs := firstBytes ++ secondBytes) (n := 16)
      (by simp [hFirstLen, hSecondLen]) (by simp [hFirstLen, hSecondLen])
    have hTake : (firstBytes ++ secondBytes).take 16 = firstBytes := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hDrop : (firstBytes ++ secondBytes).drop 16 = secondBytes := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
    rw [hTake, hDrop] at hSp
    rw [hPairBytes, ← hSp]
  sep_rw [hMergeNewElem]
  have hOldBnd : oldBuf.toNat + 32 * xs.length ≤ 2 ^ 64 := by
    by_cases h0 : cap = 0
    · obtain ⟨hxs0, hbuf0⟩ := hCap0 h0
      subst hxs0; subst hbuf0; simp
    · obtain ⟨_, hlt63⟩ := hCapNz h0
      have : 32 * xs.length ≤ 32 * cap := Nat.mul_le_mul_left 32 hLenLe
      omega
  have hMcPre :
      (xs.flatMap elemBytes).length = (BitVec.ofNat 64 (32 * xs.length)).toNat ∧
      newBuf.toNat + (BitVec.ofNat 64 (32 * xs.length)).toNat ≤ 2 ^ 64 ∧
      oldBuf.toNat + (BitVec.ofNat 64 (32 * xs.length)).toNat ≤ 2 ^ 64 := by
    rw [hLenToNat, flatMap_length_pod32 hElemLen]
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
        CxxElemsAt 32 elemRep newBuf [newElem] := by
      rw [cxxElemsAt_singleton]
      exact hElemFrom newBuf newElem (by omega)
    change _ ⊢ _
    dsimp only [Val.encodeLE, Val.as64, newCap]
    unfold CxxVecBufOwn
    simp only [List.nil_append, List.length_singleton, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.flatMap_nil, ptsTo_nil, Nat.zero_add]
    have hCap1 : vecPod32NewCap 0 0 = 1 := rfl
    simp only [hCap1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, Nat.mul_zero,
      Nat.mul_one]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (sepExists_intro _ newBuf))))))))
    have hPureNew : (1 : Nat) ≤ 1 ∧ newBuf ≠ 0#64 ∧ newBuf.toNat + 32 < 2 ^ 63 := by
      simp only [List.length_nil, hCap1, Nat.mul_one] at hNewLt63
      exact ⟨Nat.le_refl 1, hNewNe, hNewLt63⟩
    have hEndEq : ptsTo endSlotPtr .full (leBytes64 (newBuf + BitVec.ofNat 64 32)) =
        ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 32) := rfl
    have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
    have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 32)) =
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 32) := rfl
    have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 32)) =
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 32) := rfl
    rw [hEndEq, hB0Eq, hE0Eq, hC0Eq]
    ipm enter
    ipm have hE' by hNewElems
    ipm frame!
  · obtain ⟨hOldNe, hOldLt63⟩ := hCapNz h0
    have hBeqFalse : (oldBuf == 0#64) = false := beq_false_of_ne hOldNe
    rw [hBeqFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    simp only [h0, ↓reduceIte]
    have hOldPreLen : (xs.flatMap elemBytes).length = 32 * xs.length :=
      flatMap_length_pod32 hElemLen xs
    have hMergeOldEq :
        (ptsToUninit oldBuf (32 * xs.length) ∗
          ptsToUninit (oldBuf + BitVec.ofNat 64 (32 * xs.length)) (32 * (cap - xs.length))) =
        ptsToUninit oldBuf (32 * cap) := by
      have h1 := ptsToUninit_add (addr := oldBuf) (m := 32 * xs.length)
        (n := 32 * (cap - xs.length)) (by omega)
      have hSum : 32 * xs.length + 32 * (cap - xs.length) = 32 * cap := by omega
      rw [hSum] at h1
      exact h1.symm
    ipm enter
    ipm update hOldPreU by stackFrame_ptsTo_to_uninit_len (addr := oldBuf) hOldPreLen
    ipm exit
    sep_rw [hMergeOldEq]
    prog_ext_call! => _
    prog_steps_block
    have hNewCapNe : vecPod32NewCap cap xs.length ≠ 0 := by omega
    have hNewElems :
        (ptsTo newBuf .full (xs.flatMap elemBytes) ∗
          ptsTo (newBuf + BitVec.ofNat 64 (32 * xs.length)) .full (elemBytes newElem)) ⊢
        CxxElemsAt 32 elemRep newBuf (xs ++ [newElem]) := by
      rw [cxxElemsAt_snoc]
      refine sepConj_mono (ptsTo_to_cxxElemsAt_pod32 hElemLen hElemFrom newBuf xs (by omega))
        (hElemFrom _ newElem ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 32 * xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    change _ ⊢ _
    dsimp only [Val.encodeLE, Val.as64, newCap]
    unfold CxxVecBufOwn
    simp only [hNewCapNe, ↓reduceIte, List.length_append, List.length_singleton]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (sepExists_intro _ newBuf))))))))
    have hPureNew : xs.length + 1 ≤ vecPod32NewCap cap xs.length ∧ newBuf ≠ 0#64 ∧
        newBuf.toNat + 32 * vecPod32NewCap cap xs.length < 2 ^ 63 :=
      ⟨hNewCapGe, hNewNe, hNewLt63⟩
    have hEndEq : ptsTo endSlotPtr .full (leBytes64 (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1)))) =
        ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) := rfl
    have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
    have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1)))) =
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) := rfl
    have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (32 * vecPod32NewCap cap xs.length))) =
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (32 * vecPod32NewCap cap xs.length)) := rfl
    rw [hEndEq, hB0Eq, hE0Eq, hC0Eq]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo newBuf .full (xs.flatMap elemBytes) ∗
            ptsTo (newBuf + BitVec.ofNat 64 (32 * xs.length)) .full (elemBytes newElem)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hNewElems) ?_
    ipm enter
    ipm frame!

private theorem pairSlowExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block reqBytes newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full slice))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * cap) deleteStack)) :
    Arm64ExtSound onExit ctx
      (pairSlowExt pl entry allocPre allocMid allocPost block reqBytes slice cap oldBuf)
      (pairSlowStackOf newStack deleteStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (pairSlowSymAddr pl entry) vecPod32PairEmplaceBackSlow_ccTable)
      (pairSlowStackOf newStack deleteStack) .sysv :=
    arm64ExtSound_empty (pairSlowSymAddr pl entry) vecPod32PairEmplaceBackSlow_ccTable
      (pairSlowStackOf newStack deleteStack)
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (newV4Spec32 allocPre allocMid block reqBytes)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hnew
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, newV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, vecPod32NewSpec]
      exact Entails.rfl
    · intro _ rb' _
      dsimp only [V4CallSpec.toCallSpec, newV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod32NewSpec]
      exact Entails.rfl
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := newV4Spec32 allocPre allocMid block reqBytes)
    pairSlow_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  have hMcFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyV4Spec32 slice)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hmemcpy
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
    · intro rb rb' _
      dsimp only [V4CallSpec.toCallSpec, memcpyV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, memcpyUninitSpec]
      exact Entails.rfl
  have h2 := arm64ExtSound_withCall h1 (sym := 1) (ccId := 2)
    (spec := memcpyV4Spec32 slice)
    pairSlow_cc2
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega))
    hMcFn
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (delV4Spec32 allocMid allocPost block cap oldBuf)) := by
    by_cases h0c : cap = 0
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, delV4Spec32, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hne, _, _, _⟩
      exact (hne h0c).elim
    · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hdel h0c)
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, delV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, vecPod32DeleteSpec]
        exact pure_sepConj_elim_left fun ⟨_, h1, h2, h3⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, delV4Spec32, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod32DeleteSpec]
        exact Entails.rfl
  exact arm64ExtSound_withCall h2 (sym := 2) (ccId := 3)
    (spec := delV4Spec32 allocMid allocPost block cap oldBuf)
    pairSlow_cc3
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 deleteStack .sysv (by omega) (by omega))
    hDelFn

private theorem pairSlow_pull_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym throwBadArraySym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod32PairEmplaceBackSlowId realId)
      (vecPod32PairEmplaceBackSlowSymMap throwLenSym throwBadArraySym)).atomAddr
      vecPod32PairEmplaceBackSlowCanonAtom.id = pl.atomAddr realId := by
  have hAtomId : vecPod32PairEmplaceBackSlowCanonAtom.id = canonVecPod32PairEmplaceBackSlowId := rfl
  rw [hAtomId]
  simp [pullPlacement0, vectorIdMap1]

private theorem pairSlow_pull_symAddr_std (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym throwBadArraySym : String)
    (sym : String) (h1 : sym ≠ vecPod32PairThrowLengthErrorSym)
    (h2 : sym ≠ stdThrowBadArrayNewLengthSym) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod32PairEmplaceBackSlowId realId)
      (vecPod32PairEmplaceBackSlowSymMap throwLenSym throwBadArraySym)).symAddr sym =
      pl.symAddr sym := by
  simp [pullPlacement0, vecPod32PairEmplaceBackSlowSymMap, h1, h2]

private theorem pairSlow_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String}
    (envCtx : Arm64EnvCtx) (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32PairSlowLiveVeneersLoaded real pl)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      vecPod32PairEmplaceBackSlow_ccTable.lookup cId = some c →
      callConvToCallSig? c (pairSlowStackOf newStack deleteStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (pairSlowSymAddr pl (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 1 0 0 0 false) (96 + Nat.max newStack deleteStack) .sysv
      vecPod32PairEmplaceBackSlow_l2 := by
  let idMap := vectorIdMap1 canonVecPod32PairEmplaceBackSlowId real.id
  let symMap := vecPod32PairEmplaceBackSlowSymMap throwLenSym throwBadArraySym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded vecPod32PairEmplaceBackSlowCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod32PairEmplaceBackSlow_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecPod32PairEmplaceBackSlowCanonAtom
      vecPod32PairEmplaceBackSlow_hints pl' :=
    Entails.trans hVenLive (pairSlow_pull_liveVeneers hMatch)
  let stackOf := pairSlowStackOf newStack deleteStack
  have hStackLe : ∀ d ∈ vecPod32PairEmplaceBackSlow_hints.callees,
      stackOf d.sym ≤ Nat.max newStack deleteStack := by
    intro d hd
    simp only [vecPod32PairEmplaceBackSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_max_right _ _
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    vecPod32PairEmplaceBackSlowCanonAtom pl' ctx
    vecPod32PairEmplaceBackSlow_ccTable vecPod32PairEmplaceBackSlow_cc
    vecPod32PairEmplaceBackSlow_hints vecPod32PairEmplaceBackSlow_l1 envCtx
    (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) pairSlow_noTls hCode' hVen'
    vecPod32PairEmplaceBackSlow_atom_ok hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [vecPod32PairEmplaceBackSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl.symAddr "_Znwm"
          rw [BitVec.add_zero]
          exact pairSlow_pull_symAddr_std pl real.id throwLenSym throwBadArraySym "_Znwm"
            (by decide) (by decide)
        simpa [pairSlowSymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" := by
          change pl'.symAddr "memcpy" + 0#64 = pl.symAddr "memcpy"
          rw [BitVec.add_zero]
          exact pairSlow_pull_symAddr_std pl real.id throwLenSym throwBadArraySym "memcpy"
            (by decide) (by decide)
        simpa [pairSlowSymAddr, hSym] using hSpec
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = pl.symAddr "_ZdlPvm" := by
          change pl'.symAddr "_ZdlPvm" + 0#64 = pl.symAddr "_ZdlPvm"
          rw [BitVec.add_zero]
          exact pairSlow_pull_symAddr_std pl real.id throwLenSym throwBadArraySym "_ZdlPvm"
            (by decide) (by decide)
        simpa [pairSlowSymAddr, hSym] using hSpec)
  have hLo2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := vecPod32PairEmplaceBackSlow_l2)
    (fnLo := vecPod32PairEmplaceBackSlow_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecPod32PairEmplaceBackSlow_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1).forget
  have hEntryEq : pl'.atomAddr vecPod32PairEmplaceBackSlowCanonAtom.id = pl.atomAddr real.id :=
    pairSlow_pull_atomAddr pl real.id throwLenSym throwBadArraySym
  simpa only [hEntryEq, pairSlow_cc_eq, pairSlow_frame_eq] using hLo2

/-! ## 8. Public 2-Arg Pair Slow-Path Theorems (Parametric, Live-Veneers, `AtomVeneersLoaded`, & `CxxAbiIface`) -/

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for any LLVM 22 32-byte 2-argument
    `std::pair<Pod16, Pod16>` `emplace_back` slow-path growth lambda matching
    `vecPod32PairEmplaceBackSlowCanonAtom`, requiring only live-site veneers (`0x74`, `0xa4`,
    `0xbc`; dead throw sites `0xe4`, `0xe8` unconstrained). -/
theorem libcxx_vecPod32Pair_emplace_back_slow_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (oldEndVal : BitVec 64) (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32PairSlowLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32PairEmplaceBackSlowCallSpec elemRep block allocPre allocMid allocPost
        closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
        xs newElem firstBytes secondBytes oldEndVal newStack deleteStack) := by
  let entry := pl.atomAddr real.id
  let ext := pairSlowExt pl entry allocPre allocMid allocPost block
    (32 * vecPod32NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf
  let stackOf := pairSlowStackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    pairSlowExt_sound allocPre allocMid allocPost block
      (32 * vecPod32NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf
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
        (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv vecPod32PairEmplaceBackSlow_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact pairSlow_lower_liveVeneers envCtx newStack deleteStack hMatch hCode hVenLive hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 0)
    (sn := 96 + Nat.max newStack deleteStack)
    (fn := vecPod32PairEmplaceBackSlow_l2)
    (spec := vecPod32PairEmplaceBackSlowCallSpec elemRep block allocPre allocMid allocPost
      closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
      xs newElem firstBytes secondBytes oldEndVal newStack deleteStack)
    hExt pairSlow_cc0 rfl (by simp [stackOf, pairSlowStackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecPod32PairEmplaceBackSlowCallSpec,
    CallSpec.ofAbiSpec, vecPod32PairEmplaceBackSlowSpec]
  refine matchGprList_elim 1 args _
    (fun a => wpProgCall arm64V4Arch .erased pairSlowProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 1 a fun _ => matchGprList 0 rets fun _ =>
        ptsToU64 closurePtr dqClos endSlotPtr ∗
        ptsToU64 (closurePtr + 8#64) dqClos firstPtr ∗
        ptsToU64 (closurePtr + 16#64) dqClos secondPtr ∗
        ptsToU64 (closurePtr + 24#64) dqClos vecPtr ∗
        ptsTo firstPtr dqFirst firstBytes ∗
        ptsTo secondPtr dqSecond secondBytes ∗
        (∃ₛ newBuf : BitVec 64,
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) ∗
          CxxVecAtPtr block 32 elemRep vecPtr (vecPod32NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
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
  exact pairSlow_wp elemRep elemBytes hElemLen hElemTo hElemFrom block
    allocPre allocMid allocPost closurePtr endSlotPtr firstPtr secondPtr vecPtr
    dqClos dqFirst dqSecond cap oldBuf xs newElem firstBytes secondBytes
    hFirstLen hSecondLen hPairBytes oldEndVal hCapLt

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` for `vecPod32PairEmplaceBackSlowCanonAtom`
    requiring only live-site veneers (`0x74`, `0xa4`, `0xbc`). -/
theorem libcxx_vecPod32Pair_emplace_back_slow_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (oldEndVal : BitVec 64) (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32PairSlowLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
        closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
        xs newElem firstBytes secondBytes oldEndVal newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0) (sn := 96 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod32Pair_emplace_back_slow_liveVeneers_fnSpecAt elemRep elemBytes
      hElemLen hElemTo hElemFrom block allocPre allocMid allocPost
      closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
      xs newElem firstBytes secondBytes hFirstLen hSecondLen hPairBytes oldEndVal
      newStack deleteStack hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for
    `libcxx_vecPod32Pair_emplace_back_slow_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod32Pair_emplace_back_slow_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (oldEndVal : BitVec 64) (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32PairEmplaceBackSlowCallSpec elemRep block allocPre allocMid allocPost
        closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
        xs newElem firstBytes secondBytes oldEndVal newStack deleteStack) :=
  libcxx_vecPod32Pair_emplace_back_slow_liveVeneers_fnSpecAt elemRep elemBytes
    hElemLen hElemTo hElemFrom block allocPre allocMid allocPost
    closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
    xs newElem firstBytes secondBytes hFirstLen hSecondLen hPairBytes oldEndVal
    newStack deleteStack hMatch hCode
    (Entails.trans hVen vecPod32PairSlowLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for
    `libcxx_vecPod32Pair_emplace_back_slow_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod32Pair_emplace_back_slow_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (oldEndVal : BitVec 64) (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
        closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
        xs newElem firstBytes secondBytes oldEndVal newStack deleteStack) :=
  libcxx_vecPod32Pair_emplace_back_slow_liveVeneers_abi_ok elemRep elemBytes
    hElemLen hElemTo hElemFrom block allocPre allocMid allocPost
    closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
    xs newElem firstBytes secondBytes hFirstLen hSecondLen hPairBytes oldEndVal
    newStack deleteStack hMatch hCode
    (Entails.trans hVen vecPod32PairSlowLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Budgeted `CxxAbiIface` specialization of `vecPod32PairEmplaceBackSlowSpec`. -/
@[expose] def vecPod32PairEmplaceBackSlowCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (oldEndVal : BitVec 64) (physAvail slotsAvail : Nat) : AbiSpec :=
  let reqBytes := 32 * vecPod32NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  vecPod32PairEmplaceBackSlowSpec elemRep cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (32 * cap)) slotsMid)
    closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
    xs newElem firstBytes secondBytes oldEndVal cxx.newStackNeed cxx.deleteStackNeed

/-- V2 `CallSpec` corresponding to `vecPod32PairEmplaceBackSlowCxxAbiSpec`. -/
@[expose] def vecPod32PairEmplaceBackSlowCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (oldEndVal : BitVec 64) (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (96 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecPod32PairEmplaceBackSlowCxxAbiSpec cxx elemRep closurePtr endSlotPtr
      firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf xs newElem
      firstBytes secondBytes oldEndVal physAvail slotsAvail)

/-- `CxxAbiIface` specialization of `libcxx_vecPod32Pair_emplace_back_slow_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod32Pair_emplace_back_slow_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (oldEndVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hMax : 32 * vecPod32NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (32 * vecPod32NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (32 * vecPod32NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32PairSlowLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32PairEmplaceBackSlowCxxAbiCallSpec cxx elemRep
        closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
        xs newElem firstBytes secondBytes oldEndVal physAvail slotsAvail) := by
  let reqBytes := 32 * vecPod32NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  have hPos : 1 ≤ reqBytes := by
    have : 1 ≤ vecPod32NewCap cap xs.length := by
      have : xs.length + 1 ≤ vecPod32NewCap cap xs.length := Nat.le_max_right _ _
      omega
    dsimp only [reqBytes]; omega
  refine libcxx_vecPod32Pair_emplace_back_slow_liveVeneers_fnSpecAt elemRep elemBytes
    hElemLen hElemTo hElemFrom cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (32 * cap)) slotsMid)
    closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
    xs newElem firstBytes secondBytes hFirstLen hSecondLen hPairBytes oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed
    hMatch hCode hVenLive
    (cxxAbi_vecPod32New_ok cxx hCxx reqBytes physAvail slotsAvail hPos hMax hPhys hSlots)
    hmemcpy
    (fun _ => by
      have hDel := AbiCallOk.mono_ctx hCxx
        (cxx.delete_sized_block_ok oldBuf (32 * cap) physMid slotsMid)
      refine AbiCallOk.conseq
        (spec := freeBlockBudgetSpec cxx.Heap cxx.Block oldBuf (32 * cap) physMid slotsMid cxx.deleteStackNeed)
        (spec' := vecPod32DeleteSpec (cxx.Heap physMid slotsMid)
          (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (32 * cap)) slotsMid)
          cxx.Block oldBuf (32 * cap) cxx.deleteStackNeed)
        (Nat.le_refl _) ?_ ?_ hDel
      · intro rb
        dsimp only [vecPod32DeleteSpec, freeBlockBudgetSpec]
        exact pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ =>
          pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl
      · intro _ _; exact Entails.rfl)

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` wrapper for
    `vecPod32PairEmplaceBackSlowCanonAtom`. -/
theorem libcxx_vecPod32Pair_emplace_back_slow_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (oldEndVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hMax : 32 * vecPod32NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (32 * vecPod32NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (32 * vecPod32NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32PairEmplaceBackSlowCxxAbiCallSpec cxx elemRep
        closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
        xs newElem firstBytes secondBytes oldEndVal physAvail slotsAvail) :=
  libcxx_vecPod32Pair_emplace_back_slow_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr firstPtr secondPtr vecPtr
    dqClos dqFirst dqSecond cap oldBuf xs newElem firstBytes secondBytes
    hFirstLen hSecondLen hPairBytes oldEndVal physAvail slotsAvail hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod32PairSlowLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod32PairEmplaceBackSlowCanonAtom`
    (live-only veneers). -/
theorem libcxx_vecPod32Pair_emplace_back_slow_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (oldEndVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hMax : 32 * vecPod32NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (32 * vecPod32NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (32 * vecPod32NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32PairSlowLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32PairEmplaceBackSlowCxxAbiSpec cxx elemRep
        closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
        xs newElem firstBytes secondBytes oldEndVal physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0)
    (sn := 96 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod32Pair_emplace_back_slow_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
      hElemLen hElemTo hElemFrom closurePtr endSlotPtr firstPtr secondPtr vecPtr
      dqClos dqFirst dqSecond cap oldBuf xs newElem firstBytes secondBytes
      hFirstLen hSecondLen hPairBytes oldEndVal physAvail slotsAvail hMax hPhys hSlots
      hMatch hCode hVenLive hmemcpy)

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod32PairEmplaceBackSlowCanonAtom`
    (`AtomVeneersLoaded`). -/
theorem libcxx_vecPod32Pair_emplace_back_slow_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr firstPtr secondPtr vecPtr : BitVec 64)
    (dqClos dqFirst dqSecond : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (oldEndVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hMax : 32 * vecPod32NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (32 * vecPod32NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (32 * vecPod32NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32PairEmplaceBackSlowCxxAbiSpec cxx elemRep
        closurePtr endSlotPtr firstPtr secondPtr vecPtr dqClos dqFirst dqSecond cap oldBuf
        xs newElem firstBytes secondBytes oldEndVal physAvail slotsAvail) :=
  libcxx_vecPod32Pair_emplace_back_slow_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr firstPtr secondPtr vecPtr
    dqClos dqFirst dqSecond cap oldBuf xs newElem firstBytes secondBytes
    hFirstLen hSecondLen hPairBytes oldEndVal physAvail slotsAvail hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod32PairSlowLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-! ## 9. 2-Arg Pair `emplace_back` Wrapper Specifications (`vecPod32PairEmplaceBackCanonAtom`) -/

/-- Capacity-exposed AAPCS64 `AbiSpec` for LLVM 22 32-byte 2-argument
    `std::__1::vector<std::pair<Pod16, Pod16>>::emplace_back(const Pod16&, const Pod16&)`
    (`vecPod32PairEmplaceBackCanonAtom`, `27` insns, `stackNeed := 64 + slowStack`) over
    `CxxVecAtPtr`, exposing the exact returned element pointer `rb'.x0 = newBuf + 32 * xs.length`. -/
@[expose] def vecPod32PairEmplaceBackPtrSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8)) (slowStack : Nat) : AbiSpec where
  stackNeed := 64 + slowStack
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = firstPtr ∧ rb.x2 = secondPtr ∧
      (xs.length = cap → vecPod32NewCap cap xs.length < 2 ^ 58)⌝ ∗
    ptsTo firstPtr dqFirst firstBytes ∗
    ptsTo secondPtr dqSecond secondBytes ∗
    CxxVecAtPtr block 32 elemRep vecPtr cap oldBuf xs ∗
    allocPre
  post := fun _ rb' =>
    let newCap := if xs.length < cap then cap else vecPod32NewCap cap xs.length
    ptsTo firstPtr dqFirst firstBytes ∗
    ptsTo secondPtr dqSecond secondBytes ∗
    (∃ₛ newBuf : BitVec 64,
      ⌜rb'.x0 = newBuf + BitVec.ofNat 64 (32 * xs.length)⌝ ∗
      CxxVecAtPtr block 32 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
    (if xs.length < cap then allocPre
     else if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod32PairEmplaceBackPtrSpec

/-- V2 `CallSpec` (3 GPR args, 1 GPR return) corresponding to `vecPod32PairEmplaceBackPtrSpec`. -/
@[expose] def vecPod32PairEmplaceBackPtrCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8)) (slowStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 3 1 (64 + slowStack) .sysv)
    (vecPod32PairEmplaceBackPtrSpec elemRep block allocPre allocMid allocPost
      vecPtr firstPtr secondPtr dqFirst dqSecond cap oldBuf xs newElem
      firstBytes secondBytes slowStack)

/-- Existential-`CxxVecAt` AAPCS64 `AbiSpec` for LLVM 22 32-byte 2-argument
    `std::__1::vector<std::pair<Pod16, Pod16>>::emplace_back(const Pod16&, const Pod16&)`
    (`vecPod32PairEmplaceBackCanonAtom`, `27` insns, `stackNeed := 64 + slowStack`), hiding
    capacity and buffer pointer inside `CxxVecAt`. -/
@[expose] def vecPod32PairEmplaceBackSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8)) (slowStack : Nat) : AbiSpec where
  stackNeed := 64 + slowStack
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = firstPtr ∧ rb.x2 = secondPtr ∧
      vecPod32EmplaceGrowCap xs.length < 2 ^ 58⌝ ∗
    ptsTo firstPtr dqFirst firstBytes ∗
    ptsTo secondPtr dqSecond secondBytes ∗
    CxxVecAt block 32 elemRep vecPtr xs ∗
    allocPre
  post := fun _ _ =>
    ptsTo firstPtr dqFirst firstBytes ∗
    ptsTo secondPtr dqSecond secondBytes ∗
    CxxVecAt block 32 elemRep vecPtr (xs ++ [newElem]) ∗
    (allocPre ∨ₛ (if xs.length = 0 then allocMid else allocPost))

#derive_abi_frames vecPod32PairEmplaceBackSpec

/-- V2 `CallSpec` (3 GPR args, 1 GPR return) corresponding to `vecPod32PairEmplaceBackSpec`. -/
@[expose] def vecPod32PairEmplaceBackCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8)) (slowStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 3 1 (64 + slowStack) .sysv)
    (vecPod32PairEmplaceBackSpec elemRep block allocPre allocMid allocPost
      vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
      firstBytes secondBytes slowStack)

/-- Budgeted `CxxAbiIface` specialization of `vecPod32PairEmplaceBackSpec` over `CxxVecAt`. -/
@[expose] def vecPod32PairEmplaceBackCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 160 + Nat.max cxx.newStackNeed cxx.deleteStackNeed
  pre := fun rb =>
    let reqBytes := 32 * vecPod32EmplaceGrowCap xs.length
    ⌜rb.x0 = vecPtr ∧ rb.x1 = firstPtr ∧ rb.x2 = secondPtr ∧
      reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail⌝ ∗
    ptsTo firstPtr dqFirst firstBytes ∗
    ptsTo secondPtr dqSecond secondBytes ∗
    CxxVecAt cxx.Block 32 elemRep vecPtr xs ∗
    cxx.Heap physAvail slotsAvail
  post := fun _ _ =>
    let reqBytes := 32 * vecPod32EmplaceGrowCap xs.length
    ptsTo firstPtr dqFirst firstBytes ∗
    ptsTo secondPtr dqSecond secondBytes ∗
    CxxVecAt cxx.Block 32 elemRep vecPtr (xs ++ [newElem]) ∗
    (∃ₛ phys' slots' : Nat,
      ⌜physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ phys' ∧
        slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slots'⌝ ∗
      cxx.Heap phys' slots')

#derive_abi_frames vecPod32PairEmplaceBackCxxAbiSpec

/-- V2 `CallSpec` corresponding to `vecPod32PairEmplaceBackCxxAbiSpec`. -/
@[expose] def vecPod32PairEmplaceBackCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 3 1 (160 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecPod32PairEmplaceBackCxxAbiSpec cxx elemRep vecPtr firstPtr secondPtr dqFirst dqSecond
      xs newElem firstBytes secondBytes physAvail slotsAvail)

end -- public section

/-! ## 10. Private V5 Environment & `MidProg` Proof for `vecPod32PairEmplaceBackCanonAtom` -/

private abbrev pairWrapAbPred : (AllocaId → BitVec 64) → Prop :=
  FrameChunksAbLayout vecPod32PairEmplaceBack_hints.frameSize vecPod32PairEmplaceBack_hints.chunks

private theorem pairWrap_ab1_eq {ab : AllocaId → BitVec 64} (hab : pairWrapAbPred ab) :
    ab 0 + 56#64 = ab 1 := by
  rcases hab with ⟨sp0, _, rfl⟩
  have h0 : frameChunkAllocaOff vecPod32PairEmplaceBack_hints.frameSize
      vecPod32PairEmplaceBack_hints.chunks 0 = -64 := by decide
  have h1 : frameChunkAllocaOff vecPod32PairEmplaceBack_hints.frameSize
      vecPod32PairEmplaceBack_hints.chunks 1 = -8 := by decide
  unfold frameChunkAllocaOff at h0 h1
  dsimp only [frameChunksAb]
  rw [h0, h1]
  dsimp only [L1.intToBv64]
  bv_omega

private def pairWrapProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := vecPod32PairEmplaceBack_l2, cc := 0, abPred := pairWrapAbPred }

private def pairWrapSymAddr (pl : LinkPlacement) (slowSym : String) (entry : BitVec 64) :
    SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr slowSym else entry

private def pairWrapStackOf (slowStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then slowStack else 64 + slowStack

private theorem pairWrap_cc0 :
    vecPod32PairEmplaceBack_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem pairWrap_cc1 :
    vecPod32PairEmplaceBack_ccTable.lookup 1 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem pairWrap_cc_eq :
    vecPod32PairEmplaceBack_cc = aapcs64CallConv 3 1 0 0 false := by decide

private theorem pairWrap_frame_eq :
    vecPod32PairEmplaceBack_hints.frameSize = 64 := by decide

private theorem pairWrap_noTls :
    fnUsesTlsBase vecPod32PairEmplaceBack_l1 = false := by decide

private theorem pairWrap_relocs_offset_check :
    vecPod32PairEmplaceBackCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then r.offset == 0x60 else true) = true := by
  decide

private theorem pairWrap_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {slowSym : String}
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true) :
    VecPod32PairEmplaceBackLiveVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod32PairEmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod32PairEmplaceBackId real.id)
          (vecPod32PairEmplaceBackSymMap slowSym)) := by
  unfold isVecPod32PairEmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := vectorIdMap1 canonVecPod32PairEmplaceBackId real.id
  let symMap := vecPod32PairEmplaceBackSymMap slowSym
  unfold VecPod32PairEmplaceBackLiveVeneersLoaded AtomVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp pairWrap_relocs_offset_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  simp only [hk, ↓reduceIte, beq_iff_eq] at hAll
  have hMem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hKind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hKind
  have hOff' : (remapReloc0 idMap symMap r).offset = 0x60 := by
    simpa [remapReloc0, remapReloc0For] using hAll
  have hVen' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    have hAtomId : vecPod32PairEmplaceBackCanonAtom.id = canonVecPod32PairEmplaceBackId := rfl
    rw [hAtomId] at hVen
    simpa [pullPlacement0, idMap, vectorIdMap1, remapReloc0, remapReloc0For] using hVen
  have hRes : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hRes]
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       r0.offset = 0x60 ∧ pl.veneerAt real.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜remapReloc0 idMap symMap r ∈ real.relocs ∧
       ((remapReloc0 idMap symMap r).kind = .call26 ∨
        (remapReloc0 idMap symMap r).kind = .jump26) ∧
       (remapReloc0 idMap symMap r).offset = 0x60 ∧
       pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗
        VeneerLoaded v
          (pl.resolveTarget (remapReloc0 idMap symMap r).target
            (remapReloc0 idMap symMap r).addend))) :=
    Entails.trans (sepForall_elim _ (remapReloc0 idMap symMap r)) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem', hKind', hOff', hVen'⟩))
      (sepImp_mp _ _)))

private def pairSlowCalleeV4Spec {α : Type}
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (firstPtr secondPtr vecPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8))
    (p : BitVec 64 × BitVec 64 × BitVec 64) : V4CallSpec SepProp :=
  let closurePtr := p.1
  let endSlotPtr := p.2.1
  let oldEndVal := p.2.2
  mkV4GprSpec 1 1 0
    (fun
      | [arg0] =>
        ⌜arg0 = closurePtr ∧ xs.length = cap ∧ vecPod32NewCap cap xs.length < 2 ^ 58⌝ ∗
        ptsToU64 closurePtr .full endSlotPtr ∗
        ptsToU64 (closurePtr + 8#64) .full firstPtr ∗
        ptsToU64 (closurePtr + 16#64) .full secondPtr ∗
        ptsToU64 (closurePtr + 24#64) .full vecPtr ∗
        ptsToU64 endSlotPtr .full oldEndVal ∗
        ptsTo firstPtr dqFirst firstBytes ∗
        ptsTo secondPtr dqSecond secondBytes ∗
        CxxVecAtPtr block 32 elemRep vecPtr cap oldBuf xs ∗
        allocPre
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [] =>
        let newCap := vecPod32NewCap cap xs.length
        ptsToU64 closurePtr .full endSlotPtr ∗
        ptsToU64 (closurePtr + 8#64) .full firstPtr ∗
        ptsToU64 (closurePtr + 16#64) .full secondPtr ∗
        ptsToU64 (closurePtr + 24#64) .full vecPtr ∗
        ptsTo firstPtr dqFirst firstBytes ∗
        ptsTo secondPtr dqSecond secondBytes ∗
        (∃ₛ newBuf : BitVec 64,
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) ∗
          CxxVecAtPtr block 32 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
        (if cap = 0 then allocMid else allocPost)
      | _ => ⌜False⌝)

private def pairWrapExt {α : Type} (pl : LinkPlacement) (slowSym : String) (entry : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (firstPtr secondPtr vecPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8)) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (pairWrapSymAddr pl slowSym entry) vecPod32PairEmplaceBack_ccTable
  ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam e0 0 1
    (pairSlowCalleeV4Spec elemRep block allocPre allocMid allocPost
      firstPtr secondPtr vecPtr dqFirst dqSecond cap oldBuf xs newElem firstBytes secondBytes)

private theorem pairWrap_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {slowSym : String} {entry : BitVec 64}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (hCapLt : xs.length = cap → vecPod32NewCap cap xs.length < 2 ^ 58) :
    (ptsTo firstPtr dqFirst firstBytes ∗
      ptsTo secondPtr dqSecond secondBytes ∗
      CxxVecAtPtr block 32 elemRep vecPtr cap oldBuf xs ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased pairWrapProg
        (pairWrapExt pl slowSym entry elemRep block allocPre allocMid allocPost
          firstPtr secondPtr vecPtr dqFirst dqSecond cap oldBuf xs newElem firstBytes secondBytes)
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
        [.int .w64 vecPtr, .int .w64 firstPtr, .int .w64 secondPtr]
        (fun rets =>
          match rets with
          | [.int .w64 retVal] =>
            let newCap := if xs.length < cap then cap else vecPod32NewCap cap xs.length
            ptsTo firstPtr dqFirst firstBytes ∗
            ptsTo secondPtr dqSecond secondBytes ∗
            (∃ₛ newBuf : BitVec 64,
              ⌜retVal = newBuf + BitVec.ofNat 64 (32 * xs.length)⌝ ∗
              CxxVecAtPtr block 32 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
            (if xs.length < cap then allocPre
             else if cap = 0 then allocMid else allocPost)
          | _ => ⌜False⌝) := by
  prog_inline
  intro ab hab
  have hAb1 : ab 0 + 56#64 = ab 1 := pairWrap_ab1_eq hab
  prog_alloca_split (ab 0) into [8, 8, 8, 8]
  unfold CxxVecAtPtr
  ipm enter as [[hFst, hSnd, [pure hVec, hB, hE, hCap, hBuf], hAlloc], hSt]
  have hBufPure :
      CxxVecBufOwn block 32 elemRep cap oldBuf xs ⊢
        ⌜xs.length ≤ cap ∧
         (cap = 0 → xs = [] ∧ oldBuf = 0#64) ∧
         (cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 32 * cap < 2 ^ 63)⌝ ∗
        CxxVecBufOwn block 32 elemRep cap oldBuf xs := by
    unfold CxxVecBufOwn
    by_cases h0 : cap = 0
    · subst h0; simp only [↓reduceIte]
      refine pure_elim fun ⟨hxs, hbuf⟩ => ?_
      subst hxs; subst hbuf
      exact pure_sepConj_intro_left
        ⟨Nat.zero_le 0, fun _ => ⟨rfl, rfl⟩, fun h => (h rfl).elim⟩
        (pure_intro ⟨rfl, rfl⟩)
    · simp only [h0, ↓reduceIte]
      ipm enter as [pure hP, hE, hU, hBlk]
      ipm frame!
      exact ⟨hP.1, fun _ => hP.2⟩
  ipm have [pure hBP, hBuf'] consuming hBuf by hBufPure
  rcases hBP with ⟨hLenLe, hCap0, hCapNz⟩
  ipm exit
  have hAdd32_24 : ab 0 + 32#64 + 24#64 = ab 1 := by
    have : ab 0 + 32#64 + 24#64 = ab 0 + 56#64 := by bv_omega
    rw [this, hAb1]
  have hAdd16_8 : ab 0 + 16#64 + 8#64 = ab 0 + 24#64 := by bv_omega
  have hAb1' : ab (0 + 1) = ab 0 + 32#64 + 24#64 := hAdd32_24.symm
  have hAb24 : ab 0 + 24#64 = ab 0 + 16#64 + 8#64 := hAdd16_8.symm
  rw [hAb1', hAb24]
  prog_steps_block
  by_cases hLt : xs.length < cap
  · have hCapNe : cap ≠ 0 := by omega
    obtain ⟨hOldNe, hOldLt63⟩ := hCapNz hCapNe
    have hUleFalse :
        (oldBuf + BitVec.ofNat 64 (32 * cap)).ule
          (oldBuf + BitVec.ofNat 64 (32 * xs.length)) = false := by
      simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      rw [Nat.mod_eq_of_lt (by omega : 32 * xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 32 * cap < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hUleFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold CxxVecBufOwn
    simp only [hCapNe, ↓reduceIte]
    have hSplitTail :
        ptsToUninit (oldBuf + BitVec.ofNat 64 (32 * xs.length)) (32 * (cap - xs.length)) =
        (ptsToUninit (oldBuf + BitVec.ofNat 64 (32 * xs.length)) 16 ∗
         ptsToUninit (oldBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64) 16 ∗
         ptsToUninit (oldBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) (32 * (cap - (xs.length + 1)))) := by
      have h1 := ptsToUninit_add (addr := oldBuf + BitVec.ofNat 64 (32 * xs.length))
        (m := 16) (n := 16 + 32 * (cap - (xs.length + 1))) (by omega)
      have h2 := ptsToUninit_add (addr := oldBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64)
        (m := 16) (n := 32 * (cap - (xs.length + 1))) (by omega)
      have hSum : 16 + (16 + 32 * (cap - (xs.length + 1))) = 32 * (cap - xs.length) := by omega
      have hAdd : oldBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64 + BitVec.ofNat 64 16 =
          oldBuf + BitVec.ofNat 64 (32 * (xs.length + 1)) :=
        bv64_newBuf32_add16_add16 oldBuf xs.length
      rw [hSum] at h1
      rw [hAdd] at h2
      rw [h1, h2]
    sep_rw [hSplitTail]
    prog_steps_block
    have hTakeFst : (firstBytes.drop 0).take MemW.w128.bytes = firstBytes := by
      rw [List.drop_zero, show MemW.w128.bytes = 16 from rfl, List.take_of_length_le (by omega)]
    have hTakeSnd : (secondBytes.drop 0).take MemW.w128.bytes = secondBytes := by
      rw [List.drop_zero, show MemW.w128.bytes = 16 from rfl, List.take_of_length_le (by omega)]
    rw [hTakeFst, hTakeSnd,
      Val.encodeLE_decodeLE .w128 hFirstLen,
      Val.encodeLE_decodeLE .w128 hSecondLen,
      bv64_newBuf32_add32 oldBuf xs.length]
    prog_steps_block
    have hSub32 : oldBuf + BitVec.ofNat 64 (32 * (xs.length + 1)) - 32#64 =
        oldBuf + BitVec.ofNat 64 (32 * xs.length) := by bv_omega
    rw [hSub32]
    have hMergeNewElem :
        (ptsTo (oldBuf + BitVec.ofNat 64 (32 * xs.length)) .full firstBytes ∗
         ptsTo (oldBuf + BitVec.ofNat 64 (32 * xs.length) + 16#64) .full secondBytes) =
        ptsTo (oldBuf + BitVec.ofNat 64 (32 * xs.length)) .full (elemBytes newElem) := by
      have hSp := AtomSep.ptsTo_split_at (addr := oldBuf + BitVec.ofNat 64 (32 * xs.length))
        (dq := .full) (bs := firstBytes ++ secondBytes) (n := 16)
        (by simp [hFirstLen, hSecondLen]) (by simp [hFirstLen, hSecondLen])
      have hTake : (firstBytes ++ secondBytes).take 16 = firstBytes := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hDrop : (firstBytes ++ secondBytes).drop 16 = secondBytes := by
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
      rw [hTake, hDrop] at hSp
      rw [hPairBytes, ← hSp]
    sep_rw [hMergeNewElem]
    rw [← hAb1']
    prog_reclaim
    have hElemsSnoc :
        (CxxElemsAt 32 elemRep oldBuf xs ∗
          ptsTo (oldBuf + BitVec.ofNat 64 (32 * xs.length)) .full (elemBytes newElem)) ⊢
        CxxElemsAt 32 elemRep oldBuf (xs ++ [newElem]) := by
      rw [cxxElemsAt_snoc]
      refine sepConj_mono_right _ (hElemFrom _ newElem ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 32 * xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hLt, hCapNe, ↓reduceIte, List.length_append, List.length_singleton]
    have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (oldBuf + BitVec.ofNat 64 (32 * (xs.length + 1)))) =
        ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) := rfl
    dsimp only [Val.encodeLE, Val.as64]
    rw [hE0Eq]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (sepExists_intro _ oldBuf))))
    have hPureNew : xs.length + 1 ≤ cap ∧ oldBuf ≠ 0#64 ∧ oldBuf.toNat + 32 * cap < 2 ^ 63 :=
      ⟨by omega, hOldNe, hOldLt63⟩
    refine Entails.trans (by sep_perm :
      _ ⊢ (CxxElemsAt 32 elemRep oldBuf xs ∗
            ptsTo (oldBuf + BitVec.ofNat 64 (32 * xs.length)) .full (elemBytes newElem)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hElemsSnoc) ?_
    ipm enter
    ipm frame!
  · have hEqCap : xs.length = cap := by omega
    have hCapLt' : vecPod32NewCap cap xs.length < 2 ^ 58 := hCapLt hEqCap
    have hUleTrue :
        (oldBuf + BitVec.ofNat 64 (32 * cap)).ule
          (oldBuf + BitVec.ofNat 64 (32 * xs.length)) = true := by
      rw [hEqCap]
      simp [BitVec.ule]
    rw [hUleTrue]
    simp only [↓reduceIte]
    prog_steps_block
    have hC0Eq : ptsTo (ab 0) .full (leBytes64 (ab 0 + 56#64)) =
        ptsToU64 (ab 0) .full (ab 1) := by
      rw [hAb1]; rfl
    have hC8Eq : ptsTo (ab 0 + 8#64) .full (leBytes64 firstPtr) =
        ptsToU64 (ab 0 + 8#64) .full firstPtr := rfl
    have hC16Eq : ptsTo (ab 0 + 16#64) .full (leBytes64 secondPtr) =
        ptsToU64 (ab 0 + 16#64) .full secondPtr := rfl
    have hC24Eq : ptsTo (ab 0 + 16#64 + 8#64) .full (leBytes64 vecPtr) =
        ptsToU64 (ab 0 + 24#64) .full vecPtr := by
      rw [hAdd16_8]; rfl
    have hEndEq : ptsTo (ab 0 + 32#64 + 24#64) .full (leBytes64 (oldBuf + BitVec.ofNat 64 (32 * xs.length))) =
        ptsToU64 (ab 1) .full (oldBuf + BitVec.ofNat 64 (32 * xs.length)) := by
      rw [hAdd32_24]; rfl
    have hRepackVec :
        (ptsToU64 vecPtr .full oldBuf ∗
          ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (32 * xs.length)) ∗
          ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (32 * cap)) ∗
          CxxVecBufOwn block 32 elemRep cap oldBuf xs) ⊢
        CxxVecAtPtr block 32 elemRep vecPtr cap oldBuf xs := by
      unfold CxxVecAtPtr
      exact pure_sepConj_intro_left hVec Entails.rfl
    rw [hC0Eq, hC8Eq, hC16Eq, hC24Eq, hEndEq]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 vecPtr .full oldBuf ∗
            ptsToU64 (vecPtr + 8#64) .full (oldBuf + BitVec.ofNat 64 (32 * xs.length)) ∗
            ptsToU64 (vecPtr + 16#64) .full (oldBuf + BitVec.ofNat 64 (32 * cap)) ∗
            CxxVecBufOwn block 32 elemRep cap oldBuf xs) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hRepackVec) ?_
    have hCallMem := ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self
      (Arm64EnvCtx.empty (pairWrapSymAddr pl slowSym entry) vecPod32PairEmplaceBack_ccTable)
      0 1
      (pairSlowCalleeV4Spec elemRep block allocPre allocMid allocPost
        firstPtr secondPtr vecPtr dqFirst dqSecond cap oldBuf xs newElem firstBytes secondBytes)
      (ab 0, ab 1, oldBuf + BitVec.ofNat 64 (32 * xs.length))
    prog_ext_call! hCallMem => _
    unfold CxxVecAtPtr
    ipm enter as [[hS0, hS8, hS16, hS24, hSFst, hSSnd, exists newBuf, [hSEnd, [pure hVec', hNB, hNE, hNCap, hNBuf]], hSAlloc], hSFrame]
    ipm exit
    rw [hAdd32_24]
    prog_steps_block
    prog_steps_block
    have hSub32 : newBuf + BitVec.ofNat 64 (32 * (xs.length + 1)) - 32#64 =
        newBuf + BitVec.ofNat 64 (32 * xs.length) := by bv_omega
    rw [hSub32]
    have hAb1Def : ab 1 = ab (0 + 1) := rfl
    rw [hAb1Def]
    prog_reclaim
    simp only [hLt, ↓reduceIte, List.length_append, List.length_singleton]
    dsimp only [Val.encodeLE, Val.as64]
    have hNE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1)))) =
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (32 * (xs.length + 1))) := rfl
    rw [hNE0Eq]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (sepExists_intro _ newBuf))))
    ipm enter
    ipm frame!

private theorem pairWrapExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {slowSym : String} {entry : BitVec 64}
    {α : Type} (elemRep : BitVec 64 → α → SepProp)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (firstPtr secondPtr vecPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8)) (newStack deleteStack : Nat)
    (hslow : xs.length = cap → ∀ (closurePtr endSlotPtr oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          closurePtr endSlotPtr firstPtr secondPtr vecPtr .full dqFirst dqSecond
          cap oldBuf xs newElem firstBytes secondBytes oldEndVal newStack deleteStack)) :
    Arm64ExtSound onExit ctx
      (pairWrapExt pl slowSym entry elemRep block allocPre allocMid allocPost
        firstPtr secondPtr vecPtr dqFirst dqSecond cap oldBuf xs newElem firstBytes secondBytes)
      (pairWrapStackOf (96 + Nat.max newStack deleteStack)) .sysv := by
  let slowStack := 96 + Nat.max newStack deleteStack
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (pairWrapSymAddr pl slowSym entry) vecPod32PairEmplaceBack_ccTable)
      (pairWrapStackOf slowStack) .sysv :=
    arm64ExtSound_empty (pairWrapSymAddr pl slowSym entry) vecPod32PairEmplaceBack_ccTable
      (pairWrapStackOf slowStack)
  refine arm64ExtSound_withCallFam h0 pairWrap_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 0 slowStack .sysv (by omega) (by omega))
    fun ⟨closurePtr, endSlotPtr, oldEndVal⟩ => ?_
  by_cases hEq : xs.length = cap
  · refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (hslow hEq closurePtr endSlotPtr oldEndVal)
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, pairSlowCalleeV4Spec, mkV4GprSpec, CallSig.c,
        CallSig.readArgs, RegLoc.read, List.map, matchGprList, vecPod32PairEmplaceBackSlowSpec]
      exact pure_sepConj_elim_left fun ⟨hx0, _, hCapLt⟩ =>
        pure_sepConj_intro_left ⟨hx0, hCapLt⟩ Entails.rfl
    · intro _ _ _
      dsimp only [V4CallSpec.toCallSpec, pairSlowCalleeV4Spec, mkV4GprSpec, CallSig.c,
        CallSig.readArgs, CallSig.readRets, RegLoc.read, List.map, matchGprList,
        vecPod32PairEmplaceBackSlowSpec]
      exact Entails.rfl
  · refine fnSpecAt_of_abiCallOk ?_
    apply AbiCallOk.of_exact_stack; intro rb0 _
    dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, pairSlowCalleeV4Spec, mkV4GprSpec,
      CallSig.c, CallSig.readArgs]
    rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
    dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
    sym_open_inv as ⟨_, hEq', _⟩
    exact (hEq hEq').elim

private theorem pairWrap_pull_atomAddr (pl : LinkPlacement) (realId : AtomId) (slowSym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod32PairEmplaceBackId realId)
      (vecPod32PairEmplaceBackSymMap slowSym)).atomAddr vecPod32PairEmplaceBackCanonAtom.id =
      pl.atomAddr realId := by
  have hAtomId : vecPod32PairEmplaceBackCanonAtom.id = canonVecPod32PairEmplaceBackId := rfl
  rw [hAtomId]
  simp [pullPlacement0, vectorIdMap1]

private theorem pairWrap_pull_symAddr (pl : LinkPlacement) (realId : AtomId) (slowSym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod32PairEmplaceBackId realId)
      (vecPod32PairEmplaceBackSymMap slowSym)).symAddr vecPod32PairEmplaceBackSlowSym =
      pl.symAddr slowSym := by
  simp [pullPlacement0, vecPod32PairEmplaceBackSymMap]

private theorem pairWrap_pull_undefWeak (pl : LinkPlacement) (realId : AtomId) (slowSym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod32PairEmplaceBackId realId)
      (vecPod32PairEmplaceBackSymMap slowSym)).undefWeak vecPod32PairEmplaceBackSlowSym =
      pl.undefWeak slowSym := by
  simp [pullPlacement0, vecPod32PairEmplaceBackSymMap]

private theorem pairWrap_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    (envCtx : Arm64EnvCtx) (slowStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32PairEmplaceBackLiveVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      vecPod32PairEmplaceBack_ccTable.lookup cId = some c →
      callConvToCallSig? c (pairWrapStackOf slowStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (pairWrapSymAddr pl slowSym (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 3 1 0 0 false) (64 + slowStack) .sysv
      pairWrapAbPred vecPod32PairEmplaceBack_l2 := by
  let idMap := vectorIdMap1 canonVecPod32PairEmplaceBackId real.id
  let symMap := vecPod32PairEmplaceBackSymMap slowSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded vecPod32PairEmplaceBackCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod32PairEmplaceBack_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded vecPod32PairEmplaceBackCanonAtom pl' :=
    Entails.trans hVenLive (pairWrap_pull_liveVeneers hMatch)
  let stackOf := pairWrapStackOf slowStack
  have hStackLe : ∀ d ∈ vecPod32PairEmplaceBack_hints.callees,
      stackOf d.sym ≤ slowStack := by
    intro d hd
    simp only [vecPod32PairEmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    exact Nat.le_refl _
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
    vecPod32PairEmplaceBackCanonAtom pl' ctx
    vecPod32PairEmplaceBack_ccTable vecPod32PairEmplaceBack_cc
    vecPod32PairEmplaceBack_hints vecPod32PairEmplaceBack_l1 envCtx
    slowStack (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) hCode' hVen'
    vecPod32PairEmplaceBack_atom_ok vecPod32PairEmplaceBack_no_tpidr hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [vecPod32PairEmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl
      refine ⟨?_, ?_⟩
      · change pl'.undefWeak vecPod32PairEmplaceBackSlowSym = false
        rw [pairWrap_pull_undefWeak pl real.id slowSym]
        exact hndef
      · have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym vecPod32PairEmplaceBackSlowSym true) 0 =
            pl.symAddr slowSym := by
          change pl'.symAddr vecPod32PairEmplaceBackSlowSym + 0#64 = pl.symAddr slowSym
          rw [BitVec.add_zero]
          exact pairWrap_pull_symAddr pl real.id slowSym
        have hSymGoal : pl'.resolveTarget (.sym "_ZZNSt3__16vectorINS_4pairI5Pod16S2_EENS_9allocatorIS3_EEE12emplace_backIJRS2_S6_EEERS3_DpOT_ENKUlvE0_clEv" true) 0 =
            pl.symAddr slowSym := hSym
        rw [hSymGoal]
        simpa [pairWrapSymAddr] using hSpec)
  have hLo2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := vecPod32PairEmplaceBack_l2)
    (fnLo := vecPod32PairEmplaceBack_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecPod32PairEmplaceBack_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1
  have hEntryEq : pl'.atomAddr vecPod32PairEmplaceBackCanonAtom.id = pl.atomAddr real.id :=
    pairWrap_pull_atomAddr pl real.id slowSym
  simpa only [pairWrapAbPred, hEntryEq, pairWrap_cc_eq, pairWrap_frame_eq] using hLo2

/-! ## 11. Public 2-Arg Pair `emplace_back` Theorems (Parametric, Bundled, & `CxxAbiIface`) -/

public section

/-- Capacity-exposed ProofLib V5 Tier 0 `FnSpecAt` for any LLVM 22 32-byte 2-argument
    `std::__1::vector<std::pair<Pod16, Pod16>>::emplace_back(const Pod16&, const Pod16&)`
    matching `vecPod32PairEmplaceBackCanonAtom`, parameterized over the slow-path hook
    (live-only veneer at `0x60`). -/
theorem libcxx_vecPod32Pair_emplace_back_ptr_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32PairEmplaceBackLiveVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hslow : xs.length = cap → ∀ (closurePtr endSlotPtr oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          closurePtr endSlotPtr firstPtr secondPtr vecPtr .full dqFirst dqSecond
          cap oldBuf xs newElem firstBytes secondBytes oldEndVal newStack deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32PairEmplaceBackPtrCallSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond cap oldBuf xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) := by
  let entry := pl.atomAddr real.id
  let slowStack := 96 + Nat.max newStack deleteStack
  let ext := pairWrapExt pl slowSym entry elemRep block allocPre allocMid allocPost
    firstPtr secondPtr vecPtr dqFirst dqSecond cap oldBuf xs newElem firstBytes secondBytes
  let stackOf := pairWrapStackOf slowStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    pairWrapExt_sound elemRep block allocPre allocMid allocPost
      firstPtr secondPtr vecPtr dqFirst dqSecond cap oldBuf xs newElem
      firstBytes secondBytes newStack deleteStack hslow
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr 1) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf 1) .sysv pairWrapAbPred
        vecPod32PairEmplaceBack_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact pairWrap_lower_liveVeneers envCtx slowStack hMatch hCode hVenLive hndef hEnvCalls
  have hLinked : Arm64ProgLinked onExit ctx pairWrapProg ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add pairWrap_cc0 hLower
  let spec := vecPod32PairEmplaceBackPtrCallSpec elemRep block allocPre allocMid allocPost
    vecPtr firstPtr secondPtr dqFirst dqSecond cap oldBuf xs newElem
    firstBytes secondBytes slowStack
  have hAbi := abiCallOk_of_wpProgCall (sym := 1) (ccId := 0) (tp := 0#64)
    (spec := V4CallSpec.ofCallSpecExact 0 3 1 spec)
    hLinked pairWrap_cc0
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 (stackOf 1) .sysv (by omega) (by omega))
    (fun args => by
      dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, spec,
        vecPod32PairEmplaceBackPtrCallSpec, CallSpec.ofAbiSpec, vecPod32PairEmplaceBackPtrSpec]
      refine matchGprList_elim 3 args _
        (fun a => wpProgCall arm64V4Arch .erased pairWrapProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o) 1 0 a
          (fun rets => matchGprList 3 a fun _ => matchGprList 1 rets fun rvals =>
            let rb' := CallSig.regsOfVals (CallSig.c 3 1 (64 + slowStack) .sysv).retLocs
              (rvals.map AbiVal.gpr)
            ptsTo firstPtr dqFirst firstBytes ∗
            ptsTo secondPtr dqSecond secondBytes ∗
            (∃ₛ newBuf : BitVec 64,
              ⌜rb'.x0 = newBuf + BitVec.ofNat 64 (32 * xs.length)⌝ ∗
              CxxVecAtPtr block 32 elemRep vecPtr
                (if xs.length < cap then cap else vecPod32NewCap cap xs.length)
                newBuf (xs ++ [newElem])) ∗
            (if xs.length < cap then allocPre else if cap = 0 then allocMid else allocPost)))
        fun vals hVals => ?_
      rcases vals with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> try simp at hVals
      dsimp only [matchGprList, CallSig.c]
      rw [show RegLoc.gprs 3 = [RegLoc.x 0, RegLoc.x 1, RegLoc.x 2] from rfl]
      dsimp only [CallSig.regsOfVals, RegLoc.write, writeGpr8, AbiVal.as64, List.map]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hCapLt⟩ => ?_
      subst x0; subst x1; subst x2
      dsimp only [matchGprList]
      have hPostEq : (fun rets => matchGprList 1 rets fun rvals =>
          ptsTo firstPtr dqFirst firstBytes ∗
          ptsTo secondPtr dqSecond secondBytes ∗
          (∃ₛ newBuf : BitVec 64,
            ⌜(CallSig.regsOfVals (RegLoc.gprs 1) (List.map AbiVal.gpr rvals)).x0 =
              newBuf + BitVec.ofNat 64 (32 * xs.length)⌝ ∗
            CxxVecAtPtr block 32 elemRep vecPtr
              (if xs.length < cap then cap else vecPod32NewCap cap xs.length)
              newBuf (xs ++ [newElem])) ∗
          (if xs.length < cap then allocPre else if cap = 0 then allocMid else allocPost)) =
        (fun rets => match rets with
          | [.int .w64 retVal] =>
            let newCap := if xs.length < cap then cap else vecPod32NewCap cap xs.length
            ptsTo firstPtr dqFirst firstBytes ∗
            ptsTo secondPtr dqSecond secondBytes ∗
            (∃ₛ newBuf : BitVec 64,
              ⌜retVal = newBuf + BitVec.ofNat 64 (32 * xs.length)⌝ ∗
              CxxVecAtPtr block 32 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
            (if xs.length < cap then allocPre else if cap = 0 then allocMid else allocPost)
          | _ => ⌜False⌝) := by
        funext r
        rcases r with _ | ⟨v, _ | _⟩
        · rfl
        · cases v with
          | int w x => cases w <;> rfl
          | v128 _ => rfl
          | bool _ => rfl
        · cases v with
          | int w _ => cases w <;> rfl
          | v128 _ => rfl
          | bool _ => rfl
      rw [hPostEq]
      exact pairWrap_wp elemRep elemBytes hElemFrom block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond cap oldBuf xs newElem
        firstBytes secondBytes hFirstLen hSecondLen hPairBytes hCapLt)
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (spec := spec) (nArgs := 3) (nRets := 1)
    (sn := 64 + slowStack) rfl (by simp [stackOf, pairWrapStackOf]) hAbi

/-- Capacity-exposed ProofLib V5 Tier 0 `AbiCallOk` for `vecPod32PairEmplaceBackCanonAtom`
    parameterized over the slow-path hook (live-only veneer at `0x60`). -/
theorem libcxx_vecPod32Pair_emplace_back_ptr_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32PairEmplaceBackLiveVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hslow : xs.length = cap → ∀ (closurePtr endSlotPtr oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          closurePtr endSlotPtr firstPtr secondPtr vecPtr .full dqFirst dqSecond
          cap oldBuf xs newElem firstBytes secondBytes oldEndVal newStack deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32PairEmplaceBackPtrSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond cap oldBuf xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 3) (nRets := 1)
    (sn := 64 + (96 + Nat.max newStack deleteStack))
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod32Pair_emplace_back_ptr_liveVeneers_fnSpecAt elemRep elemBytes hElemFrom
      block allocPre allocMid allocPost vecPtr firstPtr secondPtr dqFirst dqSecond
      cap oldBuf xs newElem firstBytes secondBytes hFirstLen hSecondLen hPairBytes
      newStack deleteStack hMatch hCode hVenLive hndef hslow)

/-- Capacity-exposed `AtomVeneersLoaded` `FnSpecAt` wrapper for `vecPod32PairEmplaceBackCanonAtom`. -/
theorem libcxx_vecPod32Pair_emplace_back_ptr_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hslow : xs.length = cap → ∀ (closurePtr endSlotPtr oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          closurePtr endSlotPtr firstPtr secondPtr vecPtr .full dqFirst dqSecond
          cap oldBuf xs newElem firstBytes secondBytes oldEndVal newStack deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32PairEmplaceBackPtrCallSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond cap oldBuf xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) :=
  libcxx_vecPod32Pair_emplace_back_ptr_liveVeneers_fnSpecAt elemRep elemBytes hElemFrom
    block allocPre allocMid allocPost vecPtr firstPtr secondPtr dqFirst dqSecond
    cap oldBuf xs newElem firstBytes secondBytes hFirstLen hSecondLen hPairBytes
    newStack deleteStack hMatch hCode
    (Entails.trans hVen vecPod32PairEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hndef hslow

/-- Capacity-exposed `AtomVeneersLoaded` `AbiCallOk` wrapper for `vecPod32PairEmplaceBackCanonAtom`. -/
theorem libcxx_vecPod32Pair_emplace_back_ptr_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hslow : xs.length = cap → ∀ (closurePtr endSlotPtr oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          closurePtr endSlotPtr firstPtr secondPtr vecPtr .full dqFirst dqSecond
          cap oldBuf xs newElem firstBytes secondBytes oldEndVal newStack deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32PairEmplaceBackPtrSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond cap oldBuf xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) :=
  libcxx_vecPod32Pair_emplace_back_ptr_liveVeneers_abi_ok elemRep elemBytes hElemFrom
    block allocPre allocMid allocPost vecPtr firstPtr secondPtr dqFirst dqSecond
    cap oldBuf xs newElem firstBytes secondBytes hFirstLen hSecondLen hPairBytes
    newStack deleteStack hMatch hCode
    (Entails.trans hVen vecPod32PairEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hndef hslow

/-- Existential-`CxxVecAt` ProofLib V5 Tier 0 `AbiCallOk` for `vecPod32PairEmplaceBackCanonAtom`
    parameterized over the slow-path hook (live-only veneer at `0x60`). -/
theorem libcxx_vecPod32Pair_emplace_back_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32PairEmplaceBackLiveVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hslow : ∀ (closurePtr endSlotPtr oldBuf oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          closurePtr endSlotPtr firstPtr secondPtr vecPtr .full dqFirst dqSecond
          xs.length oldBuf xs newElem firstBytes secondBytes oldEndVal newStack deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32PairEmplaceBackSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [vecPod32PairEmplaceBackSpec]
  unfold CxxVecAt
  sym_open_inv as ⟨cap, oldBuf, hx0, hx1, hx2, hGrowLt⟩
  have hAtPtrLen : CxxVecAtPtr block 32 elemRep vecPtr cap oldBuf xs ⊢
      ⌜xs.length ≤ cap⌝ ∗ CxxVecAtPtr block 32 elemRep vecPtr cap oldBuf xs := by
    unfold CxxVecAtPtr CxxVecBufOwn
    by_cases h0 : cap = 0
    · subst h0; simp only [↓reduceIte]
      ipm enter as [pure hv, hB, hE, hC, pure hP]
      rcases hP with ⟨hxs, hbuf⟩
      subst hxs; subst hbuf
      ipm frame!
    · simp only [h0, ↓reduceIte]
      ipm enter as [pure hv, hB, hE, hC, pure hP, hEl, hUn, hBlk]
      have hLen : xs.length ≤ cap := hP.1
      ipm frame!
  sym_bupd (Entails.trans hAtPtrLen (bupd_intro _))
  sym_open_inv as ⟨hLenLe⟩
  have hPtr := libcxx_vecPod32Pair_emplace_back_ptr_liveVeneers_abi_ok elemRep elemBytes hElemFrom
    block allocPre allocMid allocPost vecPtr firstPtr secondPtr dqFirst dqSecond
    cap oldBuf xs newElem firstBytes secondBytes hFirstLen hSecondLen hPairBytes
    newStack deleteStack hMatch hCode hVenLive hndef
    (fun hEq closurePtr endSlotPtr oldEndVal => by
      subst hEq; exact hslow closurePtr endSlotPtr oldBuf oldEndVal)
  have hCall := hPtr rb0 (64 + (96 + Nat.max newStack deleteStack)) hsp (Nat.le_refl _)
  dsimp only [vecPod32PairEmplaceBackPtrSpec] at hCall
  refine Reaches.conseq ?_ (fun pc' => ?_) hCall
  · refine Entails.trans ?_ (by sep_perm :
      (⌜rb0.x0 = vecPtr ∧ rb0.x1 = firstPtr ∧ rb0.x2 = secondPtr ∧
        (xs.length = cap → vecPod32NewCap cap xs.length < 2 ^ 58)⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (64 + (96 + Nat.max newStack deleteStack)) ∗
          ptsTo firstPtr dqFirst firstBytes ∗
          ptsTo secondPtr dqSecond secondBytes ∗
          CxxVecAtPtr block 32 elemRep vecPtr cap oldBuf xs ∗
          allocPre)) ⊢ _)
    exact pure_sepConj_intro_left
      ⟨hx0, hx1, hx2, fun hEq => by subst hEq; exact hGrowLt⟩ (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))))
    let newCap := if xs.length < cap then cap else vecPod32NewCap cap xs.length
    have hPackVec :
        (∃ₛ newBuf : BitVec 64,
          ⌜rb'.x0 = newBuf + BitVec.ofNat 64 (32 * xs.length)⌝ ∗
          CxxVecAtPtr block 32 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ⊢
        CxxVecAt block 32 elemRep vecPtr (xs ++ [newElem]) := by
      unfold CxxVecAt
      exact sepExists_elim fun newBuf =>
        pure_sepConj_elim_left fun _ =>
          Entails.trans
            (sepExists_intro (fun b => CxxVecAtPtr block 32 elemRep vecPtr newCap b (xs ++ [newElem])) newBuf)
            (sepExists_intro (fun c => ∃ₛ b, CxxVecAtPtr block 32 elemRep vecPtr c b (xs ++ [newElem])) newCap)
    have hPackAlloc :
        (if xs.length < cap then allocPre else if cap = 0 then allocMid else allocPost) ⊢
        (allocPre ∨ₛ (if xs.length = 0 then allocMid else allocPost)) := by
      by_cases hLt : xs.length < cap
      · simp only [hLt, ↓reduceIte]; exact sepOr_intro_left _ _
      · simp only [hLt, ↓reduceIte]
        have hEq : cap = xs.length := by omega
        rw [hEq]; exact sepOr_intro_right _ _
    exact sepConj_mono hPackVec hPackAlloc

/-- Existential-`CxxVecAt` ProofLib V5 Tier 0 `FnSpecAt` for `vecPod32PairEmplaceBackCanonAtom`
    parameterized over the slow-path hook (live-only veneer at `0x60`). -/
theorem libcxx_vecPod32Pair_emplace_back_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod32PairEmplaceBackLiveVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hslow : ∀ (closurePtr endSlotPtr oldBuf oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          closurePtr endSlotPtr firstPtr secondPtr vecPtr .full dqFirst dqSecond
          xs.length oldBuf xs newElem firstBytes secondBytes oldEndVal newStack deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32PairEmplaceBackCallSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) :=
  fnSpecAt_of_abiCallOk_c 3 1
    (libcxx_vecPod32Pair_emplace_back_liveVeneers_abi_ok elemRep elemBytes hElemFrom
      block allocPre allocMid allocPost vecPtr firstPtr secondPtr dqFirst dqSecond
      xs newElem firstBytes secondBytes hFirstLen hSecondLen hPairBytes
      newStack deleteStack hMatch hCode hVenLive hndef hslow)

/-- Existential-`CxxVecAt` `AtomVeneersLoaded` `AbiCallOk` wrapper for
    `vecPod32PairEmplaceBackCanonAtom`. -/
theorem libcxx_vecPod32Pair_emplace_back_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hslow : ∀ (closurePtr endSlotPtr oldBuf oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          closurePtr endSlotPtr firstPtr secondPtr vecPtr .full dqFirst dqSecond
          xs.length oldBuf xs newElem firstBytes secondBytes oldEndVal newStack deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod32PairEmplaceBackSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) :=
  libcxx_vecPod32Pair_emplace_back_liveVeneers_abi_ok elemRep elemBytes hElemFrom
    block allocPre allocMid allocPost vecPtr firstPtr secondPtr dqFirst dqSecond
    xs newElem firstBytes secondBytes hFirstLen hSecondLen hPairBytes
    newStack deleteStack hMatch hCode
    (Entails.trans hVen vecPod32PairEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hndef hslow

/-- Existential-`CxxVecAt` `AtomVeneersLoaded` `FnSpecAt` wrapper for
    `vecPod32PairEmplaceBackCanonAtom`. -/
theorem libcxx_vecPod32Pair_emplace_back_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α)
    (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hslow : ∀ (closurePtr endSlotPtr oldBuf oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod32PairEmplaceBackSlowSpec elemRep block allocPre allocMid allocPost
          closurePtr endSlotPtr firstPtr secondPtr vecPtr .full dqFirst dqSecond
          xs.length oldBuf xs newElem firstBytes secondBytes oldEndVal newStack deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod32PairEmplaceBackCallSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) :=
  fnSpecAt_of_abiCallOk_c 3 1
    (libcxx_vecPod32Pair_emplace_back_abi_ok elemRep elemBytes hElemFrom
      block allocPre allocMid allocPost vecPtr firstPtr secondPtr dqFirst dqSecond
      xs newElem firstBytes secondBytes hFirstLen hSecondLen hPairBytes
      newStack deleteStack hMatch hCode hVen hndef hslow)

/-! ## 12. Bundled `vecPod32PairEmplaceBack` + `Slow` & `CxxAbiIface` End-to-End Theorems -/

/-- Bundled placement-generic `AbiCallOk` composing `vecPod32PairEmplaceBackCanonAtom` with
    `vecPod32PairEmplaceBackSlowCanonAtom` (live-only veneers on both atoms). -/
theorem libcxx_vecPod32Pair_emplace_back_bundled_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatchWrap : isVecPod32PairEmplaceBackAtom wrapAtom slowSym = true)
    (hMatchSlow : isVecPod32PairEmplaceBackSlowAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodeWrap : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVenWrapLive : ctx ⊢ VecPod32PairEmplaceBackLiveVeneersLoaded wrapAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlowLive : ctx ⊢ VecPod32PairSlowLiveVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32EmplaceGrowCap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : xs.length ≠ 0 → ∀ oldBuf : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * xs.length) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx
      (vecPod32PairEmplaceBackSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) :=
  libcxx_vecPod32Pair_emplace_back_liveVeneers_abi_ok elemRep elemBytes hElemFrom block
    allocPre allocMid allocPost vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
    firstBytes secondBytes hFirstLen hSecondLen hPairBytes newStack deleteStack
    hMatchWrap hCodeWrap hVenWrapLive hndef
    (fun closurePtr endSlotPtr oldBuf oldEndVal =>
      hSlowSym ▸ libcxx_vecPod32Pair_emplace_back_slow_liveVeneers_abi_ok elemRep elemBytes
        hElemLen hElemTo hElemFrom block allocPre allocMid allocPost
        closurePtr endSlotPtr firstPtr secondPtr vecPtr .full dqFirst dqSecond
        xs.length oldBuf xs newElem firstBytes secondBytes
        hFirstLen hSecondLen hPairBytes oldEndVal newStack deleteStack
        hMatchSlow hCodeSlow hVenSlowLive hnew hmemcpy (fun hne => hdel hne oldBuf))

/-- Bundled V2 `FnSpecAt` composing `vecPod32PairEmplaceBackCanonAtom` with
    `vecPod32PairEmplaceBackSlowCanonAtom` (live-only veneers on both atoms). -/
theorem libcxx_vecPod32Pair_emplace_back_bundled_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatchWrap : isVecPod32PairEmplaceBackAtom wrapAtom slowSym = true)
    (hMatchSlow : isVecPod32PairEmplaceBackSlowAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodeWrap : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVenWrapLive : ctx ⊢ VecPod32PairEmplaceBackLiveVeneersLoaded wrapAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlowLive : ctx ⊢ VecPod32PairSlowLiveVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32EmplaceGrowCap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : xs.length ≠ 0 → ∀ oldBuf : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * xs.length) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr wrapAtom.id)
      (vecPod32PairEmplaceBackCallSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) :=
  fnSpecAt_of_abiCallOk_c 3 1
    (libcxx_vecPod32Pair_emplace_back_bundled_liveVeneers_abi_ok elemRep elemBytes
      hElemLen hElemTo hElemFrom block allocPre allocMid allocPost
      vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem firstBytes secondBytes
      hFirstLen hSecondLen hPairBytes newStack deleteStack
      hMatchWrap hMatchSlow hSlowSym hCodeWrap hVenWrapLive hCodeSlow hVenSlowLive
      hndef hnew hmemcpy hdel)

/-- Bundled placement-generic `AbiCallOk` composing `vecPod32PairEmplaceBackCanonAtom` with
    `vecPod32PairEmplaceBackSlowCanonAtom` (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_vecPod32Pair_emplace_back_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatchWrap : isVecPod32PairEmplaceBackAtom wrapAtom slowSym = true)
    (hMatchSlow : isVecPod32PairEmplaceBackSlowAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodeWrap : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVenWrap : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32EmplaceGrowCap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : xs.length ≠ 0 → ∀ oldBuf : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * xs.length) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx
      (vecPod32PairEmplaceBackSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) :=
  libcxx_vecPod32Pair_emplace_back_bundled_liveVeneers_abi_ok elemRep elemBytes
    hElemLen hElemTo hElemFrom block allocPre allocMid allocPost
    vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem firstBytes secondBytes
    hFirstLen hSecondLen hPairBytes newStack deleteStack
    hMatchWrap hMatchSlow hSlowSym hCodeWrap
    (Entails.trans hVenWrap vecPod32PairEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hCodeSlow
    (Entails.trans hVenSlow vecPod32PairSlowLiveVeneersLoaded_of_atomVeneersLoaded)
    hndef hnew hmemcpy hdel

/-- Bundled V2 `FnSpecAt` composing `vecPod32PairEmplaceBackCanonAtom` with
    `vecPod32PairEmplaceBackSlowCanonAtom` (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_vecPod32Pair_emplace_back_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (newStack deleteStack : Nat)
    (hMatchWrap : isVecPod32PairEmplaceBackAtom wrapAtom slowSym = true)
    (hMatchSlow : isVecPod32PairEmplaceBackSlowAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodeWrap : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVenWrap : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod32NewSpec allocPre allocMid block (32 * vecPod32EmplaceGrowCap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : xs.length ≠ 0 → ∀ oldBuf : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod32DeleteSpec allocMid allocPost block oldBuf (32 * xs.length) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr wrapAtom.id)
      (vecPod32PairEmplaceBackCallSpec elemRep block allocPre allocMid allocPost
        vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
        firstBytes secondBytes (96 + Nat.max newStack deleteStack)) :=
  fnSpecAt_of_abiCallOk_c 3 1
    (libcxx_vecPod32Pair_emplace_back_bundled_abi_ok elemRep elemBytes
      hElemLen hElemTo hElemFrom block allocPre allocMid allocPost
      vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem firstBytes secondBytes
      hFirstLen hSecondLen hPairBytes newStack deleteStack
      hMatchWrap hMatchSlow hSlowSym hCodeWrap hVenWrap hCodeSlow hVenSlow
      hndef hnew hmemcpy hdel)

/-- `CxxAbiIface` end-to-end `AbiCallOk` theorem for 32-byte 2-arg
    `std::vector<std::pair<Pod16, Pod16>>::emplace_back` over `CxxVecAt`
    (live-only veneers on both atoms). -/
theorem libcxx_vecPod32Pair_emplace_back_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (physAvail slotsAvail : Nat)
    (hMatchWrap : isVecPod32PairEmplaceBackAtom wrapAtom slowSym = true)
    (hMatchSlow : isVecPod32PairEmplaceBackSlowAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodeWrap : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVenWrapLive : ctx ⊢ VecPod32PairEmplaceBackLiveVeneersLoaded wrapAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlowLive : ctx ⊢ VecPod32PairSlowLiveVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx
      (vecPod32PairEmplaceBackCxxAbiSpec cxx elemRep vecPtr firstPtr secondPtr dqFirst dqSecond
        xs newElem firstBytes secondBytes physAvail slotsAvail) := by
  let reqBytes := 32 * vecPod32EmplaceGrowCap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [vecPod32PairEmplaceBackCxxAbiSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hMax, hPhys, hSlots⟩
  have hPos : 1 ≤ reqBytes := by
    have h1 : xs.length + 1 ≤ vecPod32EmplaceGrowCap xs.length := Nat.le_max_right _ _
    dsimp only [reqBytes]; omega
  have hGrowLt : vecPod32EmplaceGrowCap xs.length < 2 ^ 58 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 63 := by decide
    omega
  have hBundled := libcxx_vecPod32Pair_emplace_back_bundled_liveVeneers_abi_ok
    elemRep elemBytes hElemLen hElemTo hElemFrom cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (32 * xs.length)) slotsMid)
    vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem firstBytes secondBytes
    hFirstLen hSecondLen hPairBytes cxx.newStackNeed cxx.deleteStackNeed
    hMatchWrap hMatchSlow hSlowSym hCodeWrap hVenWrapLive hCodeSlow hVenSlowLive hndef
    (cxxAbi_vecPod32New_ok cxx hCxx reqBytes physAvail slotsAvail hPos hMax hPhys hSlots)
    hmemcpy
    (fun _ oldBuf => by
      have hDel := AbiCallOk.mono_ctx hCxx
        (cxx.delete_sized_block_ok oldBuf (32 * xs.length) physMid slotsMid)
      refine AbiCallOk.conseq
        (spec := freeBlockBudgetSpec cxx.Heap cxx.Block oldBuf (32 * xs.length) physMid slotsMid cxx.deleteStackNeed)
        (spec' := vecPod32DeleteSpec (cxx.Heap physMid slotsMid)
          (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (32 * xs.length)) slotsMid)
          cxx.Block oldBuf (32 * xs.length) cxx.deleteStackNeed)
        (Nat.le_refl _) ?_ ?_ hDel
      · intro rb
        dsimp only [vecPod32DeleteSpec, freeBlockBudgetSpec]
        exact pure_sepConj_elim_left fun ⟨hx0', _, hne'⟩ =>
          pure_sepConj_intro_left ⟨hx0', hne'⟩ Entails.rfl
      · intro _ _; exact Entails.rfl)
  have hCall := hBundled rb0 (160 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) hsp
    (by dsimp only [vecPod32PairEmplaceBackSpec]; omega)
  dsimp only [vecPod32PairEmplaceBackSpec] at hCall
  refine Reaches.conseq ?_ (fun pc' => ?_) hCall
  · refine Entails.trans ?_ (by sep_perm :
      (⌜rb0.x0 = vecPtr ∧ rb0.x1 = firstPtr ∧ rb0.x2 = secondPtr ∧
        vecPod32EmplaceGrowCap xs.length < 2 ^ 58⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (160 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) ∗
          ptsTo firstPtr dqFirst firstBytes ∗
          ptsTo secondPtr dqSecond secondBytes ∗
          CxxVecAt cxx.Block 32 elemRep vecPtr xs ∗
          cxx.Heap physAvail slotsAvail)) ⊢ _)
    exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hGrowLt⟩ (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_))))))
    refine sepOr_elim ?_ ?_
    · refine Entails.trans
        (pure_sepConj_intro_left (⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ :
          physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
          slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail) Entails.rfl) ?_
      refine Entails.trans
        (sepExists_intro (fun slots' =>
          ⌜physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slots'⌝ ∗
          cxx.Heap physAvail slots') slotsAvail) ?_
      exact sepExists_intro (fun phys' => ∃ₛ slots',
        ⌜physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ phys' ∧
          slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slots'⌝ ∗
        cxx.Heap phys' slots') physAvail
    · by_cases h0 : xs.length = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
        refine Entails.trans
          (pure_sepConj_intro_left (⟨Nat.le_refl _, Nat.le_refl _⟩ :
            physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ physMid ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsMid) Entails.rfl) ?_
        refine Entails.trans
          (sepExists_intro (fun slots' =>
            ⌜physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ physMid ∧
              slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slots'⌝ ∗
            cxx.Heap physMid slots') slotsMid) ?_
        exact sepExists_intro (fun phys' => ∃ₛ slots',
          ⌜physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ phys' ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slots'⌝ ∗
          cxx.Heap phys' slots') physMid
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
        let physAfter := physMid + Mallocng.Pure.freePhysRefund (32 * xs.length)
        refine Entails.trans
          (pure_sepConj_intro_left (⟨Nat.le_add_right _ _, Nat.le_refl _⟩ :
            physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ physAfter ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsMid) Entails.rfl) ?_
        refine Entails.trans
          (sepExists_intro (fun slots' =>
            ⌜physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ physAfter ∧
              slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slots'⌝ ∗
            cxx.Heap physAfter slots') slotsMid) ?_
        exact sepExists_intro (fun phys' => ∃ₛ slots',
          ⌜physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ phys' ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slots'⌝ ∗
          cxx.Heap phys' slots') physAfter

/-- `CxxAbiIface` end-to-end V2 `FnSpecAt` theorem for 32-byte 2-arg
    `std::vector<std::pair<Pod16, Pod16>>::emplace_back` over `CxxVecAt`
    (live-only veneers on both atoms). -/
theorem libcxx_vecPod32Pair_emplace_back_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (physAvail slotsAvail : Nat)
    (hMatchWrap : isVecPod32PairEmplaceBackAtom wrapAtom slowSym = true)
    (hMatchSlow : isVecPod32PairEmplaceBackSlowAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodeWrap : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVenWrapLive : ctx ⊢ VecPod32PairEmplaceBackLiveVeneersLoaded wrapAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlowLive : ctx ⊢ VecPod32PairSlowLiveVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr wrapAtom.id)
      (vecPod32PairEmplaceBackCxxAbiCallSpec cxx elemRep vecPtr firstPtr secondPtr dqFirst dqSecond
        xs newElem firstBytes secondBytes physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk_c 3 1
    (libcxx_vecPod32Pair_emplace_back_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
      hElemLen hElemTo hElemFrom vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
      firstBytes secondBytes hFirstLen hSecondLen hPairBytes physAvail slotsAvail
      hMatchWrap hMatchSlow hSlowSym hCodeWrap hVenWrapLive hCodeSlow hVenSlowLive hndef hmemcpy)

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` `AbiCallOk` wrapper for 32-byte 2-arg
    `std::vector<std::pair<Pod16, Pod16>>::emplace_back` over `CxxVecAt`. -/
theorem libcxx_vecPod32Pair_emplace_back_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (physAvail slotsAvail : Nat)
    (hMatchWrap : isVecPod32PairEmplaceBackAtom wrapAtom slowSym = true)
    (hMatchSlow : isVecPod32PairEmplaceBackSlowAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodeWrap : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVenWrap : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx
      (vecPod32PairEmplaceBackCxxAbiSpec cxx elemRep vecPtr firstPtr secondPtr dqFirst dqSecond
        xs newElem firstBytes secondBytes physAvail slotsAvail) :=
  libcxx_vecPod32Pair_emplace_back_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
    firstBytes secondBytes hFirstLen hSecondLen hPairBytes physAvail slotsAvail
    hMatchWrap hMatchSlow hSlowSym hCodeWrap
    (Entails.trans hVenWrap vecPod32PairEmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hCodeSlow
    (Entails.trans hVenSlow vecPod32PairSlowLiveVeneersLoaded_of_atomVeneersLoaded)
    hndef hmemcpy

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` V2 `FnSpecAt` wrapper for 32-byte 2-arg
    `std::vector<std::pair<Pod16, Pod16>>::emplace_back` over `CxxVecAt`. -/
theorem libcxx_vecPod32Pair_emplace_back_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 32)
    (hElemTo : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 32 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (vecPtr firstPtr secondPtr : BitVec 64) (dqFirst dqSecond : Dfrac)
    (xs : List α) (newElem : α) (firstBytes secondBytes : List (BitVec 8))
    (hFirstLen : firstBytes.length = 16) (hSecondLen : secondBytes.length = 16)
    (hPairBytes : elemBytes newElem = firstBytes ++ secondBytes)
    (physAvail slotsAvail : Nat)
    (hMatchWrap : isVecPod32PairEmplaceBackAtom wrapAtom slowSym = true)
    (hMatchSlow : isVecPod32PairEmplaceBackSlowAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodeWrap : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hVenWrap : ctx ⊢ AtomVeneersLoaded wrapAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr wrapAtom.id)
      (vecPod32PairEmplaceBackCxxAbiCallSpec cxx elemRep vecPtr firstPtr secondPtr dqFirst dqSecond
        xs newElem firstBytes secondBytes physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk_c 3 1
    (libcxx_vecPod32Pair_emplace_back_cxxAbi_abi_ok cxx hCxx elemRep elemBytes
      hElemLen hElemTo hElemFrom vecPtr firstPtr secondPtr dqFirst dqSecond xs newElem
      firstBytes secondBytes hFirstLen hSecondLen hPairBytes physAvail slotsAvail
      hMatchWrap hMatchSlow hSlowSym hCodeWrap hVenWrap hCodeSlow hVenSlow hndef hmemcpy)

end -- public section

end VerifiedLibraries.Libcxx.Vector
