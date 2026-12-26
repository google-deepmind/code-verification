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
import VerifiedLibraries.Libcxx.Generated.VecPod16EmplaceBackDecomp

/-!
# LLVM 22 `libc++` 16-Byte POD `std::__1::vector<T>` Growth & `push_back` Proofs

Placement-generic machine-code proofs for arbitrary 16-byte trivially-copyable POD element types
`α` over `CxxVecAt` / `CxxVecAtPtr` + `CxxElemsAt`:

1. **`vecPod16EmplaceBackCanonAtom`** (`220` B / `55` insns, `isVecPod16EmplaceBackAtom`):
   proved via **ProofLib V5 Tier 0 (`MidProg`)** over `VecPod16EmplaceBackDecomp`.
   Parameterized over arbitrary allocator predicates `(block, allocPre, allocMid, allocPost)` and
   arbitrary `_Znwm`, `memcpy`, and `_ZdlPvm` contracts, supporting live-only veneers
   (`0x70`, `0x98`, `0xb0`; dead throw sites `0xd4`, `0xd8` unconstrained) plus convenience
   `AtomVeneersLoaded` and `CxxAbiIface` specializations.
2. **`vecPod16PushBackCanonAtom`** (`96` B / `24` insns, `isVecPod16PushBackAtom`):
   non-decompilable 24-instruction wrapper (interleaved prologue/epilogue + post-indexed SIMD
   `str q0, [x8], #16`), proved via low-level V1 `AbiSpec` + `sym_*` over any `slowSym` contract
   matching `vecPod16EmplaceBackSpec`, together with bundled and `CxxAbiIface` end-to-end
   theorems over `CxxVecAt`.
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
open VerifiedLibraries.Libcxx.Generated.VecPod16EmplaceBackDecomp

/-! ## 1. Growth Capacity, Flat-POD Element Representation, & Live Veneers -/

public section

/-- New element capacity chosen by LLVM 22 `libc++` 16-byte POD `std::vector<T>::emplace_back`
    slow-path growth (`max (2 * cap) (len + 1)`). -/
@[expose] def vecPod16NewCap (cap len : Nat) : Nat :=
  Nat.max (2 * cap) (len + 1)

/-- New element capacity chosen when `std::vector<T>::push_back` enters the slow path (`cap = len`,
    giving `1` when `len = 0` and `2 * len` when `len > 0`). -/
@[expose] def vecPod16PushGrowCap (len : Nat) : Nat :=
  vecPod16NewCap len len

/-- Canonical 16-byte flat-POD element representation backed by `elemBytes : α → List (BitVec 8)`. -/
@[expose] def pod16ElemRep {α : Type} (elemBytes : α → List (BitVec 8))
    (p : BitVec 64) (a : α) : SepProp :=
  ptsTo p .full (elemBytes a)

theorem flatMap_length_pod16 {α : Type} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 16) (xs : List α) :
    (xs.flatMap elemBytes).length = 16 * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.length_append, hLen x, ih, List.length_cons]
      omega

/-- Collapse a 16-byte POD `CxxElemsAt 16 elemRep` array into a single contiguous `ptsTo` slice. -/
theorem cxxElemsAt_pod16_to_ptsTo {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 16)
    (hTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (ptr : BitVec 64) (xs : List α) (hbnd : ptr.toNat + 16 * xs.length ≤ 2 ^ 64) :
    CxxElemsAt 16 elemRep ptr xs ⊢ ptsTo ptr .full (xs.flatMap elemBytes) := by
  induction xs generalizing ptr with
  | nil =>
      simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]
      exact Entails.rfl
  | cons x rest ih =>
      simp only [List.length_cons] at hbnd
      simp only [CxxElemsAt, List.flatMap_cons]
      have hRest : CxxElemsAt 16 elemRep (ptr + BitVec.ofNat 64 16) rest ⊢
          ptsTo (ptr + BitVec.ofNat 64 16) .full (rest.flatMap elemBytes) := by
        cases rest with
        | nil => simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]; exact Entails.rfl
        | cons y ys =>
            refine ih (ptr + BitVec.ofNat 64 16) ?_
            simp only [List.length_cons] at hbnd ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            omega
      refine Entails.trans (sepConj_mono (hTo ptr x (by omega)) hRest) ?_
      have hApp := ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := elemBytes x) (bs2 := rest.flatMap elemBytes)
        (by rw [hLen x, flatMap_length_pod16 hLen]; omega)
      rw [hLen x] at hApp
      exact Entails.of_eq hApp.symm

/-- Expand a contiguous `ptsTo` byte slice into a 16-byte POD `CxxElemsAt 16 elemRep` array. -/
theorem ptsTo_to_cxxElemsAt_pod16 {α : Type}
    {elemRep : BitVec 64 → α → SepProp} {elemBytes : α → List (BitVec 8)}
    (hLen : ∀ a, (elemBytes a).length = 16)
    (hFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (ptr : BitVec 64) (xs : List α) (hbnd : ptr.toNat + 16 * xs.length ≤ 2 ^ 64) :
    ptsTo ptr .full (xs.flatMap elemBytes) ⊢ CxxElemsAt 16 elemRep ptr xs := by
  induction xs generalizing ptr with
  | nil =>
      simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]
      exact Entails.rfl
  | cons x rest ih =>
      simp only [List.length_cons] at hbnd
      simp only [CxxElemsAt, List.flatMap_cons]
      have hApp := ptsTo_append (addr := ptr) (dq := .full)
        (bs1 := elemBytes x) (bs2 := rest.flatMap elemBytes)
        (by rw [hLen x, flatMap_length_pod16 hLen]; omega)
      rw [hLen x] at hApp
      have hRest : ptsTo (ptr + BitVec.ofNat 64 16) .full (rest.flatMap elemBytes) ⊢
          CxxElemsAt 16 elemRep (ptr + BitVec.ofNat 64 16) rest := by
        cases rest with
        | nil => simp only [CxxElemsAt, List.flatMap_nil, ptsTo_nil]; exact Entails.rfl
        | cons y ys =>
            refine ih (ptr + BitVec.ofNat 64 16) ?_
            simp only [List.length_cons] at hbnd ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            omega
      exact Entails.trans (Entails.of_eq hApp)
        (sepConj_mono (hFrom ptr x (by omega)) hRest)

/-- Persistent bundle asserting that any linker range-extension veneers at the live call sites
    (`0x70` `_Znwm`, `0x98` `memcpy`, `0xb0` `_ZdlPvm`) of a `vecPod16EmplaceBack` atom `real`
    are 4-byte aligned and loaded in executable memory. Dead throw sites (`0xd4`, `0xd8`) are
    unconstrained. -/
@[expose] def VecPod16EmplaceBackLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x70 ∨ r.offset = 0x98 ∨ r.offset = 0xb0) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentVecPod16EmplaceBackLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (VecPod16EmplaceBackLiveVeneersLoaded real pl) := by
  unfold VecPod16EmplaceBackLiveVeneersLoaded
  infer_instance

/-- Discharge `VecPod16EmplaceBackLiveVeneersLoaded` from `veneerAt = none` at the 3 live sites
    (`0x70`, `0x98`, `0xb0`), leaving dead throw offsets (`0xd4`, `0xd8`) unconstrained. -/
theorem vecPod16EmplaceBackLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h70 : pl.veneerAt real.id 0x70 = none)
    (h98 : pl.veneerAt real.id 0x98 = none)
    (hb0 : pl.veneerAt real.id 0xb0 = none) :
    emp ⊢ VecPod16EmplaceBackLiveVeneersLoaded real pl := by
  unfold VecPod16EmplaceBackLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h | h
  · rw [h, h70] at hVen; cases hVen
  · rw [h, h98] at hVen; cases hVen
  · rw [h, hb0] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `VecPod16EmplaceBackLiveVeneersLoaded real pl`. -/
theorem vecPod16EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ VecPod16EmplaceBackLiveVeneersLoaded real pl := by
  unfold AtomVeneersLoaded VecPod16EmplaceBackLiveVeneersLoaded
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
@[expose] def vecPod16NewSpec (allocPre allocMid : SepProp)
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

#derive_abi_frames vecPod16NewSpec

/-- Abstract allocator `_ZdlPvm(oldBuf, oldBytes)` contract parameterized over arbitrary allocator
    states `(allocMid, allocPost)` and ownership predicate `block`. -/
@[expose] def vecPod16DeleteSpec (allocMid allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldBuf : BitVec 64)
    (oldBytes deleteStack : Nat) : AbiSpec where
  stackNeed := deleteStack
  pre := fun rb =>
    ⌜rb.x0 = oldBuf ∧ rb.x1 = BitVec.ofNat 64 oldBytes ∧ oldBuf ≠ 0#64⌝ ∗
    ptsToUninit oldBuf oldBytes ∗
    block oldBuf oldBytes ∗
    allocMid
  post := fun _ _ => allocPost

#derive_abi_frames vecPod16DeleteSpec

/-- Parametric AAPCS64 `AbiSpec` for LLVM 22 16-byte POD `std::__1::vector<T>::emplace_back`
    slow-path growth lambda (`vecPod16EmplaceBackCanonAtom`, `55` insns,
    `stackNeed := 80 + max newStack deleteStack`).
    The closure at `closurePtr` holds `{ T** __end_slot; const T* __arg; vector<T>* __this; }`. -/
@[expose] def vecPod16EmplaceBackSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 80 + Nat.max newStack deleteStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧ vecPod16NewCap cap xs.length < 2 ^ 59⌝ ∗
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsToU64 endSlotPtr .full oldEndVal ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗
    allocPre
  post := fun _ _ =>
    let newCap := vecPod16NewCap cap xs.length
    ptsToU64 closurePtr dqClos endSlotPtr ∗
    ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
    ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    (∃ₛ newBuf : BitVec 64,
      ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) ∗
      CxxVecAtPtr block 16 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
    (if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod16EmplaceBackSpec

/-- V2 `CallSpec` (1 GPR arg, void return) corresponding to `vecPod16EmplaceBackSpec`. -/
@[expose] def vecPod16EmplaceBackCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max newStack deleteStack) .sysv)
    (vecPod16EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      newStack deleteStack)

end -- public section

/-! ## 3. Private V5 Environment, Live-Veneer Lowering, & `MidProg` Proof for `emplace_back` -/

private def emplaceProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := vecPod16EmplaceBack_l2, cc := 0 }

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
    vecPod16EmplaceBack_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem emplace_cc1 :
    vecPod16EmplaceBack_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem emplace_cc2 :
    vecPod16EmplaceBack_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem emplace_cc3 :
    vecPod16EmplaceBack_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem emplace_cc_eq :
    vecPod16EmplaceBack_cc = aapcs64CallConv 1 0 0 0 false := by decide

private theorem emplace_frame_eq :
    vecPod16EmplaceBack_hints.frameSize = 80 := by decide

private theorem emplace_noTls :
    fnUsesTlsBase vecPod16EmplaceBack_l1 = false := by decide

private theorem emplace_liveOffsets_check :
    vecPod16EmplaceBackCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if vecPod16EmplaceBack_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x70 || r.offset == 0x98 || r.offset == 0xb0
        else true
      else true) = true := by
  decide

private theorem emplace_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    VecPod16EmplaceBackLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded vecPod16EmplaceBackCanonAtom vecPod16EmplaceBack_hints
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod16EmplaceBackId real.id)
          (vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod16EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := vectorIdMap1 canonVecPod16EmplaceBackId real.id
  let symMap := vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym
  have hid : real.id = idMap vecPod16EmplaceBackCanonAtom.id := by
    simp [idMap, vectorIdMap1, vecPod16EmplaceBackCanonAtom, canonVecPod16EmplaceBackId]
  unfold VecPod16EmplaceBackLiveVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  have hAll := List.all_eq_true.mp emplace_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : vecPod16EmplaceBack_hints.blocks.any (fun b =>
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
    simpa [pullPlacement0, idMap, vectorIdMap1, vecPod16EmplaceBackCanonAtom,
      canonVecPod16EmplaceBackId, remapReloc0, remapReloc0For] using hVen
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

private def newV4Spec (allocPre allocMid : SepProp) (block : BitVec 64 → Nat → SepProp)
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

private def memcpyV4Spec (slice : List (BitVec 8)) : V4CallSpec SepProp :=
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

private def delV4Spec (allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (oldBuf : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun
      | [p, sz] =>
        ⌜cap ≠ 0 ∧ p = oldBuf ∧ sz = BitVec.ofNat 64 (16 * cap) ∧ oldBuf ≠ 0#64⌝ ∗
        ptsToUninit oldBuf (16 * cap) ∗
        block oldBuf (16 * cap) ∗
        allocMid
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [] => allocPost
      | _ => ⌜False⌝)

private def emplaceExt (pl : LinkPlacement) (entry : BitVec 64)
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (emplaceSymAddr pl entry) vecPod16EmplaceBack_ccTable
  let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1 (newV4Spec allocPre allocMid block reqBytes)
  let e2 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e1 1 2 (memcpyV4Spec slice)
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall e2 2 3 (delV4Spec allocMid allocPost block cap oldBuf)

private theorem bv64_add_sub_cancel (a b : BitVec 64) : a + b - a = b := by bv_omega

private theorem bv64_ofNat_add1 (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [← BitVec.ofNat_add]

private theorem bv64_newBuf_sub_cancel (newBuf : BitVec 64) (len : Nat) (hlen : len < 2 ^ 59) :
    newBuf + BitVec.ofNat 64 (16 * len) - (BitVec.ofNat 64 len <<< 4) = newBuf := by
  have hshl : BitVec.ofNat 64 len <<< 4 = BitVec.ofNat 64 (16 * len) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hshl]; bv_omega

private theorem bv64_newBuf_add16 (newBuf : BitVec 64) (len : Nat) :
    newBuf + BitVec.ofNat 64 (16 * len) + 16#64 =
      newBuf + BitVec.ofNat 64 (16 * (len + 1)) := by
  bv_omega

private theorem emplace_arith_len {oldBuf : BitVec 64} {len cap : Nat}
    (hlenLe : len ≤ cap) (hCapLt : vecPod16NewCap cap len < 2 ^ 59) :
    ((oldBuf + BitVec.ofNat 64 (16 * len) - oldBuf).sshiftRight 4) = BitVec.ofNat 64 len ∧
    (((BitVec.ofNat 64 len + 1#64) >>> 60 != 0#64) = false) := by
  have hmax1 : 2 * cap < 2 ^ 59 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCapLt
  have hmax2 : len + 1 < 2 ^ 59 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
  have hsub : oldBuf + BitVec.ofNat 64 (16 * len) - oldBuf = BitVec.ofNat 64 (16 * len) := by
    bv_omega
  rw [hsub]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sshiftRight_of_msb_false (by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
      have : (16 * len) % 2 ^ 64 = 16 * len := Nat.mod_eq_of_lt (by omega)
      rw [this]; exact decide_eq_false (by omega))]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · suffices h : (BitVec.ofNat 64 len + 1#64) >>> 60 = 0#64 by simp [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem emplace_arith_cap {oldBuf : BitVec 64} {len cap : Nat}
    (hCapLt : vecPod16NewCap cap len < 2 ^ 59) :
    ((oldBuf + BitVec.ofNat 64 (16 * cap) - oldBuf).sshiftRight 3) = BitVec.ofNat 64 (2 * cap) ∧
    (BitVec.ult (BitVec.ofNat 64 (16 * cap)) 0x7ffffffffffffff0#64) = true ∧
    (if BitVec.ult (BitVec.ofNat 64 (len + 1)) (BitVec.ofNat 64 (2 * cap)) = true
      then BitVec.ofNat 64 (2 * cap) else BitVec.ofNat 64 (len + 1)) =
      BitVec.ofNat 64 (vecPod16NewCap cap len) ∧
    ((BitVec.ofNat 64 (vecPod16NewCap cap len) >>> 60 != 0#64) = false) ∧
    (BitVec.ofNat 64 (vecPod16NewCap cap len) <<< 4) =
      BitVec.ofNat 64 (16 * vecPod16NewCap cap len) := by
  have hmax1 : 2 * cap < 2 ^ 59 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCapLt
  have hmax2 : len + 1 < 2 ^ 59 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
  have hsub : oldBuf + BitVec.ofNat 64 (16 * cap) - oldBuf = BitVec.ofNat 64 (16 * cap) := by
    bv_omega
  rw [hsub]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sshiftRight_of_msb_false (by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
      have : (16 * cap) % 2 ^ 64 = 16 * cap := Nat.mod_eq_of_lt (by omega)
      rw [this]; exact decide_eq_false (by omega))]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · unfold vecPod16NewCap
    by_cases hlt : len + 1 < 2 * cap
    · have hbv : BitVec.ult (BitVec.ofNat 64 (len + 1)) (BitVec.ofNat 64 (2 * cap)) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
      rw [hbv]; simp only [↓reduceIte, Nat.max_eq_left (by omega : len + 1 ≤ 2 * cap)]
    · have hbv : BitVec.ult (BitVec.ofNat 64 (len + 1)) (BitVec.ofNat 64 (2 * cap)) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
      rw [hbv]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.max_eq_right (by omega : 2 * cap ≤ len + 1)]
  · suffices h : BitVec.ofNat 64 (vecPod16NewCap cap len) >>> 60 = 0#64 by simp [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem emplace_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (hCapLt : vecPod16NewCap cap xs.length < 2 ^ 59) :
    (ptsToU64 closurePtr dqClos endSlotPtr ∗
      ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
      ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
      ptsToU64 endSlotPtr .full oldEndVal ∗
      ptsTo argPtr dqArg (elemBytes newElem) ∗
      CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased emplaceProg
        (emplaceExt pl entry allocPre allocMid allocPost block
          (16 * vecPod16NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 [.int .w64 closurePtr]
        (fun rets =>
          match rets with
          | [] =>
            ptsToU64 closurePtr dqClos endSlotPtr ∗
            ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
            ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
            ptsTo argPtr dqArg (elemBytes newElem) ∗
            (∃ₛ newBuf : BitVec 64,
              ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) ∗
              CxxVecAtPtr block 16 elemRep vecPtr (vecPod16NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
            (if cap = 0 then allocMid else allocPost)
          | _ => ⌜False⌝) := by
  prog_inline
  intro ab _
  have hBufUnpack :
      CxxVecBufOwn block 16 elemRep cap oldBuf xs ⊢
        ⌜xs.length ≤ cap ∧
         (cap = 0 → xs = [] ∧ oldBuf = 0#64) ∧
         (cap ≠ 0 → oldBuf ≠ 0#64 ∧ oldBuf.toNat + 16 * cap < 2 ^ 63)⌝ ∗
        ptsTo oldBuf .full (xs.flatMap elemBytes) ∗
        (if cap = 0 then emp
         else
           ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) ∗
           block oldBuf (16 * cap)) := by
    unfold CxxVecBufOwn
    by_cases h0 : cap = 0
    · subst h0; simp only [↓reduceIte]
      refine pure_elim fun ⟨hxs, hbuf⟩ => ?_
      subst hxs; subst hbuf
      simp only [List.length_nil, Nat.le_refl, true_and, List.flatMap_nil, ptsTo_nil, sepConj_emp]
      exact pure_intro ⟨fun _ => trivial, fun h => (h rfl).elim⟩
    · simp only [h0, ↓reduceIte]
      refine pure_sepConj_elim_left fun ⟨hlen, hne, hbnd⟩ => ?_
      have hTo : CxxElemsAt 16 elemRep oldBuf xs ⊢ ptsTo oldBuf .full (xs.flatMap elemBytes) :=
        cxxElemsAt_pod16_to_ptsTo hElemLen hElemTo oldBuf xs (by
          have : 16 * xs.length ≤ 16 * cap := Nat.mul_le_mul_left 16 hlen
          omega)
      refine pure_sepConj_intro_left ⟨hlen, fun h => h.elim, fun _ => ⟨hne, hbnd⟩⟩ ?_
      exact sepConj_mono_left _ hTo
  unfold CxxVecAtPtr
  ipm enter as [hC0, hC8, hC16, hEnd, hArg, [pure hVec, hB, hE, hCap, hBuf], hAlloc]
  ipm have [pure hBufPure, hOldPts, hOldTail] consuming hBuf by hBufUnpack
  rcases hBufPure with ⟨hLenLe, hCap0, hCapNz⟩
  ipm exit
  obtain ⟨hAsr4, hOvf1⟩ := emplace_arith_len (oldBuf := oldBuf) hLenLe hCapLt
  obtain ⟨hAsr3, hCapLtMax, hSelCap, hOvf2, hShl4⟩ := emplace_arith_cap (oldBuf := oldBuf) hCapLt
  prog_steps_block
  rw [hAsr4, hOvf1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hAsr3, bv64_ofNat_add1, bv64_add_sub_cancel oldBuf (BitVec.ofNat 64 (16 * cap)),
    hCapLtMax]
  simp only [↓reduceIte]
  rw [hSelCap, hOvf2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hShl4]
  prog_ext_call! => newBuf
  ipm enter as [[pure hNewBnd, hNewUninit, hNewBlk, hAllocMid], hRest]
  rcases hNewBnd with ⟨hNewNe, hNewLt63⟩
  let newCap := vecPod16NewCap cap xs.length
  have hNewCapGe : xs.length + 1 ≤ newCap := Nat.le_max_right _ _
  have hLenLt59 : xs.length < 2 ^ 59 := by
    have : xs.length + 1 < 2 ^ 59 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCapLt
    omega
  have hLenToNat : (BitVec.ofNat 64 (16 * xs.length)).toNat = 16 * xs.length := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hSplitNew : ptsToUninit newBuf (16 * newCap) =
      (ptsToUninit newBuf (BitVec.ofNat 64 (16 * xs.length)).toNat ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (16 * xs.length)) 16 ∗
       ptsToUninit (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) (16 * (newCap - (xs.length + 1)))) := by
    rw [hLenToNat]
    have h1 := ptsToUninit_add (addr := newBuf) (m := 16 * xs.length)
      (n := 16 + 16 * (newCap - (xs.length + 1))) (by omega)
    have h2 := ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (16 * xs.length))
      (m := 16) (n := 16 * (newCap - (xs.length + 1))) (by omega)
    have hSum : 16 * xs.length + (16 + 16 * (newCap - (xs.length + 1))) = 16 * newCap := by omega
    have hAdd : newBuf + BitVec.ofNat 64 (16 * xs.length) + BitVec.ofNat 64 16 =
        newBuf + BitVec.ofNat 64 (16 * (xs.length + 1)) :=
      bv64_newBuf_add16 newBuf xs.length
    rw [hSum] at h1
    rw [hAdd] at h2
    rw [h1, h2]
  ipm have [hNewPre, hNewSlot, hNewSpare] consuming hNewUninit by (Entails.of_eq hSplitNew)
  ipm exit
  have hNewBytesLen : (elemBytes newElem).length = 16 := hElemLen newElem
  rw [bv64_add_sub_cancel oldBuf (BitVec.ofNat 64 (16 * xs.length))]
  prog_steps_block
  have hTakeNew : ((elemBytes newElem).drop 0).take MemW.w128.bytes = elemBytes newElem := by
    simp [MemW.bytes, ← hNewBytesLen]
  rw [hTakeNew, Val.encodeLE_decodeLE .w128 (hElemLen newElem),
    bv64_newBuf_sub_cancel newBuf xs.length hLenLt59,
    bv64_newBuf_add16 newBuf xs.length]
  have hOldBnd : oldBuf.toNat + 16 * xs.length ≤ 2 ^ 64 := by
    by_cases h0 : cap = 0
    · obtain ⟨hxs0, hbuf0⟩ := hCap0 h0
      subst hxs0; subst hbuf0; simp
    · obtain ⟨_, hlt63⟩ := hCapNz h0
      have : 16 * xs.length ≤ 16 * cap := Nat.mul_le_mul_left 16 hLenLe
      omega
  have hMcPre :
      (xs.flatMap elemBytes).length = (BitVec.ofNat 64 (16 * xs.length)).toNat ∧
      newBuf.toNat + (BitVec.ofNat 64 (16 * xs.length)).toNat ≤ 2 ^ 64 ∧
      oldBuf.toNat + (BitVec.ofNat 64 (16 * xs.length)).toNat ≤ 2 ^ 64 := by
    rw [hLenToNat, flatMap_length_pod16 hElemLen]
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
        CxxElemsAt 16 elemRep newBuf [newElem] := by
      rw [cxxElemsAt_singleton]
      exact hElemFrom newBuf newElem (by omega)
    change _ ⊢ _
    dsimp only [Val.encodeLE, Val.as64, newCap]
    unfold CxxVecBufOwn
    simp only [List.nil_append, List.length_singleton, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.flatMap_nil, ptsTo_nil, Nat.zero_add]
    have hCap1 : vecPod16NewCap 0 0 = 1 := rfl
    simp only [hCap1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, Nat.mul_zero,
      Nat.mul_one]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ newBuf))))))
    have hPureNew : (1 : Nat) ≤ 1 ∧ newBuf ≠ 0#64 ∧ newBuf.toNat + 16 < 2 ^ 63 := by
      simp only [List.length_nil, hCap1, Nat.mul_one] at hNewLt63
      exact ⟨Nat.le_refl 1, hNewNe, hNewLt63⟩
    have hEndEq : ptsTo endSlotPtr .full (leBytes64 (newBuf + BitVec.ofNat 64 16)) =
        ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 16) := rfl
    have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
    have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 16)) =
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 16) := rfl
    have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 16)) =
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 16) := rfl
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
    have hOldPreLen : (xs.flatMap elemBytes).length = 16 * xs.length :=
      flatMap_length_pod16 hElemLen xs
    have hMergeOldEq :
        (ptsToUninit oldBuf (16 * xs.length) ∗
          ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length))) =
        ptsToUninit oldBuf (16 * cap) := by
      have h1 := ptsToUninit_add (addr := oldBuf) (m := 16 * xs.length)
        (n := 16 * (cap - xs.length)) (by omega)
      have hSum : 16 * xs.length + 16 * (cap - xs.length) = 16 * cap := by omega
      rw [hSum] at h1
      exact h1.symm
    ipm enter
    ipm update hOldPreU by stackFrame_ptsTo_to_uninit_len (addr := oldBuf) hOldPreLen
    ipm exit
    sep_rw [hMergeOldEq]
    prog_ext_call! => _
    prog_steps_block
    have hNewCapNe : vecPod16NewCap cap xs.length ≠ 0 := by omega
    have hNewElems :
        (ptsTo newBuf .full (xs.flatMap elemBytes) ∗
          ptsTo (newBuf + BitVec.ofNat 64 (16 * xs.length)) .full (elemBytes newElem)) ⊢
        CxxElemsAt 16 elemRep newBuf (xs ++ [newElem]) := by
      rw [cxxElemsAt_snoc]
      refine sepConj_mono (ptsTo_to_cxxElemsAt_pod16 hElemLen hElemFrom newBuf xs (by omega))
        (hElemFrom _ newElem ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 16 * xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    change _ ⊢ _
    dsimp only [Val.encodeLE, Val.as64, newCap]
    unfold CxxVecBufOwn
    simp only [hNewCapNe, ↓reduceIte, List.length_append, List.length_singleton]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ newBuf))))))
    have hPureNew : xs.length + 1 ≤ vecPod16NewCap cap xs.length ∧ newBuf ≠ 0#64 ∧
        newBuf.toNat + 16 * vecPod16NewCap cap xs.length < 2 ^ 63 :=
      ⟨hNewCapGe, hNewNe, hNewLt63⟩
    have hEndEq : ptsTo endSlotPtr .full (leBytes64 (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1)))) =
        ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) := rfl
    have hB0Eq : ptsTo vecPtr .full (leBytes64 newBuf) = ptsToU64 vecPtr .full newBuf := rfl
    have hE0Eq : ptsTo (vecPtr + 8#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1)))) =
        ptsToU64 (vecPtr + 8#64) .full (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) := rfl
    have hC0Eq : ptsTo (vecPtr + 16#64) .full (leBytes64 (newBuf + BitVec.ofNat 64 (16 * vecPod16NewCap cap xs.length))) =
        ptsToU64 (vecPtr + 16#64) .full (newBuf + BitVec.ofNat 64 (16 * vecPod16NewCap cap xs.length)) := rfl
    rw [hEndEq, hB0Eq, hE0Eq, hC0Eq]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo newBuf .full (xs.flatMap elemBytes) ∗
            ptsTo (newBuf + BitVec.ofNat 64 (16 * xs.length)) .full (elemBytes newElem)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hNewElems) ?_
    ipm enter
    ipm frame!

private theorem emplaceExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    (allocPre allocMid allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (reqBytes : Nat) (slice : List (BitVec 8)) (cap : Nat) (oldBuf : BitVec 64)
    (newStack deleteStack : Nat)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod16NewSpec allocPre allocMid block reqBytes newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full slice))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod16DeleteSpec allocMid allocPost block oldBuf (16 * cap) deleteStack)) :
    Arm64ExtSound onExit ctx
      (emplaceExt pl entry allocPre allocMid allocPost block reqBytes slice cap oldBuf)
      (emplaceStackOf newStack deleteStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (emplaceSymAddr pl entry) vecPod16EmplaceBack_ccTable)
      (emplaceStackOf newStack deleteStack) .sysv :=
    arm64ExtSound_empty (emplaceSymAddr pl entry) vecPod16EmplaceBack_ccTable
      (emplaceStackOf newStack deleteStack)
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (newV4Spec allocPre allocMid block reqBytes)) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hnew
    · intro rb
      dsimp only [V4CallSpec.toCallSpec, newV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        RegLoc.read, List.map, matchGprList, vecPod16NewSpec]
      exact Entails.rfl
    · intro _ rb' _
      dsimp only [V4CallSpec.toCallSpec, newV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
        CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod16NewSpec]
      exact Entails.rfl
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := newV4Spec allocPre allocMid block reqBytes)
    emplace_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  have hMcFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyV4Spec slice)) := by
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
    (spec := memcpyV4Spec slice)
    emplace_cc2
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega))
    hMcFn
  have hDelFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZdlPvm")
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (delV4Spec allocMid allocPost block cap oldBuf)) := by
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
          RegLoc.read, List.map, matchGprList, vecPod16DeleteSpec]
        exact pure_sepConj_elim_left fun ⟨_, h1, h2, h3⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, delV4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, vecPod16DeleteSpec]
        exact Entails.rfl
  exact arm64ExtSound_withCall h2 (sym := 2) (ccId := 3)
    (spec := delV4Spec allocMid allocPost block cap oldBuf)
    emplace_cc3
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 deleteStack .sysv (by omega) (by omega))
    hDelFn

private theorem emplace_pull_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym throwBadArraySym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod16EmplaceBackId realId)
      (vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym)).atomAddr
      vecPod16EmplaceBackCanonAtom.id = pl.atomAddr realId := by
  simp [pullPlacement0, vectorIdMap1, vecPod16EmplaceBackCanonAtom, canonVecPod16EmplaceBackId]

private theorem emplace_pull_symAddr_std (pl : LinkPlacement) (realId : AtomId)
    (throwLenSym throwBadArraySym : String)
    (sym : String) (h1 : sym ≠ vecPod16ThrowLengthErrorSym)
    (h2 : sym ≠ stdThrowBadArrayNewLengthSym) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod16EmplaceBackId realId)
      (vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym)).symAddr sym =
      pl.symAddr sym := by
  simp [pullPlacement0, vecPod16EmplaceBackSymMap, h1, h2]

private theorem emplace_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {real : CodeAtom} {throwLenSym throwBadArraySym : String}
    (envCtx : Arm64EnvCtx) (newStack deleteStack : Nat)
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod16EmplaceBackLiveVeneersLoaded real pl)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      vecPod16EmplaceBack_ccTable.lookup cId = some c →
      callConvToCallSig? c (emplaceStackOf newStack deleteStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (emplaceSymAddr pl (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 1 0 0 0 false) (80 + Nat.max newStack deleteStack) .sysv
      vecPod16EmplaceBack_l2 := by
  let idMap := vectorIdMap1 canonVecPod16EmplaceBackId real.id
  let symMap := vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded vecPod16EmplaceBackCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod16EmplaceBack_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded vecPod16EmplaceBackCanonAtom
      vecPod16EmplaceBack_hints pl' :=
    Entails.trans hVenLive (emplace_pull_liveVeneers hMatch)
  let stackOf := emplaceStackOf newStack deleteStack
  have hStackLe : ∀ d ∈ vecPod16EmplaceBack_hints.callees,
      stackOf d.sym ≤ Nat.max newStack deleteStack := by
    intro d hd
    simp only [vecPod16EmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_max_right _ _
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    vecPod16EmplaceBackCanonAtom pl' ctx
    vecPod16EmplaceBack_ccTable vecPod16EmplaceBack_cc
    vecPod16EmplaceBack_hints vecPod16EmplaceBack_l1 envCtx
    (Nat.max newStack deleteStack) (fun d => stackOf d.sym)
    (by decide) (fun _ h => h) emplace_noTls hCode' hVen'
    vecPod16EmplaceBack_atom_ok hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [vecPod16EmplaceBack_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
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
  have hLo2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := vecPod16EmplaceBack_l2)
    (fnLo := vecPod16EmplaceBack_l1) (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers vecPod16EmplaceBack_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLo1).forget
  have hEntryEq : pl'.atomAddr vecPod16EmplaceBackCanonAtom.id = pl.atomAddr real.id :=
    emplace_pull_atomAddr pl real.id throwLenSym throwBadArraySym
  simpa only [hEntryEq, emplace_cc_eq, emplace_frame_eq] using hLo2

/-! ## 4. Public `emplace_back` Theorems (Parametric, Live-Veneers, `AtomVeneersLoaded`, & `CxxAbiIface`) -/

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for any LLVM 22 16-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod16EmplaceBackCanonAtom`, requiring only live-site veneers (`0x70`, `0x98`, `0xb0`;
    dead throw sites `0xd4`, `0xd8` unconstrained). -/
theorem libcxx_vecPod16_emplace_back_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod16EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod16NewSpec allocPre allocMid block (16 * vecPod16NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod16DeleteSpec allocMid allocPost block oldBuf (16 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) := by
  let entry := pl.atomAddr real.id
  let ext := emplaceExt pl entry allocPre allocMid allocPost block
    (16 * vecPod16NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf
  let stackOf := emplaceStackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    emplaceExt_sound allocPre allocMid allocPost block
      (16 * vecPod16NewCap cap xs.length) (xs.flatMap elemBytes) cap oldBuf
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
        (aapcs64CallConv 1 0 0 0 false) (stackOf 3) .sysv vecPod16EmplaceBack_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact emplace_lower_liveVeneers envCtx newStack deleteStack hMatch hCode hVenLive hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max newStack deleteStack)
    (fn := vecPod16EmplaceBack_l2)
    (spec := vecPod16EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
      closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
      newStack deleteStack)
    hExt emplace_cc0 rfl (by simp [stackOf, emplaceStackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, vecPod16EmplaceBackCallSpec,
    CallSpec.ofAbiSpec, vecPod16EmplaceBackSpec]
  refine matchGprList_elim 1 args _
    (fun a => wpProgCall arm64V4Arch .erased emplaceProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 1 a fun _ => matchGprList 0 rets fun _ =>
        ptsToU64 closurePtr dqClos endSlotPtr ∗
        ptsToU64 (closurePtr + 8#64) dqClos argPtr ∗
        ptsToU64 (closurePtr + 16#64) dqClos vecPtr ∗
        ptsTo argPtr dqArg (elemBytes newElem) ∗
        (∃ₛ newBuf : BitVec 64,
          ptsToU64 endSlotPtr .full (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) ∗
          CxxVecAtPtr block 16 elemRep vecPtr (vecPod16NewCap cap xs.length) newBuf (xs ++ [newElem])) ∗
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
  exact emplace_wp elemRep elemBytes hElemLen hElemTo hElemFrom block
    allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg cap oldBuf xs newElem oldEndVal hCapLt

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` for any LLVM 22 16-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda matching
    `vecPod16EmplaceBackCanonAtom`, requiring only live-site veneers (`0x70`, `0x98`, `0xb0`). -/
theorem libcxx_vecPod16_emplace_back_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod16EmplaceBackLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod16NewSpec allocPre allocMid block (16 * vecPod16NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod16DeleteSpec allocMid allocPost block oldBuf (16 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0) (sn := 80 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod16_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo hElemFrom
      block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
      dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
      hMatch hCode hVenLive hnew hmemcpy hdel)

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod16_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod16_emplace_back_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod16NewSpec allocPre allocMid block (16 * vecPod16NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod16DeleteSpec allocMid allocPost block oldBuf (16 * cap) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16EmplaceBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod16_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod16EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Convenience `AtomVeneersLoaded` wrapper for `libcxx_vecPod16_emplace_back_liveVeneers_abi_ok`. -/
theorem libcxx_vecPod16_emplace_back_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod16NewSpec allocPre allocMid block (16 * vecPod16NewCap cap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : cap ≠ 0 → AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
      (vecPod16DeleteSpec allocMid allocPost block oldBuf (16 * cap) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        newStack deleteStack) :=
  libcxx_vecPod16_emplace_back_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost closurePtr endSlotPtr argPtr vecPtr
    dqClos dqArg cap oldBuf xs newElem oldEndVal newStack deleteStack
    hMatch hCode (Entails.trans hVen vecPod16EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemcpy hdel

/-- Budgeted `CxxAbiIface` specialization of `vecPod16EmplaceBackSpec`. -/
@[expose] def vecPod16EmplaceBackCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec :=
  let reqBytes := 16 * vecPod16NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  vecPod16EmplaceBackSpec elemRep elemBytes cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (16 * cap)) slotsMid)
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed

/-- V2 `CallSpec` corresponding to `vecPod16EmplaceBackCxxAbiSpec`. -/
@[expose] def vecPod16EmplaceBackCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 1 0 (80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecPod16EmplaceBackCxxAbiSpec cxx elemRep elemBytes closurePtr endSlotPtr argPtr vecPtr
      dqClos dqArg cap oldBuf xs newElem oldEndVal physAvail slotsAvail)

end -- public section

private theorem cxxAbi_vecPod16New_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (reqBytes physAvail slotsAvail : Nat)
    (hPos : 1 ≤ reqBytes)
    (hMax : reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod16NewSpec
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost reqBytes)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes))
        cxx.Block reqBytes cxx.newStackNeed) := by
  have hLt64 : reqBytes < 2 ^ 64 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
    omega
  have hNew := cxx.new_ok_in_ctx hCxx physAvail slotsAvail
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [vecPod16NewSpec]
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

public section

/-- `CxxAbiIface` specialization of `libcxx_vecPod16_emplace_back_liveVeneers_fnSpecAt`. -/
theorem libcxx_vecPod16_emplace_back_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 16 * vecPod16NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (16 * vecPod16NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (16 * vecPod16NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod16EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) := by
  let reqBytes := 16 * vecPod16NewCap cap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  have hPos : 1 ≤ reqBytes := by
    have : 1 ≤ vecPod16NewCap cap xs.length := by
      have : xs.length + 1 ≤ vecPod16NewCap cap xs.length := Nat.le_max_right _ _
      omega
    dsimp only [reqBytes]; omega
  refine libcxx_vecPod16_emplace_back_liveVeneers_fnSpecAt elemRep elemBytes
    hElemLen hElemTo hElemFrom cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (16 * cap)) slotsMid)
    closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
    cxx.newStackNeed cxx.deleteStackNeed
    hMatch hCode hVenLive
    (cxxAbi_vecPod16New_ok cxx hCxx reqBytes physAvail slotsAvail hPos hMax hPhys hSlots)
    hmemcpy
    (fun _ => by
      have hDel := AbiCallOk.mono_ctx hCxx
        (cxx.delete_sized_block_ok oldBuf (16 * cap) physMid slotsMid)
      refine AbiCallOk.conseq
        (spec := freeBlockBudgetSpec cxx.Heap cxx.Block oldBuf (16 * cap) physMid slotsMid cxx.deleteStackNeed)
        (spec' := vecPod16DeleteSpec (cxx.Heap physMid slotsMid)
          (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (16 * cap)) slotsMid)
          cxx.Block oldBuf (16 * cap) cxx.deleteStackNeed)
        (Nat.le_refl _) ?_ ?_ hDel
      · intro rb
        dsimp only [vecPod16DeleteSpec, freeBlockBudgetSpec]
        exact pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ =>
          pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl
      · intro _ _; exact Entails.rfl)

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` wrapper for `vecPod16EmplaceBackCanonAtom`. -/
theorem libcxx_vecPod16_emplace_back_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 16 * vecPod16NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (16 * vecPod16NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (16 * vecPod16NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16EmplaceBackCxxAbiCallSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod16_emplace_back_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod16EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod16EmplaceBackCanonAtom` (live-only veneers). -/
theorem libcxx_vecPod16_emplace_back_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 16 * vecPod16NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (16 * vecPod16NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (16 * vecPod16NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ VecPod16EmplaceBackLiveVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 1) (nRets := 0)
    (sn := 80 + Nat.max cxx.newStackNeed cxx.deleteStackNeed)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (libcxx_vecPod16_emplace_back_cxxAbi_liveVeneers_fnSpecAt cxx hCxx elemRep elemBytes
      hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
      cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
      hMatch hCode hVenLive hmemcpy)

/-- `CxxAbiIface` `AbiCallOk` wrapper for `vecPod16EmplaceBackCanonAtom` (`AtomVeneersLoaded`). -/
theorem libcxx_vecPod16_emplace_back_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (closurePtr endSlotPtr argPtr vecPtr : BitVec 64)
    (dqClos dqArg : Dfrac) (cap : Nat) (oldBuf : BitVec 64)
    (xs : List α) (newElem : α) (oldEndVal : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hMax : 16 * vecPod16NewCap cap xs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost (16 * vecPod16NewCap cap xs.length) ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost (16 * vecPod16NewCap cap xs.length) ≤ slotsAvail)
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16EmplaceBackCxxAbiSpec cxx elemRep elemBytes
        closurePtr endSlotPtr argPtr vecPtr dqClos dqArg cap oldBuf xs newElem oldEndVal
        physAvail slotsAvail) :=
  libcxx_vecPod16_emplace_back_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom closurePtr endSlotPtr argPtr vecPtr dqClos dqArg
    cap oldBuf xs newElem oldEndVal physAvail slotsAvail hMax hPhys hSlots
    hMatch hCode (Entails.trans hVen vecPod16EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hmemcpy

/-! ## 5. `push_back(const T&)` Specifications & V1 `sym_*` Proofs (`vecPod16PushBackCanonAtom`) -/

/-- Capacity-exposed AAPCS64 `AbiSpec` for LLVM 22 16-byte POD
    `std::__1::vector<T>::push_back(const T&)` (`vecPod16PushBackCanonAtom`, `24` insns,
    `stackNeed := 64 + slowStack`) over `CxxVecAtPtr`. -/
@[expose] def vecPod16PushBackPtrSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (slowStack : Nat) : AbiSpec where
  stackNeed := 64 + slowStack
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = argPtr ∧
      (xs.length = cap → vecPod16NewCap cap xs.length < 2 ^ 59)⌝ ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗
    allocPre
  post := fun _ _ =>
    let newCap := if xs.length < cap then cap else vecPod16NewCap cap xs.length
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    (∃ₛ newBuf : BitVec 64,
      CxxVecAtPtr block 16 elemRep vecPtr newCap newBuf (xs ++ [newElem])) ∗
    (if xs.length < cap then allocPre
     else if cap = 0 then allocMid else allocPost)

#derive_abi_frames vecPod16PushBackPtrSpec

/-- Existential-`CxxVecAt` AAPCS64 `AbiSpec` for LLVM 22 16-byte POD
    `std::__1::vector<T>::push_back(const T&)` (`vecPod16PushBackCanonAtom`, `24` insns,
    `stackNeed := 64 + slowStack`), hiding capacity and buffer pointer inside `CxxVecAt`. -/
@[expose] def vecPod16PushBackSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (slowStack : Nat) : AbiSpec where
  stackNeed := 64 + slowStack
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x1 = argPtr ∧ vecPod16PushGrowCap xs.length < 2 ^ 59⌝ ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    CxxVecAt block 16 elemRep vecPtr xs ∗
    allocPre
  post := fun _ _ =>
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    CxxVecAt block 16 elemRep vecPtr (xs ++ [newElem]) ∗
    (allocPre ∨ₛ (if xs.length = 0 then allocMid else allocPost))

#derive_abi_frames vecPod16PushBackSpec

/-- V2 `CallSpec` (2 GPR args, void return) corresponding to `vecPod16PushBackSpec`. -/
@[expose] def vecPod16PushBackCallSpec {α : Type}
    (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (slowStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (64 + slowStack) .sysv)
    (vecPod16PushBackSpec elemRep elemBytes block allocPre allocMid allocPost
      vecPtr argPtr dqArg xs newElem slowStack)

/-- Budgeted `CxxAbiIface` specialization of `vecPod16PushBackSpec` over `CxxVecAt`. -/
@[expose] def vecPod16PushBackCxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 144 + Nat.max cxx.newStackNeed cxx.deleteStackNeed
  pre := fun rb =>
    let reqBytes := 16 * vecPod16PushGrowCap xs.length
    ⌜rb.x0 = vecPtr ∧ rb.x1 = argPtr ∧
      reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail⌝ ∗
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    CxxVecAt cxx.Block 16 elemRep vecPtr xs ∗
    cxx.Heap physAvail slotsAvail
  post := fun _ _ =>
    let reqBytes := 16 * vecPod16PushGrowCap xs.length
    ptsTo argPtr dqArg (elemBytes newElem) ∗
    CxxVecAt cxx.Block 16 elemRep vecPtr (xs ++ [newElem]) ∗
    (∃ₛ phys' slots' : Nat,
      ⌜physAvail - Mallocng.Pure.mallocPhysCost reqBytes ≤ phys' ∧
        slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes ≤ slots'⌝ ∗
      cxx.Heap phys' slots')

#derive_abi_frames vecPod16PushBackCxxAbiSpec

/-- V2 `CallSpec` corresponding to `vecPod16PushBackCxxAbiSpec`. -/
@[expose] def vecPod16PushBackCxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (physAvail slotsAvail : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 2 0 (144 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) .sysv)
    (vecPod16PushBackCxxAbiSpec cxx elemRep elemBytes vecPtr argPtr dqArg xs newElem
      physAvail slotsAvail)

end -- public section

private theorem pushBack_pull_atomAddr (pl : LinkPlacement) (realId : AtomId) (slowSym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod16PushBackId realId)
      (vecPod16PushBackSymMap slowSym)).atomAddr vecPod16PushBackCanonAtom.id =
      pl.atomAddr realId := by
  simp [pullPlacement0, vectorIdMap1, vecPod16PushBackCanonAtom, canonVecPod16PushBackId]

private theorem pushBack_pull_symAddr (pl : LinkPlacement) (realId : AtomId) (slowSym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod16PushBackId realId)
      (vecPod16PushBackSymMap slowSym)).symAddr vecPod16EmplaceBackSlowSym =
      pl.symAddr slowSym := by
  simp [pullPlacement0, vecPod16PushBackSymMap]

private theorem pushBack_pull_undefWeak (pl : LinkPlacement) (realId : AtomId) (slowSym : String) :
    (pullPlacement0 pl (vectorIdMap1 canonVecPod16PushBackId realId)
      (vecPod16PushBackSymMap slowSym)).undefWeak vecPod16EmplaceBackSlowSym =
      pl.undefWeak slowSym := by
  simp [pullPlacement0, vecPod16PushBackSymMap]

private theorem pushBack_leBytes128_self {bs : List (BitVec 8)} (h : bs.length = 16) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) = bs := by
  have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.drop_zero, ← h] using h1

private theorem pushBack_add_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx extra P : SepProp} [SepPersistent ctx] [SepPersistent extra]
    {Q : BitVec 64 → SepProp}
    (he : ctx ⊢ extra)
    (h : Reaches onExit pc ((ctx ∗ extra) ∗ P) Q) :
    Reaches onExit pc (ctx ∗ P) Q := by
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) h
  have hdup : ctx ⊢ ctx ∗ extra := by
    ipm enter as hC
    ipm have hE borrowing hC by he
    ipm frame!
  exact sepConj_mono_left P hdup

private theorem pushBack_slow_callTarget_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String} {spec : AbiSpec}
    (hMatch : isVecPod16PushBackAtom real slowSym = true)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hx16 : spec.FrameX16)
    (hSlow : AbiCallOk onExit (pl.symAddr slowSym) ctx spec) :
    let pl' := pullPlacement0 pl (vectorIdMap1 canonVecPod16PushBackId real.id)
      (vecPod16PushBackSymMap slowSym)
    AbiCallOk onExit
      (pl'.callTarget vecPod16PushBackCanonAtom.id 0x50 (.sym vecPod16EmplaceBackSlowSym true))
      ctx spec := by
  intro pl'
  have hVen' : ctx ⊢ AtomVeneersLoaded vecPod16PushBackCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_vecPod16PushBack_match hMatch)
  have hSym : pl'.symAddr vecPod16EmplaceBackSlowSym = pl.symAddr slowSym :=
    pushBack_pull_symAddr pl real.id slowSym
  unfold LinkPlacement.callTarget
  cases hv : pl'.veneerAt vecPod16PushBackCanonAtom.id 0x50 with
  | none =>
      simp only [Option.getD_none, LinkPlacement.targetBase]
      rw [hSym]
      exact hSlow
  | some v =>
      simp only [Option.getD_some]
      have hrMem : RelocSite.mk 0x50 .call26 (.sym vecPod16EmplaceBackSlowSym true) 0 ∈
          vecPod16PushBackCanonAtom.relocs := by decide
      have hGet := Entails.trans hVen' (AtomVeneersLoaded.get hrMem (Or.inl rfl) hv)
      have hRes : pl'.resolveTarget (.sym vecPod16EmplaceBackSlowSym true) 0 = pl.symAddr slowSym := by
        change pl'.symAddr vecPod16EmplaceBackSlowSym + 0#64 = pl.symAddr slowSym
        rw [BitVec.add_zero, hSym]
      rw [hRes] at hGet
      apply AbiCallOk.of_exact_stack; intro rb0 hsp
      have hAl : ctx ⊢ ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.symAddr slowSym) := hGet
      have hCtxDup : ctx ⊢ (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.symAddr slowSym)) ∗ ctx := by
        ipm enter as hC
        ipm have hA borrowing hC by hAl
        ipm frame!
      refine Reaches.conseq (P' := (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.symAddr slowSym)) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0)) ?_ (fun _ => Entails.rfl) ?_
      · refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ (regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0)) ?_
        refine Entails.trans (sepConj_mono_left _ hCtxDup) ?_
        sep_perm
      · sym_open_inv as ⟨hvAl⟩
        have hVenOk := veneerLoaded_abiCallOk (onExit := onExit)
          (veneerAddr := v) (targetAddr := pl.symAddr slowSym)
          (ctx := ctx ∗ VeneerLoaded v (pl.symAddr slowSym))
          (by sep_frame) hx16 (AbiCallOk.mono_ctx (by sep_frame) hSlow) hvAl
        exact Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
          (hVenOk rb0 spec.stackNeed hsp (Nat.le_refl _))

private theorem cxxVecBufOwn_len_le {α : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {cap : Nat} {oldBuf : BitVec 64} {xs : List α} :
    CxxVecBufOwn block elemSize elemRep cap oldBuf xs ⊢
      ⌜xs.length ≤ cap⌝ ∗ CxxVecBufOwn block elemSize elemRep cap oldBuf xs := by
  unfold CxxVecBufOwn
  by_cases h0 : cap = 0
  · subst h0; simp only [↓reduceIte]
    refine pure_elim fun ⟨hxs, hbuf⟩ => ?_
    subst hxs; exact pure_sepConj_intro_left (Nat.le_refl 0) (pure_intro ⟨rfl, hbuf⟩)
  · simp only [h0, ↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨hlen, hne, hbnd⟩ => ?_
    exact pure_sepConj_intro_left hlen (pure_sepConj_intro_left ⟨hlen, hne, hbnd⟩ Entails.rfl)

public section

/-- Capacity-exposed V1 `AbiCallOk` proof for any LLVM 22 16-byte POD
    `std::__1::vector<T>::push_back(const T&)` matching `vecPod16PushBackCanonAtom`
    (`isVecPod16PushBackAtom real slowSym = true`), calling ANY `slowSym` contract matching
    `vecPod16EmplaceBackSpec`. -/
theorem libcxx_vecPod16_push_back_ptr_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (cap : Nat) (oldBuf : BitVec 64) (xs : List α) (newElem : α)
    (newStack deleteStack : Nat)
    (hMatch : isVecPod16PushBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hslow : xs.length = cap → ∀ (closurePtr endSlotPtr oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod16EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
          closurePtr endSlotPtr argPtr vecPtr .full dqArg
          cap oldBuf xs newElem oldEndVal newStack deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16PushBackPtrSpec elemRep elemBytes block allocPre allocMid allocPost
        vecPtr argPtr dqArg cap oldBuf xs newElem (80 + Nat.max newStack deleteStack)) := by
  let pl' := pullPlacement0 pl (vectorIdMap1 canonVecPod16PushBackId real.id)
    (vecPod16PushBackSymMap slowSym)
  have hCode' : ctx ⊢ CodeAtomLoaded vecPod16PushBackCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_vecPod16PushBack_match hMatch)
  have hEntryEq : pl.atomAddr real.id = pl'.atomAddr vecPod16PushBackCanonAtom.id :=
    (pushBack_pull_atomAddr pl real.id slowSym).symm
  have hndef' : pl'.undefWeak vecPod16EmplaceBackSlowSym = false := by
    rw [pushBack_pull_undefWeak]; exact hndef
  rw [hEntryEq]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  refine pushBack_add_ctx hCode' ?_
  dsimp only [vecPod16PushBackPtrSpec]
  sym_open_inv as ⟨hx0, hx1, hFullCap⟩
  subst hx0; subst hx1
  unfold CxxVecAtPtr
  sym_open_inv as ⟨hVecNe, hVecAl, hVecBnd⟩
  sym_bupd (Entails.trans cxxVecBufOwn_len_le (bupd_intro _))
  sym_open_inv as ⟨hLenLe⟩
  have hLenBytes : (elemBytes newElem).length = 16 := hElemLen newElem
  sym_stack_alloc 64
  sym_block to 0x28
  by_cases hlt : xs.length < cap
  · have hCapNz : cap ≠ 0 := by omega
    unfold CxxVecBufOwn
    simp only [hCapNz, ↓reduceIte]
    sym_open_inv as ⟨_, hBufNe, hBufLt63⟩
    have hhs : decide (oldBuf + BitVec.ofNat 64 (16 * cap) ≤
        oldBuf + BitVec.ofNat 64 (16 * xs.length)) = false := by
      simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hm1 : (16 * xs.length) % 2 ^ 64 = 16 * xs.length := Nat.mod_eq_of_lt (by omega)
      have hm2 : (16 * cap) % 2 ^ 64 = 16 * cap := Nat.mod_eq_of_lt (by omega)
      rw [hm1, hm2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    sym_branch hbr
    have hSplitSpare :
        ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * xs.length)) (16 * (cap - xs.length)) =
        (ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * xs.length)) 16 ∗
         ptsToUninit (oldBuf + BitVec.ofNat 64 (16 * (xs.length + 1)))
           (16 * (cap - (xs.length + 1)))) := by
      have h1 := ptsToUninit_add (addr := oldBuf + BitVec.ofNat 64 (16 * xs.length))
        (m := 16) (n := 16 * (cap - (xs.length + 1))) (by omega)
      have hSum : 16 + 16 * (cap - (xs.length + 1)) = 16 * (cap - xs.length) := by omega
      rw [hSum, bv64_newBuf_add16 oldBuf xs.length] at h1
      exact h1
    sep_rw [hSplitSpare]
    have hNewElemEq : Arm64.leBytes128 (Arm64.word128OfBytesLE (elemBytes newElem) 0) =
        elemBytes newElem := pushBack_leBytes128_self hLenBytes
    sym_block
    sym_stack_free
    rw [hNewElemEq, show 16 * xs.length + 16 = 16 * (xs.length + 1) by omega]
    simp only [hlt, ↓reduceIte, hCapNz, List.length_append, List.length_singleton]
    have hElems :
        (CxxElemsAt 16 elemRep oldBuf xs ∗
         ptsTo (oldBuf + BitVec.ofNat 64 (16 * xs.length)) .full (elemBytes newElem)) ⊢
        CxxElemsAt 16 elemRep oldBuf (xs ++ [newElem]) := by
      rw [cxxElemsAt_snoc]
      refine sepConj_mono_right _ (hElemFrom _ newElem ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 16 * xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ oldBuf)
    refine Entails.trans (by sep_perm :
      _ ⊢ (CxxElemsAt 16 elemRep oldBuf xs ∗
            ptsTo (oldBuf + BitVec.ofNat 64 (16 * xs.length)) .full (elemBytes newElem)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hElems) ?_
    sep_frame
    · exact ⟨hVecNe, hVecAl, by omega⟩
    · exact ⟨by omega, hBufNe, hBufLt63⟩
  · have hEqCap : xs.length = cap := by omega
    have hNewCapLt : vecPod16NewCap cap xs.length < 2 ^ 59 := hFullCap hEqCap
    have hhs : decide (oldBuf + BitVec.ofNat 64 (16 * cap) ≤
        oldBuf + BitVec.ofNat 64 (16 * xs.length)) = true := by
      rw [hEqCap]; exact decide_eq_true (BitVec.le_refl _)
    sym_branch hbr
    sym_block to 0x50
    have hPackVec :
        (ptsToU64 rb0.x0 .full oldBuf ∗
         ptsToU64 (rb0.x0 + 8#64) .full (oldBuf + BitVec.ofNat 64 (16 * xs.length)) ∗
         ptsToU64 (rb0.x0 + 16#64) .full (oldBuf + BitVec.ofNat 64 (16 * cap)) ∗
         CxxVecBufOwn block 16 elemRep cap oldBuf xs) ⊢
        CxxVecAtPtr block 16 elemRep rb0.x0 cap oldBuf xs := by
      unfold CxxVecAtPtr
      exact pure_sepConj_intro_left ⟨hVecNe, hVecAl, hVecBnd⟩ Entails.rfl
    have hSpSub : (rb0.sp - 64#64).toNat = rb0.sp.toNat - 64 := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp
    have hSplitClos :
        ptsTo (rb0.sp - 64#64 + 8#64) .full
          (Arm64.leBytes64 (rb0.sp - 64#64 + 56#64) ++ Arm64.leBytes64 rb0.x1) =
        (ptsToU64 (rb0.sp - 64#64 + 8#64) .full (rb0.sp - 64#64 + 56#64) ∗
         ptsToU64 (rb0.sp - 64#64 + 16#64) .full rb0.x1) := by
      have ha16 : rb0.sp - 64#64 + 8#64 + 8#64 = rb0.sp - 64#64 + 16#64 := by bv_omega
      have h1 := ptsTo_append (addr := rb0.sp - 64#64 + 8#64) (dq := .full)
        (bs1 := Arm64.leBytes64 (rb0.sp - 64#64 + 56#64)) (bs2 := Arm64.leBytes64 rb0.x1)
        (by simp only [length_leBytes64]; omega)
      rw [length_leBytes64, ha16] at h1
      simpa [ptsToU64] using h1
    have ha24 : rb0.sp - 64#64 + 8#64 + 16#64 = rb0.sp - 64#64 + 24#64 := by bv_omega
    have ha56 : rb0.sp - 64#64 + 48#64 + 8#64 = rb0.sp - 64#64 + 56#64 := by bv_omega
    have hSp56 :
        ptsTo (rb0.sp - 64#64 + 48#64 + 8#64) .full
          (Arm64.leBytes64 (oldBuf + BitVec.ofNat 64 (16 * xs.length))) =
        ptsToU64 (rb0.sp - 64#64 + 56#64) .full (oldBuf + BitVec.ofNat 64 (16 * xs.length)) := by
      rw [ha56]; rfl
    have hSp24 :
        ptsTo (rb0.sp - 64#64 + 24#64) .full (Arm64.leBytes64 rb0.x0) =
        ptsToU64 (rb0.sp - 64#64 + 24#64) .full rb0.x0 := rfl
    sep_rw [hSplitClos, hSp56, hSp24]
    sym_bupd (Entails.trans hPackVec (bupd_intro _))
    have hSlowBase := hslow hEqCap (rb0.sp - 64#64 + 8#64) (rb0.sp - 64#64 + 56#64)
      (oldBuf + BitVec.ofNat 64 (16 * xs.length))
    have hSlowTarget := pushBack_slow_callTarget_ok hMatch hVen
      (vecPod16EmplaceBackSpec_frameX16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      hSlowBase
    sym_call hSlowTarget
    sym_open_inv as ⟨newBuf⟩
    unfold CxxVecAtPtr
    sym_open_inv as ⟨hVecNe', hVecAl', hVecBnd'⟩
    simp only [List.length_append, List.length_singleton]
    have hSp56' :
        ptsToU64 (rb0.sp - 64#64 + 56#64) .full (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1))) =
        ptsTo (rb0.sp - 64#64 + 48#64 + 8#64) .full
          (Arm64.leBytes64 (newBuf + BitVec.ofNat 64 (16 * (xs.length + 1)))) := by
      rw [ha56]; rfl
    sep_rw [hSp56']
    sym_block
    sym_stack_free
    simp only [hlt, ↓reduceIte]
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ newBuf)
    sep_frame
    exact ⟨hVecNe', hVecAl', by omega⟩

/-- Existential-`CxxVecAt` V1 `AbiCallOk` proof for any LLVM 22 16-byte POD
    `std::__1::vector<T>::push_back(const T&)` matching `vecPod16PushBackCanonAtom`,
    calling ANY `slowSym` contract matching `vecPod16EmplaceBackSpec` at `cap = xs.length`. -/
theorem libcxx_vecPod16_push_back_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (newStack deleteStack : Nat)
    (hMatch : isVecPod16PushBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hslow : ∀ (closurePtr endSlotPtr oldBuf oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod16EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
          closurePtr endSlotPtr argPtr vecPtr .full dqArg
          xs.length oldBuf xs newElem oldEndVal newStack deleteStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (vecPod16PushBackSpec elemRep elemBytes block allocPre allocMid allocPost
        vecPtr argPtr dqArg xs newElem (80 + Nat.max newStack deleteStack)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [vecPod16PushBackSpec]
  unfold CxxVecAt
  sym_open_inv as ⟨cap, oldBuf, hx0, hx1, hGrowLt⟩
  have hAtPtrLen : CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ⊢
      ⌜xs.length ≤ cap⌝ ∗ CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs := by
    unfold CxxVecAtPtr
    ipm enter as [pure hv, hB, hE, hC, hBuf]
    ipm have [pure hLen, hBuf'] consuming hBuf by cxxVecBufOwn_len_le
    ipm frame!
  sym_bupd (Entails.trans hAtPtrLen (bupd_intro _))
  sym_open_inv as ⟨hLenLe⟩
  have hPtr := libcxx_vecPod16_push_back_ptr_abi_ok elemRep elemBytes hElemLen hElemFrom
    block allocPre allocMid allocPost vecPtr argPtr dqArg cap oldBuf xs newElem
    newStack deleteStack hMatch hCode hVen hndef
    (fun hEq closurePtr endSlotPtr oldEndVal => by
      subst hEq; exact hslow closurePtr endSlotPtr oldBuf oldEndVal)
  have hCall := hPtr rb0 (64 + (80 + Nat.max newStack deleteStack)) hsp (Nat.le_refl _)
  dsimp only [vecPod16PushBackPtrSpec] at hCall
  refine Reaches.conseq ?_ (fun pc' => ?_) hCall
  · refine Entails.trans ?_ (by sep_perm :
      (⌜rb0.x0 = vecPtr ∧ rb0.x1 = argPtr ∧
        (xs.length = cap → vecPod16NewCap cap xs.length < 2 ^ 59)⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (64 + (80 + Nat.max newStack deleteStack)) ∗
          ptsTo argPtr dqArg (elemBytes newElem) ∗
          CxxVecAtPtr block 16 elemRep vecPtr cap oldBuf xs ∗ allocPre)) ⊢ _)
    exact pure_sepConj_intro_left ⟨hx0, hx1, fun hEq => by subst hEq; exact hGrowLt⟩ (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepConj_mono_right _ (sepConj_mono ?_ ?_)
    · let newCap := if xs.length < cap then cap else vecPod16NewCap cap xs.length
      exact sepExists_elim fun newBuf =>
        Entails.trans
          (sepExists_intro (fun b => CxxVecAtPtr block 16 elemRep vecPtr newCap b (xs ++ [newElem])) newBuf)
          (sepExists_intro (fun c => ∃ₛ b, CxxVecAtPtr block 16 elemRep vecPtr c b (xs ++ [newElem])) newCap)
    · by_cases hlt : xs.length < cap
      · simp only [hlt, ↓reduceIte]; exact sepOr_intro_left _ _
      · simp only [hlt, ↓reduceIte]
        have hEq : cap = xs.length := by omega
        rw [hEq]; exact sepOr_intro_right _ _

/-- V2 `FnSpecAt` lift of `libcxx_vecPod16_push_back_abi_ok`. -/
theorem libcxx_vecPod16_push_back_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {slowSym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (newStack deleteStack : Nat)
    (hMatch : isVecPod16PushBackAtom real slowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hndef : pl.undefWeak slowSym = false)
    (hslow : ∀ (closurePtr endSlotPtr oldBuf oldEndVal : BitVec 64),
      AbiCallOk onExit (pl.symAddr slowSym) ctx
        (vecPod16EmplaceBackSpec elemRep elemBytes block allocPre allocMid allocPost
          closurePtr endSlotPtr argPtr vecPtr .full dqArg
          xs.length oldBuf xs newElem oldEndVal newStack deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (vecPod16PushBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        vecPtr argPtr dqArg xs newElem (80 + Nat.max newStack deleteStack)) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (libcxx_vecPod16_push_back_abi_ok elemRep elemBytes hElemLen hElemFrom block
      allocPre allocMid allocPost vecPtr argPtr dqArg xs newElem newStack deleteStack
      hMatch hCode hVen hndef hslow)

/-! ## 6. Bundled `push_back` + `emplace_back` & `CxxAbiIface` End-to-End Theorems -/

/-- Bundled placement-generic `AbiCallOk` composing `vecPod16PushBackCanonAtom` with
    `vecPod16EmplaceBackCanonAtom` (live-only veneers on the slow growth lambda). -/
theorem libcxx_vecPod16_push_back_bundled_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {pushAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (newStack deleteStack : Nat)
    (hMatchPush : isVecPod16PushBackAtom pushAtom slowSym = true)
    (hMatchSlow : isVecPod16EmplaceBackAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodePush : ctx ⊢ CodeAtomLoaded pushAtom pl)
    (hVenPush : ctx ⊢ AtomVeneersLoaded pushAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlowLive : ctx ⊢ VecPod16EmplaceBackLiveVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod16NewSpec allocPre allocMid block (16 * vecPod16PushGrowCap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : xs.length ≠ 0 → ∀ oldBuf : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block oldBuf (16 * xs.length) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr pushAtom.id) ctx
      (vecPod16PushBackSpec elemRep elemBytes block allocPre allocMid allocPost
        vecPtr argPtr dqArg xs newElem (80 + Nat.max newStack deleteStack)) :=
  libcxx_vecPod16_push_back_abi_ok elemRep elemBytes hElemLen hElemFrom block
    allocPre allocMid allocPost vecPtr argPtr dqArg xs newElem newStack deleteStack
    hMatchPush hCodePush hVenPush hndef
    (fun closurePtr endSlotPtr oldBuf oldEndVal =>
      hSlowSym ▸ libcxx_vecPod16_emplace_back_liveVeneers_abi_ok elemRep elemBytes
        hElemLen hElemTo hElemFrom block allocPre allocMid allocPost
        closurePtr endSlotPtr argPtr vecPtr .full dqArg
        xs.length oldBuf xs newElem oldEndVal newStack deleteStack
        hMatchSlow hCodeSlow hVenSlowLive hnew hmemcpy (fun hne => hdel hne oldBuf))

/-- Bundled placement-generic `AbiCallOk` composing `vecPod16PushBackCanonAtom` with
    `vecPod16EmplaceBackCanonAtom` (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_vecPod16_push_back_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {pushAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (newStack deleteStack : Nat)
    (hMatchPush : isVecPod16PushBackAtom pushAtom slowSym = true)
    (hMatchSlow : isVecPod16EmplaceBackAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodePush : ctx ⊢ CodeAtomLoaded pushAtom pl)
    (hVenPush : ctx ⊢ AtomVeneersLoaded pushAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod16NewSpec allocPre allocMid block (16 * vecPod16PushGrowCap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : xs.length ≠ 0 → ∀ oldBuf : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block oldBuf (16 * xs.length) deleteStack)) :
    AbiCallOk onExit (pl.atomAddr pushAtom.id) ctx
      (vecPod16PushBackSpec elemRep elemBytes block allocPre allocMid allocPost
        vecPtr argPtr dqArg xs newElem (80 + Nat.max newStack deleteStack)) :=
  libcxx_vecPod16_push_back_bundled_liveVeneers_abi_ok elemRep elemBytes hElemLen hElemTo hElemFrom
    block allocPre allocMid allocPost vecPtr argPtr dqArg xs newElem newStack deleteStack
    hMatchPush hMatchSlow hSlowSym hCodePush hVenPush hCodeSlow
    (Entails.trans hVenSlow vecPod16EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hndef hnew hmemcpy hdel

/-- Bundled V2 `FnSpecAt` composing `vecPod16PushBackCanonAtom` with
    `vecPod16EmplaceBackCanonAtom`. -/
theorem libcxx_vecPod16_push_back_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {pushAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocMid allocPost : SepProp)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (newStack deleteStack : Nat)
    (hMatchPush : isVecPod16PushBackAtom pushAtom slowSym = true)
    (hMatchSlow : isVecPod16EmplaceBackAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodePush : ctx ⊢ CodeAtomLoaded pushAtom pl)
    (hVenPush : ctx ⊢ AtomVeneersLoaded pushAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (vecPod16NewSpec allocPre allocMid block (16 * vecPod16PushGrowCap xs.length) newStack))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes)))
    (hdel : xs.length ≠ 0 → ∀ oldBuf : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (vecPod16DeleteSpec allocMid allocPost block oldBuf (16 * xs.length) deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr pushAtom.id)
      (vecPod16PushBackCallSpec elemRep elemBytes block allocPre allocMid allocPost
        vecPtr argPtr dqArg xs newElem (80 + Nat.max newStack deleteStack)) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (libcxx_vecPod16_push_back_bundled_abi_ok elemRep elemBytes hElemLen hElemTo hElemFrom
      block allocPre allocMid allocPost vecPtr argPtr dqArg xs newElem newStack deleteStack
      hMatchPush hMatchSlow hSlowSym hCodePush hVenPush hCodeSlow hVenSlow hndef hnew hmemcpy hdel)

/-- `CxxAbiIface` end-to-end `AbiCallOk` theorem for 16-byte POD `std::vector<T>::push_back`
    over `CxxVecAt` (live-only veneers on the slow growth lambda). -/
theorem libcxx_vecPod16_push_back_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {pushAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (physAvail slotsAvail : Nat)
    (hMatchPush : isVecPod16PushBackAtom pushAtom slowSym = true)
    (hMatchSlow : isVecPod16EmplaceBackAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodePush : ctx ⊢ CodeAtomLoaded pushAtom pl)
    (hVenPush : ctx ⊢ AtomVeneersLoaded pushAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlowLive : ctx ⊢ VecPod16EmplaceBackLiveVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr pushAtom.id) ctx
      (vecPod16PushBackCxxAbiSpec cxx elemRep elemBytes vecPtr argPtr dqArg xs newElem
        physAvail slotsAvail) := by
  let reqBytes := 16 * vecPod16PushGrowCap xs.length
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [vecPod16PushBackCxxAbiSpec]
  sym_open_inv as ⟨hx0, hx1, hMax, hPhys, hSlots⟩
  have hPos : 1 ≤ reqBytes := by
    have h1 : xs.length + 1 ≤ vecPod16PushGrowCap xs.length := Nat.le_max_right _ _
    dsimp only [reqBytes]; omega
  have hGrowLt : vecPod16PushGrowCap xs.length < 2 ^ 59 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 63 := by decide
    omega
  have hBundled := libcxx_vecPod16_push_back_bundled_liveVeneers_abi_ok
    elemRep elemBytes hElemLen hElemTo hElemFrom cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (16 * xs.length)) slotsMid)
    vecPtr argPtr dqArg xs newElem cxx.newStackNeed cxx.deleteStackNeed
    hMatchPush hMatchSlow hSlowSym hCodePush hVenPush hCodeSlow hVenSlowLive hndef
    (cxxAbi_vecPod16New_ok cxx hCxx reqBytes physAvail slotsAvail hPos hMax hPhys hSlots)
    hmemcpy
    (fun _ oldBuf => by
      have hDel := AbiCallOk.mono_ctx hCxx
        (cxx.delete_sized_block_ok oldBuf (16 * xs.length) physMid slotsMid)
      refine AbiCallOk.conseq
        (spec := freeBlockBudgetSpec cxx.Heap cxx.Block oldBuf (16 * xs.length) physMid slotsMid cxx.deleteStackNeed)
        (spec' := vecPod16DeleteSpec (cxx.Heap physMid slotsMid)
          (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (16 * xs.length)) slotsMid)
          cxx.Block oldBuf (16 * xs.length) cxx.deleteStackNeed)
        (Nat.le_refl _) ?_ ?_ hDel
      · intro rb
        dsimp only [vecPod16DeleteSpec, freeBlockBudgetSpec]
        exact pure_sepConj_elim_left fun ⟨hx0', _, hne'⟩ =>
          pure_sepConj_intro_left ⟨hx0', hne'⟩ Entails.rfl
      · intro _ _; exact Entails.rfl)
  have hCall := hBundled rb0 (144 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) hsp
    (by dsimp only [vecPod16PushBackSpec]; omega)
  dsimp only [vecPod16PushBackSpec] at hCall
  refine Reaches.conseq ?_ (fun pc' => ?_) hCall
  · refine Entails.trans ?_ (by sep_perm :
      (⌜rb0.x0 = vecPtr ∧ rb0.x1 = argPtr ∧ vecPod16PushGrowCap xs.length < 2 ^ 59⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (144 + Nat.max cxx.newStackNeed cxx.deleteStackNeed) ∗
          ptsTo argPtr dqArg (elemBytes newElem) ∗
          CxxVecAt cxx.Block 16 elemRep vecPtr xs ∗
          cxx.Heap physAvail slotsAvail)) ⊢ _)
    exact pure_sepConj_intro_left ⟨hx0, hx1, hGrowLt⟩ (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))))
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
        let physAfter := physMid + Mallocng.Pure.freePhysRefund (16 * xs.length)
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

/-- `CxxAbiIface` convenience `AtomVeneersLoaded` `AbiCallOk` wrapper for 16-byte POD
    `std::vector<T>::push_back` over `CxxVecAt`. -/
theorem libcxx_vecPod16_push_back_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {pushAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (physAvail slotsAvail : Nat)
    (hMatchPush : isVecPod16PushBackAtom pushAtom slowSym = true)
    (hMatchSlow : isVecPod16EmplaceBackAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodePush : ctx ⊢ CodeAtomLoaded pushAtom pl)
    (hVenPush : ctx ⊢ AtomVeneersLoaded pushAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    AbiCallOk onExit (pl.atomAddr pushAtom.id) ctx
      (vecPod16PushBackCxxAbiSpec cxx elemRep elemBytes vecPtr argPtr dqArg xs newElem
        physAvail slotsAvail) :=
  libcxx_vecPod16_push_back_cxxAbi_liveVeneers_abi_ok cxx hCxx elemRep elemBytes
    hElemLen hElemTo hElemFrom vecPtr argPtr dqArg xs newElem physAvail slotsAvail
    hMatchPush hMatchSlow hSlowSym hCodePush hVenPush hCodeSlow
    (Entails.trans hVenSlow vecPod16EmplaceBackLiveVeneersLoaded_of_atomVeneersLoaded)
    hndef hmemcpy

/-- `CxxAbiIface` convenience V2 `FnSpecAt` wrapper for 16-byte POD
    `std::vector<T>::push_back` over `CxxVecAt`. -/
theorem libcxx_vecPod16_push_back_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {pushAtom slowAtom : CodeAtom}
    {slowSym throwLenSym throwBadArraySym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    {α : Type} (elemRep : BitVec 64 → α → SepProp) (elemBytes : α → List (BitVec 8))
    (hElemLen : ∀ a, (elemBytes a).length = 16)
    (hElemTo : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → elemRep p a ⊢ ptsTo p .full (elemBytes a))
    (hElemFrom : ∀ p a, p.toNat + 16 ≤ 2 ^ 64 → ptsTo p .full (elemBytes a) ⊢ elemRep p a)
    (vecPtr argPtr : BitVec 64) (dqArg : Dfrac)
    (xs : List α) (newElem : α) (physAvail slotsAvail : Nat)
    (hMatchPush : isVecPod16PushBackAtom pushAtom slowSym = true)
    (hMatchSlow : isVecPod16EmplaceBackAtom slowAtom throwLenSym throwBadArraySym = true)
    (hSlowSym : pl.symAddr slowSym = pl.atomAddr slowAtom.id)
    (hCodePush : ctx ⊢ CodeAtomLoaded pushAtom pl)
    (hVenPush : ctx ⊢ AtomVeneersLoaded pushAtom pl)
    (hCodeSlow : ctx ⊢ CodeAtomLoaded slowAtom pl)
    (hVenSlow : ctx ⊢ AtomVeneersLoaded slowAtom pl)
    (hndef : pl.undefWeak slowSym = false)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec .full (xs.flatMap elemBytes))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr pushAtom.id)
      (vecPod16PushBackCxxAbiCallSpec cxx elemRep elemBytes vecPtr argPtr dqArg xs newElem
        physAvail slotsAvail) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (libcxx_vecPod16_push_back_cxxAbi_abi_ok cxx hCxx elemRep elemBytes
      hElemLen hElemTo hElemFrom vecPtr argPtr dqArg xs newElem physAvail slotsAvail
      hMatchPush hMatchSlow hSlowSym hCodePush hVenPush hCodeSlow hVenSlow hndef hmemcpy)

end -- public section

end VerifiedLibraries.Libcxx.Vector
