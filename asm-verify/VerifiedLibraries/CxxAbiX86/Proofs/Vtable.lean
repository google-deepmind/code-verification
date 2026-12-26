/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics

/-!
# Itanium C++ ABI Vtable, Polymorphic Object, & Virtual-Dispatch Abstractions (`VerifiedLibraries.CxxAbiX86.Proofs.Vtable`)

Reusable, layout-parametric separation-logic predicates and lemmas for single- and
multiple-inheritance Itanium C++ ABI objects on `x86_64-unknown-linux-musl` (`-fno-rtti`):
1. Vtable predicates `CxxVtableAt`, `CxxVtableHeaderAt`, `CxxFullVtableAt`, and slot focus/read;
2. `.data.rel.ro` / `.rodata` relocation bridges (`checkVtableRelocSlots`,
   `cxxVtableAt_of_roDataAtomLoaded`, `cxxVtableAt_of_roDataAtomLoaded_syms`);
3. Polymorphic object representation (`CxxObjWithVptrAt`) and ramified-frame base-class focus
   (`CxxBaseFocus`);
4. Indirect virtual-dispatch rules (`CxxVirtualMethodSpec`, `cxx_vcall_slot_ok`,
   `cxx_vtailcall_slot_ok`) natively over `ProofLib.X86.ABI.FnSpecAt`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbiX86

open AtomSep (Dfrac)
open AtomSep.ObjLink (dataAtomRealizesBytesFor dataAtomRealizesSliceFor relocSiteAtFor
  dataAtomRealizesSliceFor_bounds)
open X86 X86.Obj X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 1. Itanium C++ ABI Vtable Predicates -/

/-- Read-only or fractional array of 8-byte virtual-method pointers starting at `vtablePtr`. -/
@[expose] def CxxVtableAt (vtablePtr : BitVec 64) (dq : Dfrac) : List (BitVec 64) → X86.SepProp
  | [] => X86.emp
  | s :: rest => X86.ptsToU64 vtablePtr dq s ∗ CxxVtableAt (vtablePtr + 8#64) dq rest

/-- 16-byte Itanium vtable prefix before `vtablePtr`: `offsetToTop` (`-16`) and `rttiPtr` (`-8`). -/
@[expose] def CxxVtableHeaderAt (vtablePtr : BitVec 64) (dq : Dfrac)
    (offsetToTop : BitVec 64 := 0#64) (rttiPtr : BitVec 64 := 0#64) : X86.SepProp :=
  X86.ptsToU64 (vtablePtr - 16#64) dq offsetToTop ∗ X86.ptsToU64 (vtablePtr - 8#64) dq rttiPtr

/-- Full Itanium C++ ABI vtable at `vtablePtr`: 16-byte header plus slot array `slots`. -/
@[expose] def CxxFullVtableAt (vtablePtr : BitVec 64) (dq : Dfrac)
    (offsetToTop rttiPtr : BitVec 64) (slots : List (BitVec 64)) : X86.SepProp :=
  CxxVtableHeaderAt vtablePtr dq offsetToTop rttiPtr ∗ CxxVtableAt vtablePtr dq slots

instance cxxVtableAt_persist (vtablePtr : BitVec 64) (slots : List (BitVec 64)) :
    X86.SepPersistent (CxxVtableAt vtablePtr .discarded slots) := by
  induction slots generalizing vtablePtr with
  | nil => unfold CxxVtableAt; infer_instance
  | cons _ _ ih => unfold CxxVtableAt; infer_instance

instance cxxVtableHeaderAt_persist (vtablePtr offsetToTop rttiPtr : BitVec 64) :
    X86.SepPersistent (CxxVtableHeaderAt vtablePtr .discarded offsetToTop rttiPtr) := by
  unfold CxxVtableHeaderAt; infer_instance

instance cxxFullVtableAt_persist (vtablePtr offsetToTop rttiPtr : BitVec 64)
    (slots : List (BitVec 64)) :
    X86.SepPersistent (CxxFullVtableAt vtablePtr .discarded offsetToTop rttiPtr slots) := by
  unfold CxxFullVtableAt; infer_instance

@[simp] theorem cxxVtableAt_nil (vtablePtr : BitVec 64) (dq : Dfrac) :
    CxxVtableAt vtablePtr dq [] = X86.emp := rfl

theorem cxxVtableAt_cons (vtablePtr : BitVec 64) (dq : Dfrac)
    (slot : BitVec 64) (slots : List (BitVec 64)) :
    CxxVtableAt vtablePtr dq (slot :: slots) =
      (X86.ptsToU64 vtablePtr dq slot ∗ CxxVtableAt (vtablePtr + 8#64) dq slots) := rfl

/-- Fractional borrow of vtable slot `i < slots.length` with a closing wand. -/
theorem cxxVtableAt_slot_focus {vtablePtr : BitVec 64} {dq : Dfrac} {slots : List (BitVec 64)}
    {i : Nat} (hi : i < slots.length) :
    CxxVtableAt vtablePtr dq slots ⊢
      X86.ptsToU64 (vtablePtr + BitVec.ofNat 64 (8 * i)) dq (slots[i]'hi) ∗
      (X86.ptsToU64 (vtablePtr + BitVec.ofNat 64 (8 * i)) dq (slots[i]'hi) -∗
        CxxVtableAt vtablePtr dq slots) := by
  induction slots generalizing vtablePtr i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons s rest ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
      rw [cxxVtableAt_cons, X86.sepConj_comm]; exact X86.Entails.rfl
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have haddr : vtablePtr + BitVec.ofNat 64 (8 * (k + 1)) =
          (vtablePtr + 8#64) + BitVec.ofNat 64 (8 * k) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (vtablePtr + ·) (congrArg (BitVec.ofNat 64) (by omega))
      rw [cxxVtableAt_cons, haddr]
      refine X86.Entails.trans (X86.sepConj_mono_right _ (ih hk)) ?_
      refine X86.Entails.trans (by sep_perm) (X86.sepConj_mono_right _ (X86.sepImp_intro ?_))
      refine X86.Entails.trans (by sep_perm) ?_
      exact X86.sepConj_mono_right _ (X86.sepImp_mp _ _)

/-- Persistent projection of slot `i < slots.length` from a read-only `CxxVtableAt`. -/
theorem cxxVtableAt_slot_read {vtablePtr : BitVec 64} {slots : List (BitVec 64)}
    {i : Nat} (hi : i < slots.length) :
    CxxVtableAt vtablePtr .discarded slots ⊢
      X86.ptsToU64 (vtablePtr + BitVec.ofNat 64 (8 * i)) .discarded (slots[i]'hi) :=
  X86.Entails.trans (cxxVtableAt_slot_focus hi) (X86.sepConj_elim_left _ _)

/-! ## 2. `.data.rel.ro` / `.rodata` Relocation Bridge (`RODataAtomLoaded → CxxVtableAt`) -/

@[expose] def relocClassBytes : DataRelocClass → Nat
  | .abs64 => 8
  | .abs32 => 4
  | .prel32 => 4
  | .none => 0

private theorem dataAtomRealizesBytes_advance {atom : ObjDataAtom} {pl : LinkPlacement}
    {base : BitVec 64} :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytesFor x86RelocArch atom pl base fuel off atomRest sliceRest = true →
      ∀ tgtOff, off ≤ tgtOff → tgtOff ≤ atom.size →
      (∀ k, off ≤ k → k < tgtOff →
        match relocSiteAtFor x86RelocArch atom.relocs k with
        | some r => k + relocClassBytes (x86RelocArch.dataRelocClass r.kind) ≤ tgtOff
        | none => True) →
      ∃ fuel', dataAtomRealizesBytesFor x86RelocArch atom pl base fuel' tgtOff
        (atomRest.drop (tgtOff - off)) (sliceRest.drop (tgtOff - off)) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro off atomRest sliceRest hreal tgtOff hle hbnd _
    simp only [dataAtomRealizesBytesFor, decide_eq_true_eq] at hreal
    have heq : off = tgtOff := by omega
    subst heq; exact ⟨0, by simpa [Nat.sub_self, dataAtomRealizesBytesFor] using hreal⟩
  | succ f ih =>
    intro off atomRest sliceRest hreal tgtOff hle hbnd hstep
    by_cases heq : off = tgtOff
    · subst heq; exact ⟨f + 1, by simpa [Nat.sub_self] using hreal⟩
    · have hge : ¬ (off ≥ atom.size) := by omega
      unfold dataAtomRealizesBytesFor at hreal
      simp only [hge, ↓reduceIte] at hreal
      have hcur := hstep off (Nat.le_refl _) (by omega)
      cases hro : relocSiteAtFor x86RelocArch atom.relocs off with
      | none =>
        rw [hro] at hreal; simp only [Bool.and_eq_true, beq_iff_eq] at hreal
        have ⟨f', hf'⟩ := ih (off + 1) atomRest.tail sliceRest.tail hreal.2 tgtOff (by omega) hbnd
          (fun k hk1 hk2 => hstep k (by omega) hk2)
        have ha : atomRest.tail.drop (tgtOff - (off + 1)) = atomRest.drop (tgtOff - off) := by
          rw [← List.drop_one, List.drop_drop, show 1 + (tgtOff - (off + 1)) = tgtOff - off by omega]
        have hs : sliceRest.tail.drop (tgtOff - (off + 1)) = sliceRest.drop (tgtOff - off) := by
          rw [← List.drop_one, List.drop_drop, show 1 + (tgtOff - (off + 1)) = tgtOff - off by omega]
        exact ⟨f', by rwa [ha, hs] at hf'⟩
      | some r =>
        rw [hro] at hreal hcur
        rcases r with ⟨roff, rkind, rtgt, radd⟩
        cases rkind with
        | abs64 | dtpoff64 =>
          simp only [relocClassBytes, Bool.and_eq_true] at hreal hcur
          have ⟨f', hf'⟩ := ih (off + 8) (atomRest.drop 8) (sliceRest.drop 8) hreal.2 tgtOff hcur hbnd
            (fun k hk1 hk2 => hstep k (by omega) hk2)
          exact ⟨f', by simpa [List.drop_drop, show 8 + (tgtOff - (off + 8)) = tgtOff - off by omega] using hf'⟩
        | abs32 | abs32s | tpoff32 | dtpoff32 | pc32 | plt32 =>
          simp only [relocClassBytes, Bool.and_eq_true] at hreal hcur
          have ⟨f', hf'⟩ := ih (off + 4) (atomRest.drop 4) (sliceRest.drop 4) hreal.2 tgtOff hcur hbnd
            (fun k hk1 hk2 => hstep k (by omega) hk2)
          exact ⟨f', by simpa [List.drop_drop, show 4 + (tgtOff - (off + 4)) = tgtOff - off by omega] using hf'⟩
        | gotpcrel | gotpcrelx | rexGotpcrelx | tlsgd | tlsld =>
          simp at hreal

/-- Reflective check that `atom` has no relocation straddling `baseOff` and has contiguous `.abs64`
    relocations matching `targets` starting at `baseOff`. -/
@[expose] def checkVtableRelocSlots (atom : ObjDataAtom) (baseOff : Nat)
    (targets : List (TargetRef × Int)) : Bool :=
  let noStraddle := (List.range baseOff).all fun k =>
    match relocSiteAtFor x86RelocArch atom.relocs k with
    | some r => decide (k + relocClassBytes (x86RelocArch.dataRelocClass r.kind) ≤ baseOff)
    | none => true
  let rec go (off : Nat) : List (TargetRef × Int) → Bool
    | [] => decide (off ≤ atom.size)
    | (tgt, addend) :: rest =>
      (relocSiteAtFor x86RelocArch atom.relocs off ==
        some { offset := off, kind := .abs64, target := tgt, addend := addend }) &&
      go (off + 8) rest
  noStraddle && go baseOff targets

private theorem checkVtableRelocSlots_go_size {atom : ObjDataAtom} :
    ∀ (off : Nat) (ts : List (TargetRef × Int)),
      checkVtableRelocSlots.go atom off ts = true → off + 8 * ts.length ≤ atom.size := by
  intro off ts
  induction ts generalizing off with
  | nil => intro h; simp only [checkVtableRelocSlots.go, decide_eq_true_eq] at h; simpa using h
  | cons _ rest ih =>
    intro h; simp only [checkVtableRelocSlots.go, Bool.and_eq_true] at h
    have := ih (off + 8) h.2; simp only [List.length_cons]; omega

private theorem vtable_of_realizes_slots {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (hslen : slice.length = atom.size) :
    ∀ (ts : List (TargetRef × Int)) (off fuel : Nat) (atomRest : List (BitVec 8)),
      dataAtomRealizesBytesFor x86RelocArch atom pl (pl.atomAddr atom.id) fuel off atomRest (slice.drop off) = true →
      checkVtableRelocSlots.go atom off ts = true →
      X86.ptsTo (pl.atomAddr atom.id) .discarded slice ⊢
        CxxVtableAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded
          (ts.map fun p => pl.targetBase p.1 + BitVec.ofInt 64 p.2) := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ _; exact X86.affine_elim _
  | cons hd rest ih =>
    intro off fuel atomRest hreal hgo
    have hsz := checkVtableRelocSlots_go_size off (hd :: rest) hgo
    simp only [checkVtableRelocSlots.go, Bool.and_eq_true, beq_iff_eq] at hgo
    cases fuel with
    | zero =>
      simp only [dataAtomRealizesBytesFor, decide_eq_true_eq] at hreal
      simp only [List.length_cons] at hsz; omega
    | succ f =>
      unfold dataAtomRealizesBytesFor at hreal
      have hge : ¬ (off ≥ atom.size) := by simp only [List.length_cons] at hsz; omega
      simp only [hge, ↓reduceIte, hgo.1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hreal
      have hhd : X86.ptsTo (pl.atomAddr atom.id) .discarded slice ⊢
          X86.ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded
            (pl.targetBase hd.1 + BitVec.ofInt 64 hd.2) := by
        unfold X86.ptsToU64
        have hres : pl.resolveTarget hd.1 hd.2 = pl.targetBase hd.1 + BitVec.ofInt 64 hd.2 := rfl
        rw [← hres, ← hreal.1.2]
        exact X86.ptsTo_subslice_discarded (by simp only [List.length_cons] at hsz; omega)
      have htl := ih (off + 8) f (atomRest.drop 8)
        (by simpa [List.drop_drop, Nat.add_comm] using hreal.2) hgo.2
      have haddr : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 8#64 =
          pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [List.map_cons, cxxVtableAt_cons, haddr]
      exact X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
        (X86.sepConj_mono hhd htl)

/-- Extract `CxxVtableAt` directly from a `.data.rel.ro` / `.rodata` `RODataAtomLoaded`. -/
theorem cxxVtableAt_of_roDataAtomLoaded (atom : ObjDataAtom) (pl : LinkPlacement)
    (baseOff : Nat) (targets : List (TargetRef × Int))
    (hslots : checkVtableRelocSlots atom baseOff targets = true := by decide) :
    RODataAtomLoaded atom pl ⊢
      CxxVtableAt (pl.atomAddr atom.id + BitVec.ofNat 64 baseOff) .discarded
        (targets.map fun p => pl.targetBase p.1 + BitVec.ofInt 64 p.2) := by
  simp only [checkVtableRelocSlots, Bool.and_eq_true, List.all_eq_true] at hslots
  have hsz := checkVtableRelocSlots_go_size baseOff targets hslots.2
  unfold RODataAtomLoaded AtomSep.ObjLink.RODataAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hb := dataAtomRealizesSliceFor_bounds hreal
  unfold dataAtomRealizesSliceFor at hreal
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal
  have hstep : ∀ k, 0 ≤ k → k < baseOff →
      match relocSiteAtFor x86RelocArch atom.relocs k with
      | some r => k + relocClassBytes (x86RelocArch.dataRelocClass r.kind) ≤ baseOff
      | none => True := by
    intro k _ hk
    have ha := hslots.1 k (List.mem_range.mpr hk)
    cases hro : relocSiteAtFor x86RelocArch atom.relocs k with
    | none => trivial
    | some r => rw [hro] at ha; exact of_decide_eq_true ha
  obtain ⟨fuel', hf'⟩ := dataAtomRealizesBytes_advance atom.size 0 atom.bytes slice hreal.2
    baseOff (Nat.zero_le _) (by omega) hstep
  simp only [Nat.sub_zero] at hf'
  exact vtable_of_realizes_slots hb.1 targets baseOff fuel' (atom.bytes.drop baseOff) hf' hslots.2

/-- Symbol-list specialization of `cxxVtableAt_of_roDataAtomLoaded` for zero-addend method slots. -/
theorem cxxVtableAt_of_roDataAtomLoaded_syms (atom : ObjDataAtom) (pl : LinkPlacement)
    (baseOff : Nat) (syms : List String)
    (hslots : checkVtableRelocSlots atom baseOff (syms.map fun s => (TargetRef.sym s false, (0 : Int))) = true := by decide) :
    RODataAtomLoaded atom pl ⊢
      CxxVtableAt (pl.atomAddr atom.id + BitVec.ofNat 64 baseOff) .discarded (syms.map pl.symAddr) := by
  have h := cxxVtableAt_of_roDataAtomLoaded atom pl baseOff
    (syms.map fun s => (TargetRef.sym s false, (0 : Int))) hslots
  have hmap : (syms.map fun s => (TargetRef.sym s false, (0 : Int))).map
      (fun p => pl.targetBase p.1 + BitVec.ofInt 64 p.2) = syms.map pl.symAddr := by
    rw [List.map_map]; refine List.map_congr_left fun s _ => ?_
    simp [LinkPlacement.targetBase]
  rwa [hmap] at h

/-! ## 3. Polymorphic Object & Base-Class Subobject Focus -/

/-- Polymorphic Itanium C++ object at `objPtr`: 8-byte `vptr` at offset `0` paired with payload
    representation `bodyRep objPtr val`. -/
@[expose] def CxxObjWithVptrAt {α : Type} (vptr : BitVec 64) (dqObj : Dfrac)
    (bodyRep : BitVec 64 → α → X86.SepProp) (objPtr : BitVec 64) (val : α) : X86.SepProp :=
  X86.ptsToU64 objPtr dqObj vptr ∗ bodyRep objPtr val

instance cxxObjWithVptrAt_persist {α : Type} (vptr : BitVec 64)
    (bodyRep : BitVec 64 → α → X86.SepProp) (objPtr : BitVec 64) (val : α)
    [X86.SepPersistent (bodyRep objPtr val)] :
    X86.SepPersistent (CxxObjWithVptrAt vptr .discarded bodyRep objPtr val) := by
  unfold CxxObjWithVptrAt; infer_instance

/-- Ramified-frame focus of a base-class subobject `b : B` at `basePtr` inside a derived object
    represented by `derivedRep : D → X86.SepProp`, re-pluggable via `update : B → D`. -/
@[expose] def CxxBaseFocus {D B : Type}
    (baseRep : BitVec 64 → B → X86.SepProp) (derivedRep : D → X86.SepProp)
    (update : B → D) (basePtr : BitVec 64) (b : B) : X86.SepProp :=
  baseRep basePtr b ∗ (∀ₛ b', baseRep basePtr b' -∗ derivedRep (update b'))

namespace CxxBaseFocus

theorem intro {D B : Type} {P R : X86.SepProp}
    {baseRep : BitVec 64 → B → X86.SepProp} {derivedRep : D → X86.SepProp}
    {update : B → D} {basePtr : BitVec 64} {b : B}
    (hsplit : P ⊢ baseRep basePtr b ∗ R)
    (hclose : ∀ b', (R ∗ baseRep basePtr b') ⊢ derivedRep (update b')) :
    P ⊢ CxxBaseFocus baseRep derivedRep update basePtr b :=
  X86.Entails.trans hsplit (X86.sepConj_mono_right _ (X86.sepForall_intro fun b' => X86.sepImp_intro (hclose b')))

theorem close {D B : Type}
    (baseRep : BitVec 64 → B → X86.SepProp) (derivedRep : D → X86.SepProp)
    (update : B → D) (basePtr : BitVec 64) (b' : B) :
    (baseRep basePtr b' ∗ (∀ₛ y, baseRep basePtr y -∗ derivedRep (update y))) ⊢
      derivedRep (update b') :=
  X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepForall_elim _ b'))
    (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) (X86.sepImp_mp _ _))

theorem close_self {D B : Type}
    (baseRep : BitVec 64 → B → X86.SepProp) (derivedRep : D → X86.SepProp)
    (update : B → D) (basePtr : BitVec 64) (b : B) :
    CxxBaseFocus baseRep derivedRep update basePtr b ⊢ derivedRep (update b) :=
  close baseRep derivedRep update basePtr b

theorem close_read {D B : Type}
    {baseRep : BitVec 64 → B → X86.SepProp} {derivedRep : D → X86.SepProp}
    {update : B → D} {basePtr : BitVec 64} {b : B} {d : D} (hread : update b = d) :
    CxxBaseFocus baseRep derivedRep update basePtr b ⊢ derivedRep d := by
  rw [← hread]; exact close_self baseRep derivedRep update basePtr b

theorem compose {G D B : Type}
    {grandRep : G → X86.SepProp} {derivedRep : BitVec 64 → D → X86.SepProp}
    {baseRep : BitVec 64 → B → X86.SepProp}
    {updateG : D → G} {updateD : B → D} {derivedPtr basePtr : BitVec 64} {d : D} {b : B}
    (hinner : derivedRep derivedPtr d ⊢ CxxBaseFocus baseRep (derivedRep derivedPtr) updateD basePtr b) :
    CxxBaseFocus derivedRep grandRep updateG derivedPtr d ⊢
      CxxBaseFocus baseRep grandRep (fun b' => updateG (updateD b')) basePtr b := by
  refine intro
    (R := (∀ₛ b', baseRep basePtr b' -∗ derivedRep derivedPtr (updateD b')) ∗
          (∀ₛ d', derivedRep derivedPtr d' -∗ grandRep (updateG d')))
    (X86.Entails.trans (X86.sepConj_mono_left _ hinner) (by unfold CxxBaseFocus; sep_perm))
    fun b' => X86.Entails.trans (by sep_perm)
      (X86.Entails.trans (X86.sepConj_mono_left _ (close baseRep (derivedRep derivedPtr) updateD basePtr b'))
        (close derivedRep grandRep updateG derivedPtr (updateD b')))

theorem reaches_update {D B : Type} {cfg : RunCfg} {pc : BitVec 64}
    {baseRep : BitVec 64 → B → X86.SepProp} {derivedRep : D → X86.SepProp}
    {update : B → D} {basePtr : BitVec 64} {b b' : B} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hbody : X86.Reaches cfg pc (baseRep basePtr b ∗ F) (fun pc' => baseRep basePtr b' ∗ Q pc')) :
    X86.Reaches cfg pc (CxxBaseFocus baseRep derivedRep update basePtr b ∗ F)
      (fun pc' => derivedRep (update b') ∗ Q pc') := by
  let W : X86.SepProp := ∀ₛ y, baseRep basePtr y -∗ derivedRep (update y)
  refine X86.Reaches.conseq (by unfold CxxBaseFocus; sep_perm)
    (fun pc' => X86.Entails.trans (by sep_perm)
      (X86.sepConj_mono_left _ (close baseRep derivedRep update basePtr b')))
    (X86.Reaches.frame W hbody)

end CxxBaseFocus

/-! ## 4. Indirect Virtual-Dispatch Lifting (`CxxVirtualMethodSpec`) -/

/-- Behavioral contract of a virtual method at slot `slotIdx` of vtable `slots`, packaged directly
    over `ProofLib.X86.ABI.FnSpecAt`. -/
structure CxxVirtualMethodSpec (cfg : RunCfg) (ctx : X86.SepProp)
    (slots : List (BitVec 64)) (slotIdx : Nat) (spec : FnSpec) : Prop where
  hi : slotIdx < slots.length
  callee_ok : FnSpecAt cfg (slots[slotIdx]'hi) ctx spec

private theorem step_call_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.reg r), bs.length)) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let newRsp := rb.readReg64 .rsp - 8#64
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit newRsp 8)
      (fun pc' => ⌜pc' = rb.readReg64 r⌝ ∗ X86.regsOwn (rb.writeReg64 .rsp newRsp) ∗
        X86.retSlot newRsp nextRip) := by
  intro nextRip newRsp
  have hStep := X86.Reaches.step_mem_write_uninit (cfg := cfg) (pc := pc)
    (nextPc := rb.readReg64 r) (addr := newRsp) (bs := bs) (inst := .callInd (.reg r))
    (rb := rb) (rb' := rb.writeReg64 .rsp newRsp) (bsNew := AsmCore.leBytes64 nextRip)
    (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan => by
    have hrsp : s.readReg64 .rsp = rb.readReg64 .rsp := by rw [← hrb]; rfl
    have hr : s.readReg64 r = rb.readReg64 r := by rw [← hrb]; rfl
    have hcan8 : s.mem.canWrite newRsp 8 = true := hcan
    have hev : X86.execInstPure (.callInd (.reg r)) bs.length s =
        EvalResult.pure (((s.setMem (s.mem.writeBytes newRsp (AsmCore.leBytes64 nextRip))).writeReg64
          .rsp newRsp).setRip (rb.readReg64 r)) := by
      dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, writeOpSize]
      rw [hr, hrsp, hrip, hcan8]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, X86.mem_write64_eq_writeBytes]
      rfl
    dsimp only; rw [hev]
    have hlen8 : (AsmCore.leBytes64 nextRip).length ≤ 2 ^ 64 := by
      have : (AsmCore.leBytes64 nextRip).length = 8 := rfl
      omega
    refine ⟨hst, rfl, ?_,
      fun a => X86.mem_writeBytes_perm _ _ _ a,
      fun a => X86.mem_writeBytes_anon _ _ _ a,
      X86.mem_writeBytes_in _ _ _ hlen8,
      fun a ha => X86.mem_writeBytes_cells_out _ _ _ hlen8 ha,
      rfl, rfl, rfl, rfl, rfl⟩
    rw [← hrb]; rfl
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hStep
  refine X86.sepConj_mono_right _ ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun rbFinal => ?_
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hag => ?_
  have heq : rbFinal = rb.writeReg64 .rsp newRsp := X86Regs.agreeExcept_zero_iff.mp hag
  subst heq; exact X86.Entails.rfl

private theorem step_jmp_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpInd (.reg r), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = rb.readReg64 r⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hst hrip hrb => ?_
  subst hrip; subst hrb
  have hev : X86.execInstPure (.jmpInd (.reg r)) bs.length s =
      EvalResult.pure (s.setRip (s.readReg64 r)) := by
    simp [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize]
  rw [hev]; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Indirect virtual call (`call *%r`) lifting a `CxxVirtualMethodSpec` through `FnSpecAt`. -/
theorem cxx_vcall_slot_ok {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {ctx : X86.SepProp} {slots : List (BitVec 64)} {slotIdx : Nat} {spec : FnSpec}
    {r : Reg64} {rb : X86Regs} {cap : Nat}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.reg r), bs.length))
    (hNoRsp : X86Loc.gpr .rsp ∉ spec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : spec.stackNeed + 8 ≤ cap)
    (hmeth : CxxVirtualMethodSpec cfg ctx slots slotIdx spec)
    (hr : rb.readReg64 r = slots[slotIdx]'hmeth.hi) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ ctx ∗ tlsRes spec.tls ∗ x86V4Arch.ditInv spec.lm ∗
        X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        spec.spec.pre (readCallConvArgs spec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved spec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          spec.spec.post (readCallConvArgs spec.cc rb) (readCallConvRets spec.cc rb')) := by
  intro nextRip rbEntry
  have h8 : 8 ≤ cap := by omega
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (X86.extract_pers (X86.stackBytes_length_le (rb.readReg64 .rsp) cap))) ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun h264 => ?_
  have hSplit := X86.retSlot_push_split (rsp := rb.readReg64 .rsp) h8
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hSplit) (by sep_perm :
      _ ⊢ ((X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rb.readReg64 .rsp - 8#64) 8) ∗
        (ctx ∗ tlsRes spec.tls ∗ x86V4Arch.ditInv spec.lm ∗
          X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
          spec.spec.pre (readCallConvArgs spec.cc rb))))) ?_
  have hStep := step_call_reg64 (cfg := cfg) (pc := pc) (bs := bs) (r := r) (rb := rb)
    hext hpos hle15 hdec
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc1 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hpc1 => ?_
  rw [hpc1, hr]
  have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
  have hArgsEq : readCallConvArgs spec.cc rbEntry = readCallConvArgs spec.cc rb :=
    readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
  have hCall := hmeth.callee_ok rbEntry nextRip (cap - 8)
    (X86.rspAligned16_sub8_entry hAlign hRspGe) hDf (by omega)
  rw [hRspEntry, hArgsEq] at hCall
  refine X86.Reaches.bupd_post (X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hCall)
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => ?_))
    (X86.bupd_frame_l _ _)
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  have hRspBack : rb'.readReg64 .rsp = rb.readReg64 .rsp := by
    have hr' := hPres.1; rw [hRspEntry, BitVec.sub_add_cancel] at hr'; exact hr'
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ∗
        (X86.regsOwn rb' ∗ spec.spec.post (readCallConvArgs spec.cc rb) (readCallConvRets spec.cc rb')))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.retSlot_pop_join h8 h264)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  exact X86.pure_sepConj_intro_left ⟨hRspBack, hPres⟩ (by sep_perm)

/-- Indirect virtual tail call (`jmp *%r`) lifting a `CxxVirtualMethodSpec` directly to `FnSpecAt`. -/
theorem cxx_vtailcall_slot_ok {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {ctx : X86.SepProp} {slots : List (BitVec 64)} {slotIdx : Nat} {spec : FnSpec}
    {r : Reg64} {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpInd (.reg r), bs.length))
    (hAlign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hDf : rb.rflags.df = false)
    (hCap : spec.stackNeed ≤ cap)
    (hmeth : CxxVirtualMethodSpec cfg ctx slots slotIdx spec)
    (hr : rb.readReg64 r = slots[slotIdx]'hmeth.hi) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ ctx ∗ tlsRes spec.tls ∗ x86V4Arch.ditInv spec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        spec.spec.pre (readCallConvArgs spec.cc rb))
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved spec.cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          spec.spec.post (readCallConvArgs spec.cc rb) (readCallConvRets spec.cc rb')) := by
  have hStep := step_jmp_reg64 (cfg := cfg) (pc := pc) (bs := bs) (r := r) (rb := rb)
    hext hpos hle15 hdec
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre (by sep_perm)
      (X86.Reaches.frame
        (ctx ∗ tlsRes spec.tls ∗ x86V4Arch.ditInv spec.lm ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          spec.spec.pre (readCallConvArgs spec.cc rb)) hStep)) fun pc1 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hpc1 => ?_
  rw [hpc1, hr]
  exact X86.Reaches.mono_pre (by sep_perm) (hmeth.callee_ok rb retAddr cap hAlign hDf hCap)

end VerifiedLibraries.CxxAbiX86

end
