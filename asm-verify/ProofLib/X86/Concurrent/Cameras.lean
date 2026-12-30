/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.WorldBase
public import Iris.Algebra.OFE
public import Iris.Algebra.CMRA
public import Iris.Algebra.DFrac
public import Iris.Algebra.Agree
public import Iris.Algebra.Excl
public import Iris.Algebra.Functions
public import Iris.Algebra.View
public import Iris.Algebra.Auth
public import Iris.Algebra.Updates
public import Iris.Algebra.IProp
public import Iris.Algebra.Lib.DFracAgree
public import Iris.Algebra.Lib.MonoNat
public import Iris.Std.CoPset

/-!
# Iris Resource Algebras for Unified x86-64 SC Concurrency (`ProofLib.X86.Concurrent.Cameras`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Arm64` imports).
- **Purpose**: Provides the self-contained Iris resource algebras and open user-camera extension
  combinators backing `ProofLib.X86.Concurrent.World` and `ProofLib.X86.Concurrent.Invariants`:
  1. `AdditiveNat` & `LaterCreditUR` — authoritative later-credit algebra (`lcAuth`, `lcFrag`).
  2. `SpawnFrag` & `SpawnUR` — view-coupled single-threaded to multi-threaded spawn token camera.
  3. `CoPsetDisj` — disjoint `CoPset` mask camera for enabled/disabled invariant masks (`ownE`/`ownD`).
  4. Open user-camera extensions (`ExtraGF`, `emptyExtra`, `consExtra`, `singleExtra`, `InConstG`).
  5. Reusable ghost RAs (`ExclUR`, `ExclTokUR`, `OneShotUR`, `GhostVarUR`, `MonoNatUR`,
     `AuthNatUR`, `AuthSetUR`) and their validity / frame-preserving update lemmas.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace X86.Concurrent

open AtomSep (DiscreteVal)
open Iris Iris.OFE Iris.ORA Iris.UORA Iris.CMRA View

/-! ## 1. Additive `Nat` Camera & Later Credits (`AdditiveNat`, `LaterCreditUR`) -/

/-- Additive `Nat` camera (`op := +`, `unit := 0`, `core := 0`, always valid), backing
    authoritative later credits (`LaterCreditUR`) and additive permit pools (`AuthNatUR`). -/
@[ext]
structure AdditiveNat where
  val : Nat := 0
  deriving DecidableEq, Repr, Inhabited, BEq

namespace AdditiveNat

instance : Iris.COFE AdditiveNat := Iris.COFE.ofDiscrete AdditiveNat
instance : Iris.OFE.Discrete AdditiveNat := ⟨fun h => h⟩
instance (x : AdditiveNat) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

instance : Iris.CMRA AdditiveNat :=
  Iris.CMRA.ofDiscreteTotal (fun _ => ⟨0⟩) (fun a b => ⟨a.val + b.val⟩) (fun _ => True)
    (fun x y z => AdditiveNat.ext (Nat.add_assoc x.val y.val z.val).symm)
    (fun x y => AdditiveNat.ext (Nat.add_comm x.val y.val))
    (fun x => AdditiveNat.ext (Nat.zero_add x.val))
    (fun _ => rfl) (fun _ _ h => h)
    (fun _ _ => ⟨⟨0⟩, AdditiveNat.ext (Nat.zero_add _).symm⟩)

instance : Iris.ORA.Discrete AdditiveNat where discrete_valid h := h

instance : Iris.UCMRA AdditiveNat := Iris.UORA.ofUCMRAData {
  unit := ⟨0⟩
  unit_valid := trivial
  unit_left_id := by intro x; exact AdditiveNat.ext (Nat.zero_add x.val)
  pcore_unit := rfl
}

@[simp] theorem op_mk (a b : Nat) : (⟨a⟩ : AdditiveNat) • (⟨b⟩ : AdditiveNat) = ⟨a + b⟩ := rfl
@[simp] theorem unit_eq : (Iris.UORA.unit : AdditiveNat) = ⟨0⟩ := rfl
instance : Iris.ORA.CoreId (⟨0⟩ : AdditiveNat) := ⟨rfl⟩

end AdditiveNat

/-- Authoritative later-credit camera (`Auth AdditiveNat`). -/
abbrev LaterCreditUR := Iris.Auth AdditiveNat

@[expose] def lcAuth (n : Nat) : LaterCreditUR := Iris.Auth.auth (Iris.DFrac.own 1) ⟨n⟩
@[expose] def lcFrag (n : Nat) : LaterCreditUR := Iris.Auth.frag ⟨n⟩

@[simp] theorem lcFrag_zero : lcFrag 0 = Iris.UORA.unit := rfl
theorem lcFrag_op (m n : Nat) : lcFrag (m + n) = lcFrag m • lcFrag n := rfl
theorem lcAuth_valid (n : Nat) : ✓ lcAuth n := Iris.Auth.auth_valid.mpr trivial
theorem lcFrag_valid (n : Nat) : ✓ lcFrag n := Iris.Auth.frag_valid.mpr trivial

theorem lcAuth_op_lcFrag_valid_iff (m n : Nat) : ✓ (lcAuth m • lcFrag n) ↔ n ≤ m := by
  unfold lcAuth lcFrag
  rw [Iris.Auth.auth_both_valid_discrete]
  constructor
  · rintro ⟨⟨c, hc⟩, _⟩
    have hval : m = n + c.val := congrArg AdditiveNat.val hc
    omega
  · intro hle
    exact ⟨⟨⟨m - n⟩, AdditiveNat.ext (by change m = n + (m - n); omega)⟩, trivial⟩

theorem lc_update_alloc (m n : Nat) : lcAuth m ~~> lcAuth (m + n) • lcFrag n := by
  unfold lcAuth lcFrag
  refine Iris.View.auth_one_alloc fun k bf h => ?_
  obtain ⟨⟨c, hinc⟩, _⟩ := AuthViewRel.iff_inc.mp h
  have heq : m = bf.val + c.val :=
    congrArg AdditiveNat.val (Iris.OFE.Discrete.discrete_0 (hinc.le (Nat.zero_le k)))
  refine AuthViewRel.of_inc ⟨⟨c, OFE.Dist.of_eq (AdditiveNat.ext ?_)⟩, trivial⟩
  change m + n = (n + bf.val) + c.val
  omega

theorem lc_update_consume (m n : Nat) : lcAuth (m + n) • lcFrag n ~~> lcAuth m := by
  unfold lcAuth lcFrag
  refine Iris.View.auth_one_op_frag_dealloc fun k bf h => ?_
  obtain ⟨⟨c, hinc⟩, _⟩ := AuthViewRel.iff_inc.mp h
  have heq : m + n = n + bf.val + c.val :=
    congrArg AdditiveNat.val (Iris.OFE.Discrete.discrete_0 (hinc.le (Nat.zero_le k)))
  refine AuthViewRel.of_inc ⟨⟨c, OFE.Dist.of_eq (AdditiveNat.ext ?_)⟩, trivial⟩
  change m = bf.val + c.val
  omega

theorem lc_update_consume_one (m : Nat) : lcAuth (m + 1) • lcFrag 1 ~~> lcAuth m :=
  lc_update_consume m 1

/-! ## 2. View-Coupled Single- and Multi-Thread Spawn Camera (`SpawnFrag`, `SpawnUR`) -/

/-- Fragment camera for single-threaded discardable-fraction ownership vs. persistent
    multi-threaded mode. -/
inductive SpawnFrag where
  | none | st (dq : Iris.DFrac) | mt | invalid
  deriving DecidableEq

namespace SpawnFrag

instance : Inhabited SpawnFrag := ⟨.none⟩
instance : Iris.COFE SpawnFrag := Iris.COFE.ofDiscrete SpawnFrag
instance : Iris.OFE.Discrete SpawnFrag := ⟨fun h => h⟩
instance (x : SpawnFrag) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

@[expose] def opVal : SpawnFrag → SpawnFrag → SpawnFrag
  | .none, y => y
  | x, .none => x
  | .st dq1, .st dq2 => .st (dq1 • dq2)
  | .mt, .mt => .mt
  | _, _ => .invalid

@[expose] def coreVal : SpawnFrag → SpawnFrag
  | .none => .none
  | .st (.own _) => .none
  | .st .discard | .st (.ownDiscard _) => .st .discard
  | .mt => .mt
  | .invalid => .invalid

@[expose] def ValidProp : SpawnFrag → Prop
  | .none | .mt => True
  | .st dq => ✓ dq
  | .invalid => False

instance : Iris.CMRA SpawnFrag :=
  Iris.CMRA.ofDiscreteTotal coreVal opVal ValidProp
    (fun a b c => by cases a <;> cases b <;> cases c <;> simp only [opVal]; exact congrArg st Iris.ORA.assoc)
    (fun a b => by cases a <;> cases b <;> simp only [opVal]; exact congrArg st Iris.ORA.comm)
    (fun x => by cases x with | st dq => cases dq <;> rfl | _ => rfl)
    (fun x => by cases x with | st dq => cases dq <;> rfl | _ => rfl)
    (fun x y h => by
      cases x <;> cases y <;>
        first | trivial | exact h | exact Iris.ORA.valid_op_left h | exact False.elim h)
    (fun x y => by
      cases x with
      | none => exact ⟨coreVal y, rfl⟩
      | invalid => exact ⟨.invalid, by cases y <;> rfl⟩
      | mt => cases y <;> first | exact ⟨.none, rfl⟩ | exact ⟨.mt, rfl⟩ | exact ⟨.invalid, rfl⟩
      | st dq1 =>
        cases dq1 with
        | own f => exact ⟨coreVal (opVal (.st (.own f)) y), rfl⟩
        | discard | ownDiscard _ =>
          cases y with
          | st dq2 => cases dq2 <;> exact ⟨.none, rfl⟩
          | none => exact ⟨.none, rfl⟩
          | mt | invalid => exact ⟨.invalid, rfl⟩)

instance : Iris.ORA.Discrete SpawnFrag where discrete_valid h := h

instance : Iris.UCMRA SpawnFrag := Iris.UORA.ofUCMRAData {
  unit := .none
  unit_valid := trivial
  unit_left_id := by intro _; rfl
  pcore_unit := rfl
}

@[simp] theorem unit_eq : (Iris.UORA.unit : SpawnFrag) = .none := rfl
@[simp] theorem op_st (dq1 dq2 : Iris.DFrac) :
    (SpawnFrag.st dq1) • (SpawnFrag.st dq2) = .st (dq1 • dq2) := rfl
instance : Iris.ORA.CoreId (SpawnFrag.st .discard) := ⟨rfl⟩
instance : Iris.ORA.CoreId SpawnFrag.mt := ⟨rfl⟩

end SpawnFrag

/-- View relation coupling authoritative `isMulti : Bool` to `SpawnFrag`:
    `false` admits valid single-thread fractions; `true` admits only `.none` or `.mt`. -/
@[expose] def SpawnViewRel : Iris.ViewRel (DiscreteVal Bool) SpawnFrag :=
  fun _ isMulti f =>
    match isMulti.val with
    | false => f = .none ∨ ∃ dq, f = .st dq ∧ ✓ dq
    | true => f = .none ∨ f = .mt

instance instIsViewRelSpawn : Iris.IsViewRel SpawnViewRel :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha; subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Iris.OFE.Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      subst hbf_eq
      cases hm : a1.val <;> simp only [SpawnViewRel, hm] at hrel ⊢
      · rcases hrel with h | ⟨dq, h, hvdq⟩
        · cases b2 <;> cases bf <;> first | exact Or.inl rfl | cases h
        · cases b2 <;> cases bf <;> first | exact Or.inl rfl | cases h
          · exact Or.inr ⟨dq, rfl, hvdq⟩
          · exact Or.inr ⟨_, rfl, Iris.ORA.valid_op_left hvdq⟩
      · rcases hrel with h | h <;>
          cases b2 <;> cases bf <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h)
    (rel_validN := fun _ a _ hrel => by
      cases hm : a.val <;> simp only [SpawnViewRel, hm] at hrel
      · rcases hrel with rfl | ⟨_, rfl, hvdq⟩; exact trivial; exact hvdq
      · rcases hrel with rfl | rfl <;> trivial)
    (rel_unit := fun _ => ⟨⟨false⟩, Or.inl rfl⟩)

instance instIsViewRelDiscreteSpawn : Iris.IsViewRelDiscrete SpawnViewRel := ⟨fun _ _ _ h => h⟩

/-- View-coupled single-threaded / multi-threaded spawn token camera. -/
abbrev SpawnUR := Iris.View SpawnViewRel

@[expose] def spawnAuth (isMulti : Bool) : SpawnUR := ●V (DiscreteVal.mk isMulti)
@[expose] def spawnSingle (dq : Iris.DFrac) : SpawnUR := ◯V (.st dq)
@[expose] def spawnMulti : SpawnUR := ◯V .mt

theorem spawnSingle_op (dq1 dq2 : Iris.DFrac) :
    spawnSingle (dq1 • dq2) = spawnSingle dq1 • spawnSingle dq2 := rfl

instance spawnSingle_discard_coreId : Iris.ORA.CoreId (spawnSingle .discard) := Iris.View.instCoreIdFrag
instance spawnMulti_coreId : Iris.ORA.CoreId spawnMulti := Iris.View.instCoreIdFrag

theorem spawnSingle_discard_update (q : Iris.Qp) :
    spawnSingle (.own q) ~~> spawnSingle .discard := by
  unfold spawnSingle
  refine Iris.View.frag_update fun a _ bf hrel => ?_
  cases hm : a.val <;> simp only [SpawnViewRel, hm] at hrel ⊢
  · cases bf with
    | none => exact Or.inr ⟨.discard, rfl, Iris.DFrac.valid_discard⟩
    | st dqf =>
      rcases hrel with h | ⟨_, h, hvdq⟩
      · cases h
      · cases h
        exact Or.inr ⟨Iris.DFrac.discard • dqf, rfl,
          Iris.ORA.Discrete.discrete_valid (Iris.DFrac.update_discard 0 (some dqf) hvdq.validN)⟩
    | mt | invalid => rcases hrel with h | ⟨_, h, _⟩ <;> cases h
  · cases bf <;> rcases hrel with h | h <;> cases h

theorem spawnSingle_multi_invalid (dq : Iris.DFrac) : ¬ ✓ (spawnSingle dq • spawnMulti) := by
  intro hv
  have ⟨a, hrel⟩ := (Iris.View.frag_validN_iff (R := SpawnViewRel) (n := 0) (b := .invalid)).mp
    (hv.validN (n := 0))
  cases hm : a.val <;> simp only [SpawnViewRel, hm] at hrel
  · rcases hrel with h | ⟨_, h, _⟩ <;> cases h
  · rcases hrel with h | h <;> cases h

theorem spawnAuth_false_multi_invalid : ¬ ✓ (spawnAuth false • spawnMulti) := by
  intro hv
  have hrel := (Iris.View.auth_one_op_frag_validN_iff (R := SpawnViewRel) (n := 0)).mp (hv.validN (n := 0))
  rcases hrel with h | ⟨_, h, _⟩ <;> cases h

theorem spawnAuth_true_single_invalid (dq : Iris.DFrac) : ¬ ✓ (spawnAuth true • spawnSingle dq) := by
  intro hv
  have hrel := (Iris.View.auth_one_op_frag_validN_iff (R := SpawnViewRel) (n := 0)).mp (hv.validN (n := 0))
  rcases hrel with h | h <;> cases h

theorem spawnAuth_false_single_valid {dq : Iris.DFrac} (hdq : ✓ dq) :
    ✓ (spawnAuth false • spawnSingle dq) :=
  Iris.ORA.valid_iff_validN.mpr fun n =>
    (Iris.View.auth_one_op_frag_validN_iff (R := SpawnViewRel) (n := n)).mpr (Or.inr ⟨dq, rfl, hdq⟩)

theorem spawnAuth_true_multi_valid : ✓ (spawnAuth true • spawnMulti) :=
  Iris.ORA.valid_iff_validN.mpr fun n =>
    (Iris.View.auth_one_op_frag_validN_iff (R := SpawnViewRel) (n := n)).mpr (Or.inr rfl)

theorem spawn_transition_update :
    spawnAuth false • spawnSingle (.own 1) ~~> spawnAuth true • spawnMulti := by
  unfold spawnAuth spawnSingle spawnMulti
  refine Iris.View.auth_one_op_frag_update fun _ bf hrel => ?_
  cases bf with
  | none => exact Or.inr rfl
  | st dqf =>
    rcases hrel with h | ⟨_, h, hvdq⟩
    · cases h
    · cases h; exact False.elim (Iris.ORA.Exclusive.exclusive0_l (x := Iris.DFrac.own 1) dqf hvdq.validN)
  | mt | invalid => rcases hrel with h | ⟨_, h, _⟩ <;> cases h

/-! ## 3. Disjoint `CoPset` Mask Camera (`CoPsetDisj`) -/

/-- Decidable disjointness test on `CoPset` (`E1 ∩ E2 = ∅`). -/
@[expose] def coPsetDisjBool (E1 E2 : CoPset) : Bool :=
  (E1 ∩ E2) == (∅ : CoPset)

/-- Set difference `E1 \ E2` on `CoPset`. -/
abbrev coPsetDiff (E1 E2 : CoPset) : CoPset :=
  CoPset.diff E1 E2

theorem coPset_mem_diff {E1 E2 : CoPset} {p : Pos} :
    p ∈ coPsetDiff E1 E2 ↔ p ∈ E1 ∧ p ∉ E2 := by
  unfold coPsetDiff CoPset.diff
  rw [CoPset.in_inter, CoPset.in_complement]

theorem coPsetDisjBool_iff {E1 E2 : CoPset} :
    coPsetDisjBool E1 E2 = true ↔ ∀ p : Pos, ¬ (p ∈ E1 ∧ p ∈ E2) := by
  unfold coPsetDisjBool
  rw [beq_iff_eq]
  constructor
  · intro heq p ⟨h1, h2⟩
    have hm : p ∈ E1 ∩ E2 := CoPset.in_inter.mpr ⟨h1, h2⟩
    rw [heq] at hm
    exact CoPset.mem_empty hm
  · intro hdisj
    apply CoPset.ext
    intro p
    constructor
    · intro hm; exact False.elim (hdisj p (CoPset.in_inter.mp hm))
    · intro hm; exact False.elim (CoPset.mem_empty hm)

theorem coPset_union_diff_cancel {E1 E2 : CoPset} (hsub : E2 ⊆ E1) :
    E2 ∪ coPsetDiff E1 E2 = E1 := by
  apply CoPset.ext
  intro p
  rw [CoPset.in_union, coPset_mem_diff]
  constructor
  · rintro (h2 | ⟨h1, _⟩)
    · exact hsub p h2
    · exact h1
  · intro h1
    by_cases h2 : p ∈ E2
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2⟩

theorem coPset_disj_diff {E1 E2 : CoPset} :
    coPsetDisjBool E2 (coPsetDiff E1 E2) = true := by
  rw [coPsetDisjBool_iff]
  intro p ⟨h2, hd⟩
  exact (coPset_mem_diff.mp hd).2 h2

theorem coPset_union_comm (E1 E2 : CoPset) : E1 ∪ E2 = E2 ∪ E1 := by
  apply CoPset.ext; intro p; simp only [CoPset.in_union, or_comm]

theorem coPset_union_assoc (E1 E2 E3 : CoPset) : (E1 ∪ E2) ∪ E3 = E1 ∪ (E2 ∪ E3) := by
  apply CoPset.ext; intro p; simp only [CoPset.in_union, or_assoc]

theorem coPset_union_empty_l (E : CoPset) : ∅ ∪ E = E := by
  apply CoPset.ext; intro p
  simp only [CoPset.in_union]
  exact ⟨fun h => h.elim (fun h0 => False.elim (CoPset.mem_empty h0)) id, Or.inr⟩

/-- Disjoint-union camera over `CoPset` masks (`ownE`, `ownD`). -/
inductive CoPsetDisj where
  | set (E : CoPset)
  | invalid

namespace CoPsetDisj

instance : Inhabited CoPsetDisj := ⟨.set ∅⟩
instance : COFE CoPsetDisj := COFE.ofDiscrete CoPsetDisj
instance : OFE.Discrete CoPsetDisj := ⟨fun h => h⟩
instance (x : CoPsetDisj) : OFE.DiscreteE x := ⟨fun h => h⟩

@[expose] def opVal : CoPsetDisj → CoPsetDisj → CoPsetDisj
  | .set E1, .set E2 => if coPsetDisjBool E1 E2 then .set (E1 ∪ E2) else .invalid
  | _, _ => .invalid

@[expose] def ValidProp : CoPsetDisj → Prop
  | .set _ => True
  | .invalid => False

theorem opVal_comm (a b : CoPsetDisj) : opVal a b = opVal b a := by
  cases a with
  | invalid => cases b <;> rfl
  | set E1 =>
    cases b with
    | invalid => rfl
    | set E2 =>
      have hcomm : coPsetDisjBool E1 E2 = coPsetDisjBool E2 E1 := by
        apply Bool.eq_iff_iff.mpr
        rw [coPsetDisjBool_iff, coPsetDisjBool_iff]
        exact ⟨fun h p ⟨h2, h1⟩ => h p ⟨h1, h2⟩, fun h p ⟨h1, h2⟩ => h p ⟨h2, h1⟩⟩
      simp only [opVal, hcomm, coPset_union_comm]

theorem opVal_assoc (a b c : CoPsetDisj) :
    opVal (opVal a b) c = opVal a (opVal b c) := by
  cases a with
  | invalid => cases b <;> cases c <;> rfl
  | set E1 =>
    cases b with
    | invalid => cases c <;> rfl
    | set E2 =>
      cases c with
      | invalid =>
        simp only [opVal]
        by_cases h : coPsetDisjBool E1 E2 = true <;> simp [h]
      | set E3 =>
        simp only [opVal]
        by_cases h12 : coPsetDisjBool E1 E2 = true
        · by_cases h23 : coPsetDisjBool E2 E3 = true
          · by_cases h13 : coPsetDisjBool E1 E3 = true
            · have h12_3 : coPsetDisjBool (E1 ∪ E2) E3 = true := by
                rw [coPsetDisjBool_iff] at h12 h23 h13 ⊢
                intro p ⟨h12p, h3p⟩
                rcases CoPset.in_union.mp h12p with h1p | h2p
                · exact h13 p ⟨h1p, h3p⟩
                · exact h23 p ⟨h2p, h3p⟩
              have h1_23 : coPsetDisjBool E1 (E2 ∪ E3) = true := by
                rw [coPsetDisjBool_iff] at h12 h23 h13 ⊢
                intro p ⟨h1p, h23p⟩
                rcases CoPset.in_union.mp h23p with h2p | h3p
                · exact h12 p ⟨h1p, h2p⟩
                · exact h13 p ⟨h1p, h3p⟩
              simp only [h12, h23, h12_3, h1_23, ↓reduceIte, coPset_union_assoc]
            · have h12_3 : coPsetDisjBool (E1 ∪ E2) E3 = false := by
                apply Bool.eq_false_iff.mpr; intro hc; apply h13
                rw [coPsetDisjBool_iff] at hc ⊢
                intro p ⟨h1p, h3p⟩; exact hc p ⟨CoPset.in_union.mpr (Or.inl h1p), h3p⟩
              have h1_23 : coPsetDisjBool E1 (E2 ∪ E3) = false := by
                apply Bool.eq_false_iff.mpr; intro hc; apply h13
                rw [coPsetDisjBool_iff] at hc ⊢
                intro p ⟨h1p, h3p⟩; exact hc p ⟨h1p, CoPset.in_union.mpr (Or.inr h3p)⟩
              simp only [h12, h23, h12_3, h1_23, ↓reduceIte, Bool.false_eq_true]
          · have h23f : coPsetDisjBool E2 E3 = false := Bool.eq_false_iff.mpr h23
            have h12_3 : coPsetDisjBool (E1 ∪ E2) E3 = false := by
              apply Bool.eq_false_iff.mpr; intro hc; apply h23
              rw [coPsetDisjBool_iff] at hc ⊢
              intro p ⟨h2p, h3p⟩; exact hc p ⟨CoPset.in_union.mpr (Or.inr h2p), h3p⟩
            simp only [h12, h23f, h12_3, ↓reduceIte, Bool.false_eq_true]
        · have h12f : coPsetDisjBool E1 E2 = false := Bool.eq_false_iff.mpr h12
          by_cases h23 : coPsetDisjBool E2 E3 = true
          · have h1_23 : coPsetDisjBool E1 (E2 ∪ E3) = false := by
              apply Bool.eq_false_iff.mpr; intro hc; apply h12
              rw [coPsetDisjBool_iff] at hc ⊢
              intro p ⟨h1p, h2p⟩; exact hc p ⟨h1p, CoPset.in_union.mpr (Or.inl h2p)⟩
            simp only [h12f, h23, h1_23, ↓reduceIte, Bool.false_eq_true]
          · have h23f : coPsetDisjBool E2 E3 = false := Bool.eq_false_iff.mpr h23
            simp only [h12f, h23f, Bool.false_eq_true, ↓reduceIte]

instance : CMRA CoPsetDisj :=
  CMRA.ofDiscreteTotal
    (fun _ => .set ∅) opVal ValidProp
    (fun a b c => (opVal_assoc a b c).symm)
    opVal_comm
    (fun a => by
      cases a with
      | invalid => rfl
      | set E =>
        have hdisj : coPsetDisjBool ∅ E = true := by
          rw [coPsetDisjBool_iff]; intro p ⟨h0, _⟩; exact CoPset.mem_empty h0
        simp only [opVal, hdisj, ↓reduceIte, coPset_union_empty_l])
    (fun _ => rfl)
    (fun a _ hv => by cases a with | set _ => trivial | invalid => exact hv)
    (fun _ _ => ⟨.set ∅, by
      have hdisj : coPsetDisjBool ∅ ∅ = true := by
        rw [coPsetDisjBool_iff]; intro p ⟨h0, _⟩; exact CoPset.mem_empty h0
      simp only [opVal, hdisj, ↓reduceIte, coPset_union_empty_l]⟩)

instance : Iris.ORA.Discrete CoPsetDisj where discrete_valid h := h

instance : UCMRA CoPsetDisj := Iris.UORA.ofUCMRAData {
  unit := .set ∅
  unit_valid := trivial
  unit_left_id {a} := by
    cases a with
    | invalid => rfl
    | set E =>
      have hdisj : coPsetDisjBool ∅ E = true := by
        rw [coPsetDisjBool_iff]; intro p ⟨h0, _⟩; exact CoPset.mem_empty h0
      change opVal (.set ∅) (.set E) = .set E
      simp only [opVal, hdisj, ↓reduceIte, coPset_union_empty_l]
  pcore_unit := rfl
}

theorem op_set_of_disj {E1 E2 : CoPset} (h : coPsetDisjBool E1 E2 = true) :
    (CoPsetDisj.set E1 • CoPsetDisj.set E2) = CoPsetDisj.set (E1 ∪ E2) := by
  change opVal (.set E1) (.set E2) = .set (E1 ∪ E2)
  simp only [opVal, h, ↓reduceIte]

theorem valid_op_set_disj {E1 E2 : CoPset} (hv : ✓ (CoPsetDisj.set E1 • CoPsetDisj.set E2)) :
    coPsetDisjBool E1 E2 = true := by
  by_cases h : coPsetDisjBool E1 E2 = true
  · exact h
  · exfalso
    have hf : coPsetDisjBool E1 E2 = false := Bool.eq_false_iff.mpr h
    have heq : CoPsetDisj.set E1 • CoPsetDisj.set E2 = CoPsetDisj.invalid := by
      change opVal (.set E1) (.set E2) = .invalid
      simp only [opVal, hf, Bool.false_eq_true, ↓reduceIte]
    rw [heq] at hv
    exact hv

end CoPsetDisj

/-! ## 4. Open User-Camera Extensions (`ExtraGF`, `emptyExtra`, `consExtra`, `InConstG`) -/

/-- Alias for Iris functor slot index (`Nat`). -/
abbrev GType := Iris.GType

/-- User-extensible family of `Iris.GFunctor`s mounted starting after the fixed engine slots. -/
abbrev ExtraGF := Nat → Iris.GFunctor.{0, 0, 0}

/-- Empty user-camera extension (every extra slot holds `Unit`). -/
@[expose, reducible] def emptyExtra : ExtraGF :=
  fun _ => ⟨Iris.constOF Unit⟩

/-- Prepend a constant `UCMRA` camera `A` at slot `0` of a user-camera extension `rest`. -/
@[expose, reducible] def consExtra (A : Type) [Iris.UCMRA A] (rest : ExtraGF) : ExtraGF
  | 0 => ⟨Iris.constOF A⟩
  | n + 1 => rest n

/-- Convenience 1-slot user extension plugging a single custom camera `A` into extra slot `0`. -/
@[expose, reducible] def singleExtra (A : Type) [Iris.UCMRA A] : ExtraGF :=
  consExtra A emptyExtra

/-- Typeclass witnessing that user extension `Extra` stores constant camera `A` at `slot`. -/
class InConstG (Extra : ExtraGF) (A : Type) [Iris.UCMRA A] where
  slot : Nat
  eq : Extra slot = ⟨Iris.constOF A⟩

instance (priority := high) instInConstGConsHead (A : Type) [Iris.UCMRA A]
    (rest : ExtraGF) : InConstG (consExtra A rest) A where
  slot := 0
  eq := rfl

instance (priority := low) instInConstGConsTail (A B : Type) [Iris.UCMRA A] [Iris.UCMRA B]
    (rest : ExtraGF) [h : InConstG rest B] :
    InConstG (consExtra A rest) B where
  slot := h.slot + 1
  eq := h.eq

/-! ## 5. `DFrac` / `Qp` Fraction Arithmetic Helpers -/

theorem dfrac_half_op_half :
    (DFrac.own (Qp.half 1) : DFrac) • DFrac.own (Qp.half 1) = DFrac.own 1 := by
  show DFrac.own (Qp.half 1 + Qp.half 1) = DFrac.own 1
  congr 1; apply Subtype.ext; change (1 / 2 : Rat) + (1 / 2 : Rat) = 1; grind

theorem dfrac_own_one_op_invalid (dq : DFrac) : ¬ ✓ ((DFrac.own 1 : DFrac) • dq) := fun hv =>
  Iris.ORA.Exclusive.exclusive0_l (x := DFrac.own 1) dq hv.validN

theorem dfrac_three_halves_invalid :
    ¬ ✓ (((DFrac.own (Qp.half 1) : DFrac) • DFrac.own (Qp.half 1)) • DFrac.own (Qp.half 1)) := by
  rw [dfrac_half_op_half]
  exact dfrac_own_one_op_invalid _

/-! ## 6. Reusable Ghost Resource Algebras -/

private theorem option_some_update {A : Type} [Iris.CMRA A] {a b : A} (h : a ~~> b) :
    (some a : Option A) ~~> some b := by
  intro n mz hv
  cases mz with
  | none => exact h n none hv
  | some z =>
    cases z with
    | none => exact h n none hv
    | some c => exact h n (some c) hv

/-! ### 6a. Exclusive Value & Lock Tokens (`ExclUR`, `ExclTokUR`) -/

/-- Unital exclusive value camera over `α`. -/
abbrev ExclUR (α : Type) : Type := Option (Iris.Excl (DiscreteVal α))

/-- Unital exclusive lock / claim token camera. -/
abbrev ExclTokUR : Type := ExclUR Unit

theorem exclUR_valid {α : Type} (a : α) : ✓ (some (Iris.Excl.excl (DiscreteVal.mk a)) : ExclUR α) :=
  trivial

theorem exclUR_op_invalid {α : Type} (a b : α) :
    ¬ ✓ ((some (Iris.Excl.excl (DiscreteVal.mk a)) : ExclUR α) • some (Iris.Excl.excl ⟨b⟩)) :=
  fun hv => hv

theorem exclUR_update {α : Type} (a b : α) :
    (some (Iris.Excl.excl (DiscreteVal.mk a)) : ExclUR α) ~~> some (Iris.Excl.excl ⟨b⟩) :=
  option_some_update (Iris.Update.exclusive (x := Iris.Excl.excl (DiscreteVal.mk a))
    (y := Iris.Excl.excl ⟨b⟩) trivial)

/-! ### 6b. One-Shot State-Transition Camera (`OneShotUR`) -/

/-- Computable discrete unital one-shot camera: starts at exclusive `.pending` and transitions
    irreversibly to persistent agreeing `.shot (toAgree ⟨a⟩)`. -/
inductive OneShotUR (α : Type) : Type where
  | empty
  | pending
  | shot (ag : Iris.Agree (DiscreteVal α))
  | invalid

namespace OneShotUR

@[expose] def opVal {α : Type} : OneShotUR α → OneShotUR α → OneShotUR α
  | .empty, y => y
  | x, .empty => x
  | .shot a, .shot b => .shot (a • b)
  | _, _ => .invalid

@[expose] def coreVal {α : Type} : OneShotUR α → OneShotUR α
  | .empty | .pending => .empty
  | .shot a => .shot a
  | .invalid => .invalid

@[expose] def ValidProp {α : Type} : OneShotUR α → Prop
  | .empty | .pending => True
  | .shot a => ✓ a
  | .invalid => False

instance {α : Type} : Iris.COFE (OneShotUR α) := Iris.COFE.ofDiscrete (OneShotUR α)
instance {α : Type} : Iris.OFE.Discrete (OneShotUR α) := ⟨fun h => h⟩
instance {α : Type} (x : OneShotUR α) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

instance {α : Type} : Iris.CMRA (OneShotUR α) :=
  Iris.CMRA.ofDiscreteTotal coreVal opVal ValidProp
    (by intro x y z; cases x <;> cases y <;> cases z <;> simp [opVal, ORA.assoc])
    (by intro x y; cases x <;> cases y <;> simp [opVal, ORA.comm])
    (by intro x; cases x <;> simp [coreVal, opVal, Agree.idemp])
    (by intro x; cases x <;> rfl)
    (by
      intro x y hv
      cases x <;> cases y <;> simp only [opVal, ValidProp] at hv ⊢
      · exact hv
      · exact ORA.valid_op_left hv)
    (by
      intro x y
      cases x <;> cases y
      all_goals first
        | exact ⟨.empty, rfl⟩
        | exact ⟨.invalid, rfl⟩
        | (rename_i b; exact ⟨.shot b, rfl⟩))

instance {α : Type} : Iris.ORA.Discrete (OneShotUR α) where discrete_valid h := h

instance {α : Type} : Iris.UCMRA (OneShotUR α) := Iris.UORA.ofUCMRAData {
  unit := .empty
  unit_valid := trivial
  unit_left_id := by intro x; cases x <;> rfl
  pcore_unit := rfl
}

instance shot_coreId {α : Type} (ag : Iris.Agree (DiscreteVal α)) :
    CoreId (OneShotUR.shot ag) := ⟨rfl⟩

theorem pending_valid {α : Type} : ✓ (OneShotUR.pending : OneShotUR α) := trivial

theorem shot_valid {α : Type} (a : α) : ✓ (OneShotUR.shot (Iris.toAgree ⟨a⟩) : OneShotUR α) :=
  Agree.toAgree_valid

theorem pending_op_invalid {α : Type} :
    ¬ ✓ ((OneShotUR.pending : OneShotUR α) • OneShotUR.pending) := fun hv => hv

theorem pending_shot_invalid {α : Type} (a : α) :
    ¬ ✓ ((OneShotUR.pending : OneShotUR α) • OneShotUR.shot (Iris.toAgree ⟨a⟩)) := fun hv => hv

theorem shot_agree {α : Type} {a b : α}
    (hv : ✓ ((OneShotUR.shot (Iris.toAgree ⟨a⟩) : OneShotUR α) •
      OneShotUR.shot (Iris.toAgree ⟨b⟩))) :
    a = b :=
  congrArg DiscreteVal.val (Iris.toAgree_op_valid_iff_eq.mp hv)

theorem shoot_update {α : Type} (a : α) :
    (OneShotUR.pending : OneShotUR α) ~~> OneShotUR.shot (Iris.toAgree ⟨a⟩) := by
  intro n mz hv
  cases mz with
  | none => exact Agree.toAgree_valid
  | some z =>
    cases z with
    | empty => exact Agree.toAgree_valid
    | pending | shot _ | invalid => exact False.elim hv

end OneShotUR

/-! ### 6c. Fractional & Half-Ownership Ghost Variables (`GhostVarUR`) -/

/-- Unital discardable-fraction agreement camera over `α`. -/
abbrev GhostVarUR (α : Type) : Type := Option (Iris.DFracAgree.DFracAgreeR (DiscreteVal α))

@[expose] def ghostVarVal {α : Type} (dq : DFrac) (a : α) : GhostVarUR α :=
  some (Iris.DFracAgree.mk dq ⟨a⟩)

instance instCoreIdGhostVarDiscard {α : Type} (a : α) :
    CoreId (ghostVarVal .discard a) := by
  unfold ghostVarVal
  exact ⟨rfl⟩

theorem ghostVarUR_valid {α : Type} {dq : DFrac} (hdq : ✓ dq) (a : α) :
    ✓ ghostVarVal dq a :=
  Iris.DFracAgree.mk_valid.mpr hdq

theorem ghostVarUR_op {α : Type} (dq1 dq2 : DFrac) (a : α) :
    ghostVarVal (dq1 • dq2) a = ghostVarVal dq1 a • ghostVarVal dq2 a := by
  unfold ghostVarVal
  exact congrArg some Iris.DFracAgree.mk_op

theorem ghostVarUR_op_valid_iff {α : Type} (dq1 dq2 : DFrac) (a1 a2 : α) :
    ✓ (ghostVarVal dq1 a1 • ghostVarVal dq2 a2) ↔ ✓ (dq1 • dq2) ∧ a1 = a2 := by
  have h := Iris.DFracAgree.op_valid (d₁ := dq1) (d₂ := dq2)
    (a₁ := DiscreteVal.mk a1) (a₂ := DiscreteVal.mk a2)
  exact h.trans ⟨fun ⟨hd, heq⟩ => ⟨hd, congrArg DiscreteVal.val heq⟩,
                 fun ⟨hd, heq⟩ => ⟨hd, congrArg DiscreteVal.mk heq⟩⟩

theorem ghostVarUR_update {α : Type} (a b : α) :
    ghostVarVal (.own 1) a ~~> ghostVarVal (.own 1) b := by
  refine option_some_update ?_
  exact Iris.Update.exclusive (Iris.DFracAgree.mk_valid.mpr DFrac.valid_own_one)

theorem ghostVarUR_update_2 {α : Type} {dq1 dq2 : DFrac} (hd : dq1 • dq2 = .own 1) (a1 a2 b : α) :
    ghostVarVal dq1 a1 • ghostVarVal dq2 a2 ~~> ghostVarVal dq1 b • ghostVarVal dq2 b :=
  option_some_update (Iris.DFracAgree.update₂ hd)

theorem ghostVarUR_persist {α : Type} (dq : DFrac) (a : α) :
    ghostVarVal dq a ~~> ghostVarVal .discard a :=
  option_some_update Iris.DFracAgree.persist

/-! ### 6d. Authoritative Monotone Counter (`MonoNatUR`) -/

/-- Authoritative monotone `Nat` counter camera (`Iris.MonoNat`). -/
abbrev MonoNatUR : Type := Iris.MonoNat

theorem monoNatUR_auth_valid (dq : DFrac) (n : Nat) :
    ✓ (Iris.MonoNat.auth dq ⟨n⟩ : MonoNatUR) ↔ ✓ dq :=
  Iris.MonoNat.auth_dfrac_valid dq ⟨n⟩

theorem monoNatUR_auth_op (dq1 dq2 : DFrac) (n : Nat) :
    (Iris.MonoNat.auth (dq1 • dq2) ⟨n⟩ : MonoNatUR) =
      Iris.MonoNat.auth dq1 ⟨n⟩ • Iris.MonoNat.auth dq2 ⟨n⟩ :=
  Iris.MonoNat.auth_dfrac_op dq1 dq2 ⟨n⟩

theorem monoNatUR_auth_op_valid (dq1 dq2 : DFrac) (n1 n2 : Nat) :
    ✓ ((Iris.MonoNat.auth dq1 ⟨n1⟩ : MonoNatUR) • Iris.MonoNat.auth dq2 ⟨n2⟩) ↔
      ✓ (dq1 • dq2) ∧ n1 = n2 := by
  rw [Iris.MonoNat.auth_dfrac_op_valid dq1 dq2 ⟨n1⟩ ⟨n2⟩]
  exact ⟨fun ⟨h, heq⟩ => ⟨h, by cases heq; rfl⟩,
         fun ⟨h, heq⟩ => ⟨h, by subst heq; rfl⟩⟩

theorem monoNatUR_both_valid (dq : DFrac) (n m : Nat) :
    ✓ ((Iris.MonoNat.auth dq ⟨n⟩ : MonoNatUR) • Iris.MonoNat.lb ⟨m⟩) ↔ ✓ dq ∧ m ≤ n :=
  Iris.MonoNat.both_dfrac_valid dq ⟨n⟩ ⟨m⟩

theorem monoNatUR_update {n n' : Nat} (h : n ≤ n') :
    (Iris.MonoNat.auth (.own 1) ⟨n⟩ : MonoNatUR) ~~> Iris.MonoNat.auth (.own 1) ⟨n'⟩ :=
  Iris.MonoNat.update ⟨n'⟩ h

theorem monoNatUR_persist (dq : DFrac) (n : Nat) :
    (Iris.MonoNat.auth dq ⟨n⟩ : MonoNatUR) ~~> Iris.MonoNat.auth .discard ⟨n⟩ :=
  Iris.MonoNat.auth_persist ⟨n⟩ dq

/-! ### 6e. Authoritative Additive Counter / Permit Pool (`AuthNatUR`) -/

/-- Authoritative additive `Nat` counter / permit pool camera (`Auth AdditiveNat`). -/
abbrev AuthNatUR : Type := LaterCreditUR

@[expose] def authNatAuth (n : Nat) : AuthNatUR := lcAuth n
@[expose] def authNatFrag (n : Nat) : AuthNatUR := lcFrag n

theorem authNat_valid_iff (m n : Nat) : ✓ (authNatAuth m • authNatFrag n) ↔ n ≤ m :=
  lcAuth_op_lcFrag_valid_iff m n

theorem authNat_add_update (m n : Nat) : authNatAuth m ~~> authNatAuth (m + n) • authNatFrag n :=
  lc_update_alloc m n

theorem authNat_sub_update (m n : Nat) : authNatAuth (m + n) • authNatFrag n ~~> authNatAuth m :=
  lc_update_consume m n

/-! ### 6f. Authoritative Disjoint Sets (`AuthSetUR`) -/

/-- Pointwise exclusive-token map representing a set of disjointly owned elements of `α`. -/
abbrev DisjSetFrag (α : Type) : Type := α → ExclTokUR

/-- View relation coupling an authoritative predicate `S : α → Prop` with disjointly owned
    singleton tokens `f : DisjSetFrag α`. -/
@[expose] def AuthSetViewRel (α : Type) : Iris.ViewRel (DiscreteVal (α → Prop)) (DisjSetFrag α) :=
  fun _ S f => ∀ x : α,
    match f x with
    | none => True
    | some (.excl _) => S.val x
    | some .invalid => False

private theorem optExcl_none_op (x : ExclTokUR) : (none : ExclTokUR) • x = x := by
  cases x <;> rfl

private theorem optExcl_op_none (x : ExclTokUR) : x • (none : ExclTokUR) = x := by
  cases x <;> rfl

private theorem optExcl_some_op_some (a b : Iris.Excl (DiscreteVal Unit)) :
    (some a : ExclTokUR) • some b = some .invalid := rfl

private theorem authSetViewRel_mono {α : Type} {S : α → Prop} {a b : DisjSetFrag α}
    (h : AuthSetViewRel α 0 ⟨S⟩ (a • b)) : AuthSetViewRel α 0 ⟨S⟩ a := by
  intro x
  have hx := h x
  change match a x • b x with
    | none => True | some (.excl _) => S x | some .invalid => False at hx
  cases ha : a x with
  | none => trivial
  | some ea =>
    cases hb : b x with
    | none => rw [ha, hb, optExcl_op_none] at hx; exact hx
    | some eb => rw [ha, hb, optExcl_some_op_some] at hx; exact False.elim hx

instance instIsViewRelAuthSet (α : Type) : Iris.IsViewRel (AuthSetViewRel α) :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha; subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Iris.OFE.Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      subst hbf_eq
      exact authSetViewRel_mono hrel)
    (rel_validN := fun _ _ f hrel x => by
      have hx := hrel x
      cases hf : f x with
      | none => trivial
      | some e =>
        cases e with
        | excl _ => trivial
        | invalid => simp [hf] at hx)
    (rel_unit := fun _ => ⟨⟨fun _ => False⟩, fun _ => trivial⟩)

instance instIsViewRelDiscreteAuthSet (α : Type) :
    Iris.IsViewRelDiscrete (AuthSetViewRel α) := ⟨fun _ _ _ h => h⟩

/-- Authoritative disjoint-set camera over `α`. -/
abbrev AuthSetUR (α : Type) : Type := Iris.View (AuthSetViewRel α)

/-- Singleton fragment at `k : α`. -/
@[expose] def disjSetSingleton {α : Type} [DecidableEq α] (k : α) : DisjSetFrag α :=
  fun x => if x = k then some (.excl ⟨()⟩) else none

@[expose] def authSetAuth {α : Type} (S : α → Prop) : AuthSetUR α := ●V (DiscreteVal.mk S)
@[expose] def authSetElem {α : Type} [DecidableEq α] (k : α) : AuthSetUR α :=
  ◯V (disjSetSingleton k)

theorem authSet_auth_valid {α : Type} (S : α → Prop) : ✓ authSetAuth S :=
  ORA.valid_iff_validN.mpr fun n =>
    (Iris.View.auth_one_validN_iff (R := AuthSetViewRel α) n ⟨S⟩).mpr (fun _ => trivial)

theorem authSet_elem_mem {α : Type} [DecidableEq α] {S : α → Prop} {k : α}
    (hv : ✓ (authSetAuth S • authSetElem k)) : S k := by
  have hr := (Iris.View.auth_one_op_frag_validN_iff (R := AuthSetViewRel α) (n := 0)).mp
    (hv.validN (n := 0))
  have hk := hr k
  simpa [disjSetSingleton] using hk

theorem authSet_elem_exclusive {α : Type} [DecidableEq α] (k : α) :
    ¬ ✓ (authSetElem k • authSetElem k) := by
  intro hv
  have hfrag : (authSetElem k • authSetElem k : AuthSetUR α) =
      (◯V (disjSetSingleton k • disjSetSingleton k) : AuthSetUR α) := rfl
  rw [hfrag] at hv
  obtain ⟨_, hr⟩ := (Iris.View.frag_validN_iff (R := AuthSetViewRel α) (n := 0)).mp
    (hv.validN (n := 0))
  have hk := hr k
  change match disjSetSingleton k k • disjSetSingleton k k with
    | none => True | some (.excl _) => _ | some .invalid => False at hk
  simp only [disjSetSingleton, ↓reduceIte, optExcl_some_op_some] at hk

theorem authSet_insert_update {α : Type} [DecidableEq α] {S : α → Prop} {k : α}
    (hfresh : ¬ S k) :
    authSetAuth S ~~> authSetAuth (fun x => S x ∨ x = k) • authSetElem k := by
  unfold authSetAuth authSetElem
  have h1 : (●V (DiscreteVal.mk S) : AuthSetUR α) =
      (●V (DiscreteVal.mk S) : AuthSetUR α) • (◯V (UORA.unit : DisjSetFrag α) : AuthSetUR α) :=
    (ORA.comm.trans (UORA.unit_left_id (α := AuthSetUR α))).symm
  rw [h1]
  refine Iris.View.auth_one_op_frag_update (R := AuthSetViewRel α) fun _ bf hrel x => ?_
  have hx := hrel x
  change match (none : ExclTokUR) • bf x with
    | none => True | some (.excl _) => S x | some .invalid => False at hx
  change match disjSetSingleton k x • bf x with
    | none => True | some (.excl _) => S x ∨ x = k | some .invalid => False
  rw [optExcl_none_op] at hx
  by_cases hxk : x = k
  · subst hxk
    simp only [disjSetSingleton, ↓reduceIte]
    cases hbf : bf x with
    | none => rw [optExcl_op_none]; exact Or.inr trivial
    | some e =>
      rw [hbf] at hx
      cases e with
      | excl _ => exact False.elim (hfresh hx)
      | invalid => exact False.elim hx
  · simp only [disjSetSingleton, hxk, ↓reduceIte, optExcl_none_op]
    cases hbf : bf x with
    | none => trivial
    | some e =>
      rw [hbf] at hx
      cases e with
      | excl _ => exact Or.inl hx
      | invalid => exact False.elim hx

theorem authSet_delete_update {α : Type} [DecidableEq α] (S : α → Prop) (k : α) :
    authSetAuth S • authSetElem k ~~> authSetAuth (fun x => S x ∧ x ≠ k) := by
  unfold authSetAuth authSetElem
  have h1 : (●V (DiscreteVal.mk (fun x => S x ∧ x ≠ k)) : AuthSetUR α) =
      (●V (DiscreteVal.mk (fun x => S x ∧ x ≠ k)) : AuthSetUR α) •
        (◯V (UORA.unit : DisjSetFrag α) : AuthSetUR α) :=
    (ORA.comm.trans (UORA.unit_left_id (α := AuthSetUR α))).symm
  rw [h1]
  refine Iris.View.auth_one_op_frag_update (R := AuthSetViewRel α) fun _ bf hrel x => ?_
  have hx := hrel x
  change match disjSetSingleton k x • bf x with
    | none => True | some (.excl _) => S x | some .invalid => False at hx
  change match (none : ExclTokUR) • bf x with
    | none => True | some (.excl _) => S x ∧ x ≠ k | some .invalid => False
  rw [optExcl_none_op]
  by_cases hxk : x = k
  · subst hxk
    simp only [disjSetSingleton, ↓reduceIte] at hx
    cases hbf : bf x with
    | none => trivial
    | some e => rw [hbf, optExcl_some_op_some] at hx; exact False.elim hx
  · simp only [disjSetSingleton, hxk, ↓reduceIte, optExcl_none_op] at hx
    cases hbf : bf x with
    | none => trivial
    | some e =>
      rw [hbf] at hx
      cases e with
      | excl _ => exact ⟨hx, hxk⟩
      | invalid => exact False.elim hx

end X86.Concurrent
