/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Linux.Effects
public import Arm64.Trusted.Process.MtSemantics
public import ProofLib.Core.WorldBase
public import Iris.Algebra.OFE
public import Iris.Algebra.CMRA
public import Iris.Algebra.DFrac
public import Iris.Algebra.Agree
public import Iris.Algebra.GenMap
public import Iris.Algebra.View
public import Iris.Algebra.Auth
public import Iris.Algebra.Updates
public import Iris.Algebra.Lib.ExclAuth
import ProofLib.Core.Effects.TheoryCore

/-!
# Iris Resource Algebras for Unified Multi-Threaded ARM64 (`ProofLib.Core.MtCameras`)

- **Layer / Role**: Internal engine algebra (`ProofLib:Proof`).
- **Purpose**: Provides the Iris cameras composed into the unified higher-order AArch64 functor
  bundle (`Arm64MtGF`):
  1. `AdditiveNat` & `LaterCreditUR` — authoritative later-credit algebra (`lcAuth`, `lcFrag`).
  2. `SpawnFrag` & `SpawnUR` — monotonic single-thread to multi-threaded spawn token camera.
  3. `OptOutFrag α` & `OptOutAuthUR α` — generic discardable authoritative channel camera.
  4. `MemBudgetFrag` & `MemBudgetUR` — additive memory-access byte budget with unbounded opt-out.
  5. `TraceChannelsUR` — 4-channel product over full effect trace, constant-time projection,
     logical external syscall trace, and memory-access byte budget.
  6. `SpecStateUR` — exclusive authoritative specification state for relational refinement.
  7. `SavedPropOF` — contractive functor for impredicative saved propositions.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep.MtIris

open Arm64 Arm64.Process AtomSep Iris Iris.OFE Iris.ORA Iris.UORA Iris.CMRA View

/-! ## 1. Additive `Nat` Camera & Later Credits (`AdditiveNat`, `LaterCreditUR`) -/

/-- Additive `Nat` camera (`op := +`, `unit := 0`, `core := 0`, always valid), backing
    authoritative later credits (`LaterCreditUR`). -/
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
  unit := ⟨0⟩, unit_valid := trivial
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
  · rintro ⟨⟨c, hc⟩, _⟩; have hval : m = n + c.val := congrArg AdditiveNat.val hc; omega
  · intro hle; exact ⟨⟨⟨m - n⟩, AdditiveNat.ext (by change m = n + (m - n); omega)⟩, trivial⟩

theorem lc_update_alloc (m n : Nat) : lcAuth m ~~> lcAuth (m + n) • lcFrag n := by
  unfold lcAuth lcFrag
  refine Iris.View.auth_one_alloc fun k bf h => ?_
  obtain ⟨⟨c, hinc⟩, _⟩ := AuthViewRel.iff_inc.mp h
  have heq : m = bf.val + c.val :=
    congrArg AdditiveNat.val (Iris.OFE.Discrete.discrete_0 (hinc.le (Nat.zero_le k)))
  refine AuthViewRel.of_inc ⟨⟨c, OFE.Dist.of_eq (AdditiveNat.ext ?_)⟩, trivial⟩
  change m + n = (n + bf.val) + c.val; omega

theorem lc_update_consume (m n : Nat) : lcAuth (m + n) • lcFrag n ~~> lcAuth m := by
  unfold lcAuth lcFrag
  refine Iris.View.auth_one_op_frag_dealloc fun k bf h => ?_
  obtain ⟨⟨c, hinc⟩, _⟩ := AuthViewRel.iff_inc.mp h
  have heq : m + n = n + bf.val + c.val :=
    congrArg AdditiveNat.val (Iris.OFE.Discrete.discrete_0 (hinc.le (Nat.zero_le k)))
  refine AuthViewRel.of_inc ⟨⟨c, OFE.Dist.of_eq (AdditiveNat.ext ?_)⟩, trivial⟩
  change m = bf.val + c.val; omega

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
    (fun x y h => by cases x <;> cases y <;> first | trivial | exact h | exact Iris.ORA.valid_op_left h | exact False.elim h)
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
  unit := .none, unit_valid := trivial, unit_left_id := by intro _; rfl, pcore_unit := rfl
}

@[simp] theorem unit_eq : (Iris.UORA.unit : SpawnFrag) = .none := rfl
@[simp] theorem op_st (dq1 dq2 : Iris.DFrac) : (SpawnFrag.st dq1) • (SpawnFrag.st dq2) = .st (dq1 • dq2) := rfl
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

/-! ## 3. Generic Discardable-Auth Camera (`OptOutFrag`, `OptOutAuthUR`) -/

/-- Fragment camera supporting exclusive active ownership or irreversible persistent opt-out. -/
inductive OptOutFrag (α : Type) where
  | none | active (a : α) | ignored | invalid

namespace OptOutFrag

instance {α : Type} : Inhabited (OptOutFrag α) := ⟨.none⟩
instance {α : Type} : Iris.COFE (OptOutFrag α) := Iris.COFE.ofDiscrete (OptOutFrag α)
instance {α : Type} : Iris.OFE.Discrete (OptOutFrag α) := ⟨fun h => h⟩
instance {α : Type} (x : OptOutFrag α) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

@[expose] def opVal {α : Type} : OptOutFrag α → OptOutFrag α → OptOutFrag α
  | .none, y => y
  | x, .none => x
  | .ignored, .ignored => .ignored
  | _, _ => .invalid

@[expose] def coreVal {α : Type} : OptOutFrag α → OptOutFrag α
  | .none | .active _ => .none
  | .ignored => .ignored
  | .invalid => .invalid

@[expose] def ValidProp {α : Type} : OptOutFrag α → Prop
  | .invalid => False
  | _ => True

instance {α : Type} : Iris.CMRA (OptOutFrag α) :=
  Iris.CMRA.ofDiscreteTotal coreVal opVal ValidProp
    (fun a b c => by cases a <;> cases b <;> cases c <;> rfl)
    (fun a b => by cases a <;> cases b <;> rfl)
    (fun x => by cases x <;> rfl)
    (fun x => by cases x <;> rfl)
    (fun x y h => by cases x <;> cases y <;> first | trivial | exact h)
    (fun x y => by
      cases x with
      | none => exact ⟨coreVal y, rfl⟩
      | active a => exact ⟨coreVal (opVal (.active a) y), rfl⟩
      | ignored => cases y <;> first | exact ⟨.none, rfl⟩ | exact ⟨.ignored, rfl⟩ | exact ⟨.invalid, rfl⟩
      | invalid => exact ⟨.invalid, by cases y <;> rfl⟩)

instance {α : Type} : Iris.ORA.Discrete (OptOutFrag α) where discrete_valid h := h

instance {α : Type} : Iris.UCMRA (OptOutFrag α) := Iris.UORA.ofUCMRAData {
  unit := .none, unit_valid := trivial, unit_left_id := by intro _; rfl, pcore_unit := rfl
}

@[simp] theorem unit_eq {α : Type} : (Iris.UORA.unit : OptOutFrag α) = .none := rfl
instance {α : Type} : Iris.ORA.CoreId (OptOutFrag.ignored (α := α)) := ⟨rfl⟩

end OptOutFrag

/-- View relation for `OptOutAuthUR α`: an active fragment agrees with the authoritative value,
    whereas `.none` and `.ignored` hold for any authoritative value. -/
@[expose] def OptOutViewRel (α : Type) : Iris.ViewRel (DiscreteVal α) (OptOutFrag α) :=
  fun _ a f => f = .none ∨ f = .ignored ∨ f = .active a.val

instance instIsViewRelOptOut {α : Type} [Nonempty α] : Iris.IsViewRel (OptOutViewRel α) :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha; subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Iris.OFE.Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      subst hbf_eq
      rcases hrel with h | h | h <;> cases b2 <;> cases bf <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | cases h
      exact Or.inr (Or.inr rfl))
    (rel_validN := fun _ _ _ hrel => by rcases hrel with rfl | rfl | rfl <;> trivial)
    (rel_unit := fun _ => ⟨⟨Classical.choice inferInstance⟩, Or.inl rfl⟩)

instance instIsViewRelDiscreteOptOut {α : Type} [Nonempty α] :
    Iris.IsViewRelDiscrete (OptOutViewRel α) := ⟨fun _ _ _ h => h⟩

/-- Authoritative camera with exclusive active ownership and persistent `.ignored` opt-out. -/
abbrev OptOutAuthUR (α : Type) := Iris.View (OptOutViewRel α)

@[expose] def optOutAuth {α : Type} (a : α) : OptOutAuthUR α := ●V (DiscreteVal.mk a)
@[expose] def optOutActive {α : Type} (a : α) : OptOutAuthUR α := ◯V (.active a)
@[expose] def optOutIgnored {α : Type} : OptOutAuthUR α := ◯V .ignored

theorem optOutAuth_valid {α : Type} [Nonempty α] (a : α) : ✓ optOutAuth a :=
  Iris.ORA.valid_iff_validN.mpr fun n =>
    (Iris.View.auth_one_validN_iff (R := OptOutViewRel α) n ⟨a⟩).mpr (Or.inl rfl)

instance optOutIgnored_coreId {α : Type} [Nonempty α] :
    Iris.ORA.CoreId (optOutIgnored (α := α)) := Iris.View.instCoreIdFrag

theorem optOutActive_ignored_invalid {α : Type} [Nonempty α] (a : α) :
    ¬ ✓ (optOutActive a • optOutIgnored) := by
  intro hv
  have ⟨_, hrel⟩ := (Iris.View.frag_validN_iff (R := OptOutViewRel α) (n := 0) (b := .invalid)).mp (hv.validN (n := 0))
  rcases hrel with h | h | h <;> cases h

theorem optOutActive_active_invalid {α : Type} [Nonempty α] (a b : α) :
    ¬ ✓ (optOutActive a • optOutActive b) := by
  intro hv
  have ⟨_, hrel⟩ := (Iris.View.frag_validN_iff (R := OptOutViewRel α) (n := 0) (b := .invalid)).mp (hv.validN (n := 0))
  rcases hrel with h | h | h <;> cases h

theorem optOutAuth_active_valid_iff {α : Type} [Nonempty α] (a b : α) :
    ✓ (optOutAuth a • optOutActive b) ↔ a = b := by
  constructor
  · intro hv
    have hrel := (Iris.View.auth_one_op_frag_validN_iff (R := OptOutViewRel α) (n := 0)).mp (hv.validN (n := 0))
    rcases hrel with h | h | h; cases h; cases h; exact (OptOutFrag.active.inj h).symm
  · rintro rfl
    exact Iris.ORA.valid_iff_validN.mpr fun n =>
      (Iris.View.auth_one_op_frag_validN_iff (R := OptOutViewRel α) (n := n)).mpr (Or.inr (Or.inr rfl))

theorem optOut_update_active {α : Type} [Nonempty α] (a a' : α) :
    optOutAuth a • optOutActive a ~~> optOutAuth a' • optOutActive a' := by
  unfold optOutAuth optOutActive
  refine Iris.View.auth_one_op_frag_update fun _ bf hrel => ?_
  cases bf with | none => exact Or.inr (Or.inr rfl) | _ => rcases hrel with h | h | h <;> cases h

theorem optOut_discard_update {α : Type} [Nonempty α] (a : α) :
    optOutActive a ~~> optOutIgnored := by
  unfold optOutActive optOutIgnored
  refine Iris.View.frag_update fun _ _ bf hrel => ?_
  cases bf with | none => exact Or.inr (Or.inl rfl) | _ => rcases hrel with h | h | h <;> cases h

theorem optOut_update_ignored {α : Type} [Nonempty α] (a a' : α) :
    optOutAuth a • optOutIgnored ~~> optOutAuth a' • optOutIgnored := by
  unfold optOutAuth optOutIgnored
  refine Iris.View.auth_one_op_frag_update fun _ bf hrel => ?_
  cases bf with | none | ignored => exact Or.inr (Or.inl rfl) | _ => rcases hrel with h | h | h <;> cases h

/-! ## 4. Memory-Access Budget Camera (`MemBudgetFrag`, `MemBudgetUR`) -/

/-- Fragment camera for additive memory-access byte credits with irreversible opt-out to
    persistent `.unbounded`. Positive credits live in `.credits k` (`k > 0`), while `0` normalizes
    to `.none` in `memBudgetCred` so full-budget discard is frame-preserving. -/
inductive MemBudgetFrag where
  | none | credits (k : Nat) | unbounded | invalid
  deriving DecidableEq, Repr

namespace MemBudgetFrag

instance : Inhabited MemBudgetFrag := ⟨.none⟩
instance : Iris.COFE MemBudgetFrag := Iris.COFE.ofDiscrete MemBudgetFrag
instance : Iris.OFE.Discrete MemBudgetFrag := ⟨fun h => h⟩
instance (x : MemBudgetFrag) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

@[expose] def opVal : MemBudgetFrag → MemBudgetFrag → MemBudgetFrag
  | .none, y => y
  | x, .none => x
  | .credits a, .credits b => if a = 0 ∨ b = 0 then .invalid else .credits (a + b)
  | .unbounded, .unbounded => .unbounded
  | _, _ => .invalid

@[expose] def coreVal : MemBudgetFrag → MemBudgetFrag
  | .none | .credits _ => .none
  | .unbounded => .unbounded
  | .invalid => .invalid

@[expose] def ValidProp : MemBudgetFrag → Prop
  | .none | .unbounded => True
  | .credits k => 0 < k
  | .invalid => False

instance : Iris.CMRA MemBudgetFrag :=
  Iris.CMRA.ofDiscreteTotal coreVal opVal ValidProp
    (fun a b c => by
      cases a with
      | none => rfl
      | invalid | unbounded =>
        cases b <;> cases c <;> try rfl
        rename_i n p; by_cases h : n = 0 ∨ p = 0 <;> simp [opVal, h]
      | credits m =>
        cases b with
        | none => rfl
        | invalid | unbounded => cases c <;> rfl
        | credits n =>
          cases c with
          | none | invalid | unbounded => by_cases h : m = 0 ∨ n = 0 <;> simp [opVal, h]
          | credits p =>
            dsimp only [opVal]
            by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> by_cases hp : p = 0 <;>
              simp [hm, hn, hp, Nat.add_assoc])
    (fun a b => by
      cases a <;> cases b <;> try rfl
      rename_i m n; dsimp only [opVal]
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn, Nat.add_comm])
    (fun x => by cases x <;> rfl)
    (fun x => by cases x <;> rfl)
    (fun x y h => by
      cases x with
      | none | unbounded => trivial
      | invalid => cases y <;> exact h
      | credits m =>
        cases y with
        | none => exact h
        | unbounded | invalid => exact False.elim h
        | credits n =>
          dsimp only [opVal] at h; split at h
          · exact False.elim h
          · rename_i hne; exact Nat.pos_of_ne_zero (fun h0 => hne (Or.inl h0)))
    (fun x y => by
      cases x with
      | none => exact ⟨coreVal y, rfl⟩
      | credits m => exact ⟨coreVal (opVal (.credits m) y), rfl⟩
      | unbounded => cases y <;> first | exact ⟨.none, rfl⟩ | exact ⟨.unbounded, rfl⟩ | exact ⟨.invalid, rfl⟩
      | invalid => exact ⟨.invalid, by cases y <;> rfl⟩)

instance : Iris.ORA.Discrete MemBudgetFrag where discrete_valid h := h

instance : Iris.UCMRA MemBudgetFrag := Iris.UORA.ofUCMRAData {
  unit := .none, unit_valid := trivial, unit_left_id := by intro _; rfl, pcore_unit := rfl
}

@[simp] theorem unit_eq : (Iris.UORA.unit : MemBudgetFrag) = .none := rfl
instance : Iris.ORA.CoreId MemBudgetFrag.unbounded := ⟨rfl⟩

end MemBudgetFrag

/-- View relation for `MemBudgetUR`: authoritative `(spent, rem)` bounds any held positive
    credit fragment `k ≤ rem`, while `.none` and `.unbounded` impose no bound. -/
@[expose] def MemBudgetViewRel : Iris.ViewRel (DiscreteVal (Nat × Nat)) MemBudgetFrag :=
  fun _ sr f =>
    match f with
    | .none | .unbounded => True
    | .credits k => 0 < k ∧ k ≤ sr.val.2
    | .invalid => False

instance instIsViewRelMemBudget : Iris.IsViewRel MemBudgetViewRel :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha; subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Iris.OFE.Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      subst hbf_eq
      cases b2 with
      | none | unbounded => trivial
      | invalid => cases bf <;> exact hrel
      | credits k =>
        cases bf with
        | none => exact hrel
        | unbounded | invalid => exact False.elim hrel
        | credits j =>
          change MemBudgetViewRel _ a1 (MemBudgetFrag.opVal (.credits k) (.credits j)) at hrel
          dsimp only [MemBudgetFrag.opVal] at hrel; split at hrel
          · exact False.elim hrel
          · rename_i hne; dsimp only [MemBudgetViewRel] at hrel
            exact ⟨Nat.pos_of_ne_zero (fun h0 => hne (Or.inl h0)), by omega⟩)
    (rel_validN := fun _ _ b hrel => by
      cases b with | credits _ => exact hrel.1 | invalid => exact hrel | _ => trivial)
    (rel_unit := fun _ => ⟨⟨(0, 0)⟩, trivial⟩)

instance instIsViewRelDiscreteMemBudget : Iris.IsViewRelDiscrete MemBudgetViewRel := ⟨fun _ _ _ h => h⟩

/-- Authoritative memory-access byte budget camera with unbounded opt-out. -/
abbrev MemBudgetUR := Iris.View MemBudgetViewRel

@[expose] def memBudgetAuth (spent rem : Nat) : MemBudgetUR := ●V (DiscreteVal.mk (spent, rem))
@[expose] def memBudgetCred (k : Nat) : MemBudgetUR := if k = 0 then ◯V .none else ◯V (.credits k)
@[expose] def memBudgetUnbounded : MemBudgetUR := ◯V .unbounded

@[simp] theorem memBudgetCred_zero : memBudgetCred 0 = Iris.UORA.unit := rfl

theorem memBudgetAuth_valid (spent rem : Nat) : ✓ memBudgetAuth spent rem :=
  Iris.ORA.valid_iff_validN.mpr fun n =>
    (Iris.View.auth_one_validN_iff (R := MemBudgetViewRel) n ⟨(spent, rem)⟩).mpr trivial

theorem memBudgetCred_op (a b : Nat) :
    memBudgetCred (a + b) = memBudgetCred a • memBudgetCred b := by
  unfold memBudgetCred
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha hb; rfl
  · subst ha; simp [hb]; rfl
  · subst hb; simp [ha]; rfl
  · have hab : a + b ≠ 0 := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    change (◯V (.credits (a + b)) : MemBudgetUR) = ◯V (MemBudgetFrag.opVal (.credits a) (.credits b))
    simp [MemBudgetFrag.opVal, ha, hb]

instance memBudgetUnbounded_coreId : Iris.ORA.CoreId memBudgetUnbounded := Iris.View.instCoreIdFrag

theorem memBudgetCred_unbounded_invalid {k : Nat} (hk : 0 < k) :
    ¬ ✓ (memBudgetCred k • memBudgetUnbounded) := by
  intro hv
  have hfrag : memBudgetCred k • memBudgetUnbounded = (◯V .invalid : MemBudgetUR) := by
    simp [memBudgetCred, memBudgetUnbounded, Nat.ne_of_gt hk]; rfl
  rw [hfrag] at hv
  have ⟨_, hrel⟩ := (Iris.View.frag_validN_iff (R := MemBudgetViewRel) (n := 0) (b := .invalid)).mp (hv.validN (n := 0))
  exact hrel

theorem memBudgetAuth_cred_valid_iff (spent rem k : Nat) :
    ✓ (memBudgetAuth spent rem • memBudgetCred k) ↔ k ≤ rem := by
  unfold memBudgetAuth memBudgetCred
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, Nat.zero_le, iff_true]; exact memBudgetAuth_valid spent rem
  · simp only [hk, ↓reduceIte]
    refine ⟨fun hv => ((Iris.View.auth_one_op_frag_validN_iff (R := MemBudgetViewRel) (n := 0)).mp (hv.validN (n := 0))).2,
      fun hle => Iris.ORA.valid_iff_validN.mpr fun n =>
        (Iris.View.auth_one_op_frag_validN_iff (R := MemBudgetViewRel) (n := n)).mpr ⟨Nat.pos_of_ne_zero hk, hle⟩⟩

theorem memBudget_spend_update (spent rem d : Nat) :
    memBudgetAuth spent (rem + d) • memBudgetCred d ~~>
      memBudgetAuth (spent + d) rem • memBudgetCred 0 := by
  unfold memBudgetAuth memBudgetCred
  by_cases hd : d = 0
  · subst hd; simp only [Nat.add_zero, ↓reduceIte]; exact Iris.Update.id
  · simp only [hd, ↓reduceIte]
    refine Iris.View.auth_one_op_frag_update fun _ bf hrel => ?_
    cases bf with
    | none => trivial
    | unbounded | invalid => exact False.elim hrel
    | credits j =>
      change MemBudgetViewRel _ ⟨(spent, rem + d)⟩ (MemBudgetFrag.opVal (.credits d) (.credits j)) at hrel
      dsimp only [MemBudgetFrag.opVal] at hrel; split at hrel
      · exact False.elim hrel
      · rename_i hne; dsimp only [MemBudgetViewRel] at hrel ⊢
        exact ⟨Nat.pos_of_ne_zero (fun h0 => hne (Or.inr h0)), by omega⟩

theorem memBudget_unbounded_step_update (spent rem d : Nat) :
    memBudgetAuth spent rem • memBudgetUnbounded ~~>
      memBudgetAuth (spent + d) rem • memBudgetUnbounded := by
  unfold memBudgetAuth memBudgetUnbounded
  refine Iris.View.auth_one_op_frag_update fun _ bf hrel => ?_
  cases bf <;> first | trivial | exact False.elim hrel

theorem memBudget_discard_full_update (spent rem : Nat) :
    memBudgetAuth spent rem • memBudgetCred rem ~~>
      memBudgetAuth spent 0 • memBudgetUnbounded := by
  unfold memBudgetAuth memBudgetCred memBudgetUnbounded
  by_cases hr : rem = 0
  · subst hr; simp only [↓reduceIte]
    refine Iris.View.auth_one_op_frag_update fun _ bf hrel => ?_
    cases bf with
    | none | unbounded => trivial
    | invalid => exact False.elim hrel
    | credits j => have : 0 < j ∧ j ≤ 0 := hrel; omega
  · simp only [hr, ↓reduceIte]
    refine Iris.View.auth_one_op_frag_update fun _ bf hrel => ?_
    cases bf with
    | none => trivial
    | unbounded | invalid => exact False.elim hrel
    | credits j =>
      change MemBudgetViewRel _ ⟨(spent, rem)⟩ (MemBudgetFrag.opVal (.credits rem) (.credits j)) at hrel
      dsimp only [MemBudgetFrag.opVal] at hrel; split at hrel
      · exact False.elim hrel
      · rename_i hne; dsimp only [MemBudgetViewRel] at hrel
        have hj : 0 < j := Nat.pos_of_ne_zero (fun h0 => hne (Or.inr h0)); omega

/-! ## 5. Orthogonal 4-Channel Effect Trace Camera (`TraceChannelsUR`) -/

/-- Product of the four orthogonal effect-trace channels:
    1. Full architectural `Effect` trace (`OptOutAuthUR (List Arm64.Effect)`),
    2. Constant-time projection `ctTrace?` (`OptOutAuthUR (Option (List Arm64.Effect))`, where
       `none` signals `.varTime`),
    3. Logical external `SyscallEvent` trace (`OptOutAuthUR (List Arm64.SyscallEvent)`),
    4. Memory-access byte budget (`MemBudgetUR`). -/
abbrev TraceChannelsUR :=
  OptOutAuthUR (List Arm64.Effect) ×
  OptOutAuthUR (Option (List Arm64.Effect)) ×
  OptOutAuthUR (List Arm64.SyscallEvent) ×
  MemBudgetUR

@[expose] def traceChannelsAuth (tr : List Arm64.Effect) (rem : Nat) : TraceChannelsUR :=
  (optOutAuth tr, optOutAuth (Arm64.ctTrace? tr),
   optOutAuth (Arm64.syscallTrace tr), memBudgetAuth (Arm64.memAccessBytes tr) rem)

@[expose] def injEffChan (x : OptOutAuthUR (List Arm64.Effect)) : TraceChannelsUR :=
  (x, Iris.UORA.unit, Iris.UORA.unit, Iris.UORA.unit)
@[expose] def injCtChan (x : OptOutAuthUR (Option (List Arm64.Effect))) : TraceChannelsUR :=
  (Iris.UORA.unit, x, Iris.UORA.unit, Iris.UORA.unit)
@[expose] def injSyscChan (x : OptOutAuthUR (List Arm64.SyscallEvent)) : TraceChannelsUR :=
  (Iris.UORA.unit, Iris.UORA.unit, x, Iris.UORA.unit)
@[expose] def injMemChan (x : MemBudgetUR) : TraceChannelsUR :=
  (Iris.UORA.unit, Iris.UORA.unit, Iris.UORA.unit, x)

@[expose] def projEffChan (x : TraceChannelsUR) : OptOutAuthUR (List Arm64.Effect) := x.1
@[expose] def projCtChan (x : TraceChannelsUR) : OptOutAuthUR (Option (List Arm64.Effect)) := x.2.1
@[expose] def projSyscChan (x : TraceChannelsUR) : OptOutAuthUR (List Arm64.SyscallEvent) := x.2.2.1
@[expose] def projMemChan (x : TraceChannelsUR) : MemBudgetUR := x.2.2.2

@[expose] def effChanOwn (tr : List Arm64.Effect) : TraceChannelsUR := injEffChan (optOutActive tr)
@[expose] def effChanIgnored : TraceChannelsUR := injEffChan optOutIgnored
@[expose] def ctChanOwn (ct : List Arm64.Effect) : TraceChannelsUR := injCtChan (optOutActive (some ct))
@[expose] def ctChanIgnored : TraceChannelsUR := injCtChan optOutIgnored
@[expose] def syscChanOwn (sy : List Arm64.SyscallEvent) : TraceChannelsUR := injSyscChan (optOutActive sy)
@[expose] def syscChanIgnored : TraceChannelsUR := injSyscChan optOutIgnored
@[expose] def memChanCred (k : Nat) : TraceChannelsUR := injMemChan (memBudgetCred k)
@[expose] def memChanUnbounded : TraceChannelsUR := injMemChan memBudgetUnbounded

@[simp] theorem memChanCred_zero : memChanCred 0 = Iris.UORA.unit := rfl

theorem memChanCred_op (a b : Nat) : memChanCred (a + b) = memChanCred a • memChanCred b :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (memBudgetCred_op a b)))

theorem injEffChan_op (x y : OptOutAuthUR (List Arm64.Effect)) : injEffChan (x • y) = injEffChan x • injEffChan y := rfl
theorem injCtChan_op (x y : OptOutAuthUR (Option (List Arm64.Effect))) : injCtChan (x • y) = injCtChan x • injCtChan y := rfl
theorem injSyscChan_op (x y : OptOutAuthUR (List Arm64.SyscallEvent)) : injSyscChan (x • y) = injSyscChan x • injSyscChan y := rfl
theorem injMemChan_op (x y : MemBudgetUR) : injMemChan (x • y) = injMemChan x • injMemChan y := rfl

instance effChanIgnored_coreId : Iris.ORA.CoreId effChanIgnored := ⟨rfl⟩
instance ctChanIgnored_coreId : Iris.ORA.CoreId ctChanIgnored := ⟨rfl⟩
instance syscChanIgnored_coreId : Iris.ORA.CoreId syscChanIgnored := ⟨rfl⟩
instance memChanUnbounded_coreId : Iris.ORA.CoreId memChanUnbounded := ⟨rfl⟩

theorem traceChannels_update_quad
    {a1 b1 : OptOutAuthUR (List Arm64.Effect)}
    {a2 b2 : OptOutAuthUR (Option (List Arm64.Effect))}
    {a3 b3 : OptOutAuthUR (List Arm64.SyscallEvent)}
    {a4 b4 : MemBudgetUR}
    (h1 : a1 ~~> b1) (h2 : a2 ~~> b2) (h3 : a3 ~~> b3) (h4 : a4 ~~> b4) :
    ((a1, a2, a3, a4) : TraceChannelsUR) ~~> (b1, b2, b3, b4) :=
  Iris.Update.prod (a1, a2, a3, a4) h1
    (Iris.Update.prod (a2, a3, a4) h2 (Iris.Update.prod (a3, a4) h3 h4))

theorem effChan_discard (tr : List Arm64.Effect) : effChanOwn tr ~~> effChanIgnored :=
  traceChannels_update_quad (optOut_discard_update tr) Iris.Update.id Iris.Update.id Iris.Update.id

theorem ctChan_discard (ct : List Arm64.Effect) : ctChanOwn ct ~~> ctChanIgnored :=
  traceChannels_update_quad Iris.Update.id (optOut_discard_update (some ct)) Iris.Update.id Iris.Update.id

theorem syscChan_discard (sy : List Arm64.SyscallEvent) : syscChanOwn sy ~~> syscChanIgnored :=
  traceChannels_update_quad Iris.Update.id Iris.Update.id (optOut_discard_update sy) Iris.Update.id

theorem memChan_discard_full (tr : List Arm64.Effect) (rem : Nat) :
    traceChannelsAuth tr rem • memChanCred rem ~~> traceChannelsAuth tr 0 • memChanUnbounded :=
  traceChannels_update_quad Iris.Update.id Iris.Update.id Iris.Update.id
    (memBudget_discard_full_update (Arm64.memAccessBytes tr) rem)

theorem traceChannelsAuth_effChanOwn_valid_iff (tr tr' : List Arm64.Effect) (rem : Nat) :
    ✓ (traceChannelsAuth tr rem • effChanOwn tr') ↔ tr = tr' :=
  ⟨fun hv => (optOutAuth_active_valid_iff tr tr').mp hv.1,
   fun h => ⟨(optOutAuth_active_valid_iff tr tr').mpr h, optOutAuth_valid _, optOutAuth_valid _, memBudgetAuth_valid _ _⟩⟩

theorem traceChannelsAuth_ctChanOwn_valid_iff (tr ct : List Arm64.Effect) (rem : Nat) :
    ✓ (traceChannelsAuth tr rem • ctChanOwn ct) ↔ Arm64.ctTrace? tr = some ct :=
  ⟨fun hv => (optOutAuth_active_valid_iff (Arm64.ctTrace? tr) (some ct)).mp hv.2.1,
   fun h => ⟨optOutAuth_valid _, (optOutAuth_active_valid_iff (Arm64.ctTrace? tr) (some ct)).mpr h,
     optOutAuth_valid _, memBudgetAuth_valid _ _⟩⟩

theorem traceChannelsAuth_syscChanOwn_valid_iff (tr : List Arm64.Effect)
    (sy : List Arm64.SyscallEvent) (rem : Nat) :
    ✓ (traceChannelsAuth tr rem • syscChanOwn sy) ↔ Arm64.syscallTrace tr = sy :=
  ⟨fun hv => (optOutAuth_active_valid_iff (Arm64.syscallTrace tr) sy).mp hv.2.2.1,
   fun h => ⟨optOutAuth_valid _, optOutAuth_valid _,
     (optOutAuth_active_valid_iff (Arm64.syscallTrace tr) sy).mpr h, memBudgetAuth_valid _ _⟩⟩

theorem traceChannelsAuth_memChanCred_valid_iff (tr : List Arm64.Effect) (rem k : Nat) :
    ✓ (traceChannelsAuth tr rem • memChanCred k) ↔ k ≤ rem :=
  ⟨fun hv => (memBudgetAuth_cred_valid_iff (Arm64.memAccessBytes tr) rem k).mp hv.2.2.2,
   fun h => ⟨optOutAuth_valid _, optOutAuth_valid _, optOutAuth_valid _,
     (memBudgetAuth_cred_valid_iff (Arm64.memAccessBytes tr) rem k).mpr h⟩⟩

/-- General orthogonal 4-channel step update: each channel independently advances in active or
    ignored/unbounded mode. -/
theorem traceChannels_step
    {tr delta : List Arm64.Effect} {rem rem' : Nat}
    {fEff fEff' : OptOutAuthUR (List Arm64.Effect)}
    {fCt fCt' : OptOutAuthUR (Option (List Arm64.Effect))}
    {fSysc fSysc' : OptOutAuthUR (List Arm64.SyscallEvent)}
    {fMem fMem' : MemBudgetUR}
    (hEff : optOutAuth tr • fEff ~~> optOutAuth (tr ++ delta) • fEff')
    (hCt : optOutAuth (Arm64.ctTrace? tr) • fCt ~~> optOutAuth (Arm64.ctTrace? (tr ++ delta)) • fCt')
    (hSysc : optOutAuth (Arm64.syscallTrace tr) • fSysc ~~>
      optOutAuth (Arm64.syscallTrace (tr ++ delta)) • fSysc')
    (hMem : memBudgetAuth (Arm64.memAccessBytes tr) rem • fMem ~~>
      memBudgetAuth (Arm64.memAccessBytes (tr ++ delta)) rem' • fMem') :
    traceChannelsAuth tr rem • (fEff, fCt, fSysc, fMem) ~~>
      traceChannelsAuth (tr ++ delta) rem' • (fEff', fCt', fSysc', fMem') :=
  traceChannels_update_quad hEff hCt hSysc hMem

theorem traceChannels_step_ct_active {tr delta ct ctDelta : List Arm64.Effect}
    (hct : Arm64.ctTrace? tr = some ct) (hd : Arm64.ctTrace? delta = some ctDelta) :
    optOutAuth (Arm64.ctTrace? tr) • optOutActive (some ct) ~~>
      optOutAuth (Arm64.ctTrace? (tr ++ delta)) • optOutActive (some (ct ++ ctDelta)) := by
  rw [AtomSep.Effects.ctTrace?_append_some hct hd, hct]
  exact optOut_update_active (some ct) (some (ct ++ ctDelta))

theorem traceChannels_step_sysc_active (tr delta : List Arm64.Effect) :
    optOutAuth (Arm64.syscallTrace tr) • optOutActive (Arm64.syscallTrace tr) ~~>
      optOutAuth (Arm64.syscallTrace (tr ++ delta)) •
        optOutActive (Arm64.syscallTrace tr ++ Arm64.syscallTrace delta) := by
  rw [AtomSep.Effects.syscallTrace_append]
  exact optOut_update_active (Arm64.syscallTrace tr) (Arm64.syscallTrace tr ++ Arm64.syscallTrace delta)

theorem traceChannels_step_mem_cred (tr delta : List Arm64.Effect) (rem : Nat) :
    memBudgetAuth (Arm64.memAccessBytes tr) (rem + Arm64.memAccessBytes delta) •
        memBudgetCred (Arm64.memAccessBytes delta) ~~>
      memBudgetAuth (Arm64.memAccessBytes (tr ++ delta)) rem • memBudgetCred 0 := by
  rw [AtomSep.Effects.memAccessBytes_append]
  exact memBudget_spend_update (Arm64.memAccessBytes tr) rem (Arm64.memAccessBytes delta)

theorem traceChannels_step_mem_unbounded (tr delta : List Arm64.Effect) (rem : Nat) :
    memBudgetAuth (Arm64.memAccessBytes tr) rem • memBudgetUnbounded ~~>
      memBudgetAuth (Arm64.memAccessBytes (tr ++ delta)) rem • memBudgetUnbounded := by
  rw [AtomSep.Effects.memAccessBytes_append]
  exact memBudget_unbounded_step_update (Arm64.memAccessBytes tr) rem (Arm64.memAccessBytes delta)

/-- Step all four trace channels simultaneously when every channel is active. -/
theorem traceChannels_step_eff {tr delta ct ctDelta : List Arm64.Effect} {rem : Nat}
    (hct : Arm64.ctTrace? tr = some ct) (hd : Arm64.ctTrace? delta = some ctDelta) :
    traceChannelsAuth tr (rem + Arm64.memAccessBytes delta) •
        (optOutActive tr, optOutActive (some ct), optOutActive (Arm64.syscallTrace tr),
          memBudgetCred (Arm64.memAccessBytes delta)) ~~>
      traceChannelsAuth (tr ++ delta) rem •
        (optOutActive (tr ++ delta), optOutActive (some (ct ++ ctDelta)),
          optOutActive (Arm64.syscallTrace tr ++ Arm64.syscallTrace delta), memBudgetCred 0) :=
  traceChannels_step (optOut_update_active tr (tr ++ delta))
    (traceChannels_step_ct_active hct hd) (traceChannels_step_sysc_active tr delta)
    (traceChannels_step_mem_cred tr delta rem)

/-- Step all four trace channels simultaneously when every channel has opted out. -/
theorem traceChannels_step_erased (tr delta : List Arm64.Effect) (rem : Nat) :
    traceChannelsAuth tr rem • (optOutIgnored, optOutIgnored, optOutIgnored, memBudgetUnbounded) ~~>
      traceChannelsAuth (tr ++ delta) rem • (optOutIgnored, optOutIgnored, optOutIgnored, memBudgetUnbounded) :=
  traceChannels_step (optOut_update_ignored tr (tr ++ delta))
    (optOut_update_ignored (Arm64.ctTrace? tr) (Arm64.ctTrace? (tr ++ delta)))
    (optOut_update_ignored (Arm64.syscallTrace tr) (Arm64.syscallTrace (tr ++ delta)))
    (traceChannels_step_mem_unbounded tr delta rem)

/-! ## 6. Specification-Program State Camera (`SpecStateUR`) -/

/-- Exclusive authoritative camera tracking `(specState, stepCount)` for relational simulation
    (`ElfRefines`). -/
abbrev SpecStateUR :=
  Iris.ExclAuth.ExclAuthUR (A := DiscreteVal (Arm64.Process.MtState × Nat))

@[expose] def specStateAuth (ms : Arm64.Process.MtState) (k : Nat) : SpecStateUR :=
  Iris.ExclAuth.auth ⟨(ms, k)⟩

@[expose] def specStateFrag (ms : Arm64.Process.MtState) (k : Nat) : SpecStateUR :=
  Iris.ExclAuth.frag ⟨(ms, k)⟩

theorem specState_valid (ms : Arm64.Process.MtState) (k : Nat) :
    ✓ (specStateAuth ms k • specStateFrag ms k) := Iris.ExclAuth.valid

theorem specState_agree {ms1 ms2 : Arm64.Process.MtState} {k1 k2 : Nat}
    (h : ✓ (specStateAuth ms1 k1 • specStateFrag ms2 k2)) : ms1 = ms2 ∧ k1 = k2 := by
  have hp := congrArg DiscreteVal.val (Iris.ExclAuth.agree h)
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

theorem specState_update (ms1 ms2 ms' : Arm64.Process.MtState) (k1 k2 k' : Nat) :
    specStateAuth ms1 k1 • specStateFrag ms2 k2 ~~> specStateAuth ms' k' • specStateFrag ms' k' :=
  Iris.ExclAuth.update

/-! ## 7. Impredicative Saved Propositions Functor (`SavedPropOF`) -/

/-- Contractive functor for impredicative saved propositions (`GenMap (Agree (Later IPre))`). -/
abbrev SavedPropOF : Iris.COFE.OFunctorPre :=
  Iris.GenMapOF (Iris.AgreeRF (Iris.LaterOF Iris.IdOF))

example : Iris.URFunctorContractive SavedPropOF := inferInstance

end AtomSep.MtIris
