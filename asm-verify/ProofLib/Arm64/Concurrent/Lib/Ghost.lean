/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtInvariants
public import Iris.Algebra.Excl
public import Iris.Algebra.Functions
public import Iris.Algebra.Lib.DFracAgree
public import Iris.Algebra.Lib.MonoNat
import Iris.BI.DerivedLaws

/-!
# Reusable Ghost-State & Resource-Algebra Combinators (`ProofLib.Arm64.Concurrent.Lib.Ghost`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Provides reusable Iris resource algebras and ghost-state assertions polymorphic
  over `{Extra : Nat → Iris.GFunctor}` via `MtGF` / `InConstG` / `ownInG`:
  1. **Extensible `Extra` builders**: `emptyExtra`, `consExtra`, and automatic `InConstG`
     projection instances (head/tail), plus `ownInG` 2-argument and fancy-update helpers.
  2. **Fraction helpers**: `Qp.half 1`, `Qp.quarter`, and `Qp.threeQuarters` composition and
     exclusivity lemmas for `Iris.DFrac`.
  3. **Exclusive tokens (`ExclUR α`, `ExclTokUR`)**: `exclOwn`, `exclTok` for lock-held and
     one-time claim tokens.
  4. **One-shot transitions (`OneShotUR α`)**: exclusive `pending` transitioning irreversibly
     to persistent, agreeing `shot` (computable, without `DecidableEq`).
  5. **Fractional & half-ownership ghost variables (`GhostVarUR α`)**: `ghostVar` and `ghostHalf`
     backed by `Iris.DFracAgree`, supporting split/combine, agreement, update, and freeze.
  6. **Authoritative monotone counters (`MonoNatUR`)**: `monoNatAuth` (with `DFrac`) and
     persistent `monoNatLb`, backed by `Iris.MonoNat`.
  7. **Authoritative additive counters / permit pools (`AuthNatUR`)**: `natAuth` and `natFrag`,
     reusing `AtomSep.MtIris.LaterCreditUR` (`Iris.Auth AdditiveNat`).
  8. **Authoritative disjoint sets (`AuthSetUR α`)**: `setAuth` and `setElem` with dynamic
     `insert`, `delete`, membership, and exclusivity (for ticket-lock tickets and similar protocols).

  Every predicate exports `Iris.BI.Timeless` (and `Iris.BI.Persistent` where duplicable) together
  with crisp `⊢`, `|==>`, and `|={E, E}=>` lemmas.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open Iris Iris.OFE Iris.ORA Iris.UORA Iris.BI Iris.View
open AtomSep.MtIris
open AtomSep (DiscreteVal)

/-! ## 1. Composable `Extra` Camera Bundles & `ownInG` Helpers -/

/-- Empty user-camera extension (every slot holds `Unit`). -/
@[expose, reducible] def emptyExtra : Nat → Iris.GFunctor :=
  fun _ => ⟨constOF Unit⟩

/-- Prepend a constant `UCMRA` camera `A` at slot `0` of a user-camera extension `rest`. -/
@[expose, reducible] def consExtra (A : Type) [Iris.UCMRA A] (rest : Nat → Iris.GFunctor) :
    Nat → Iris.GFunctor
  | 0 => ⟨constOF A⟩
  | n + 1 => rest n

instance (priority := high) instInConstGConsHead (A : Type) [Iris.UCMRA A]
    (rest : Nat → Iris.GFunctor) : InConstG (consExtra A rest) A where
  slot := 0
  eq := rfl

instance (priority := low) instInConstGConsTail (A B : Type) [Iris.UCMRA A] [Iris.UCMRA B]
    (rest : Nat → Iris.GFunctor) [h : InConstG rest B] :
    InConstG (consExtra A rest) B where
  slot := h.slot + 1
  eq := h.eq

section OwnInGHelpers

variable {Extra : Nat → Iris.GFunctor} {A : Type} [Iris.UCMRA A] [InConstG Extra A]

theorem ownInG_split (γ : GName) (a b : A) :
    ownInG (Extra := Extra) γ (a • b) ⊢ iprop(ownInG γ a ∗ ownInG γ b) := by
  rw [ownInG_op]

theorem ownInG_combine (γ : GName) (a b : A) :
    iprop(ownInG (Extra := Extra) γ a ∗ ownInG γ b) ⊢ ownInG γ (a • b) := by
  rw [ownInG_op]

theorem ownInG_valid_2 [Iris.ORA.Discrete A] (γ : GName) (a b : A) :
    iprop(ownInG (Extra := Extra) γ a ∗ ownInG γ b) ⊢ ⌜✓ (a • b)⌝ := by
  rw [← ownInG_op]
  exact ownInG_valid γ (a • b)

theorem ownInG_update_2 (γ : GName) {a1 a2 b : A} (hupd : a1 • a2 ~~> b) :
    iprop(ownInG (Extra := Extra) γ a1 ∗ ownInG γ a2) ⊢ |==> ownInG γ b := by
  rw [← ownInG_op]
  exact ownInG_update γ hupd

theorem ownInG_update_2_split (γ : GName) {a1 a2 b1 b2 : A} (hupd : a1 • a2 ~~> b1 • b2) :
    iprop(ownInG (Extra := Extra) γ a1 ∗ ownInG γ a2) ⊢
      |==> iprop(ownInG γ b1 ∗ ownInG γ b2) := by
  rw [← ownInG_op, ← ownInG_op]
  exact ownInG_update γ hupd

theorem ownInG_alloc_fupd (E : CoPset) {a : A} (hva : ✓ a) :
    (iprop(emp) : MtIPropFor Extra) ⊢ |={E, E}=> iprop(∃ γ : GName, ownInG (Extra := Extra) γ a) :=
  (ownInG_alloc hva).trans (bupd_fupd (E := E))

theorem ownInG_update_fupd (E : CoPset) (γ : GName) {a b : A} (hupd : a ~~> b) :
    ownInG (Extra := Extra) γ a ⊢ |={E, E}=> ownInG γ b :=
  (ownInG_update γ hupd).trans (bupd_fupd (E := E))

theorem ownInG_dup (γ : GName) (a : A) [CoreId a] :
    ownInG (Extra := Extra) γ a ⊢ iprop(ownInG γ a ∗ ownInG γ a) :=
  Iris.BI.persistent_sep_dup_mp

end OwnInGHelpers

private theorem option_some_update {A : Type} [Iris.CMRA A] {a b : A} (h : a ~~> b) :
    (some a : Option A) ~~> some b := by
  intro n mz hv
  cases mz with
  | none => exact h n none hv
  | some z =>
    cases z with
    | none => exact h n none hv
    | some c => exact h n (some c) hv

/-! ## 2. `DFrac` / `Qp` Fraction Arithmetic Helpers -/

theorem dfrac_half_op_half :
    (DFrac.own (Qp.half 1) • DFrac.own (Qp.half 1) : DFrac) = DFrac.own 1 := by
  change DFrac.own (Qp.half 1 + Qp.half 1) = DFrac.own 1
  rw [Qp.half_add_half]

theorem dfrac_quarter_op_threeQuarters :
    (DFrac.own Qp.quarter • DFrac.own Qp.threeQuarters : DFrac) = DFrac.own 1 := by
  change DFrac.own (Qp.quarter + Qp.threeQuarters) = DFrac.own 1
  congr 1
  apply Subtype.ext
  change (1 / 4 : Rat) + (3 / 4 : Rat) = 1
  grind

theorem dfrac_threeQuarters_op_invalid :
    ¬ ✓ (DFrac.own Qp.threeQuarters • DFrac.own Qp.threeQuarters : DFrac) := by
  intro hv
  have hle : (Qp.threeQuarters + Qp.threeQuarters).val ≤ 1 := hv
  change (3 / 4 : Rat) + (3 / 4 : Rat) ≤ 1 at hle
  grind

theorem dfrac_own_one_op_invalid (dq : DFrac) :
    ¬ ✓ (DFrac.own 1 • dq : DFrac) := fun hv =>
  DFrac.own_whole_exclusive.exclusive0_l dq hv.validN

theorem dfrac_three_halves_invalid :
    ¬ ✓ ((DFrac.own (Qp.half 1) • DFrac.own (Qp.half 1)) • DFrac.own (Qp.half 1) : DFrac) := by
  rw [dfrac_half_op_half]
  exact dfrac_own_one_op_invalid _

/-! ## 3. Exclusive Value & Lock Tokens (`ExclUR`, `ExclTokUR`) -/

/-- Unital exclusive camera over a discrete payload `α`. -/
abbrev ExclUR (α : Type) : Type := Option (Iris.Excl (DiscreteVal α))

/-- Unital exclusive unit-token camera (for lock-held and claim tokens). -/
abbrev ExclTokUR : Type := ExclUR Unit

/-- Exclusive ownership of a ghost value `a : α` at name `γ`. -/
def exclOwn {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (ExclUR α)]
    (γ : GName) (a : α) : MtIPropFor Extra :=
  ownInG (A := ExclUR α) γ (some (.excl ⟨a⟩))

/-- Exclusive unit token at name `γ`. -/
def exclTok {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (γ : GName) : MtIPropFor Extra :=
  exclOwn γ ()

section ExclLemmas

variable {Extra : Nat → Iris.GFunctor}

instance instTimelessExclOwn {α : Type} [InConstG Extra (ExclUR α)] (γ : GName) (a : α) :
    Timeless (exclOwn (Extra := Extra) γ a) := by
  unfold exclOwn; infer_instance

instance instTimelessExclTok [InConstG Extra ExclTokUR] (γ : GName) :
    Timeless (exclTok (Extra := Extra) γ) := by
  unfold exclTok; infer_instance

theorem exclOwn_alloc {α : Type} [InConstG Extra (ExclUR α)] (a : α) :
    (iprop(emp) : MtIPropFor Extra) ⊢ |==> iprop(∃ γ : GName, exclOwn (Extra := Extra) γ a) := by
  unfold exclOwn
  exact ownInG_alloc (A := ExclUR α) (a := some (.excl ⟨a⟩)) trivial

theorem exclOwn_alloc_fupd {α : Type} [InConstG Extra (ExclUR α)] (E : CoPset) (a : α) :
    (iprop(emp) : MtIPropFor Extra) ⊢ |={E, E}=> iprop(∃ γ : GName, exclOwn (Extra := Extra) γ a) :=
  (exclOwn_alloc a).trans (bupd_fupd (E := E))

theorem exclOwn_exclusive {α : Type} [InConstG Extra (ExclUR α)] (γ : GName) (a b : α) :
    iprop(exclOwn (Extra := Extra) γ a ∗ exclOwn γ b) ⊢ ⌜False⌝ := by
  unfold exclOwn
  exact (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => hv)

theorem exclOwn_update {α : Type} [InConstG Extra (ExclUR α)] (γ : GName) (a b : α) :
    exclOwn (Extra := Extra) γ a ⊢ |==> exclOwn γ b := by
  unfold exclOwn
  refine ownInG_update γ (option_some_update ?_)
  exact Update.exclusive (x := Iris.Excl.excl (DiscreteVal.mk a)) trivial

theorem exclTok_alloc [InConstG Extra ExclTokUR] :
    (iprop(emp) : MtIPropFor Extra) ⊢ |==> iprop(∃ γ : GName, exclTok (Extra := Extra) γ) :=
  exclOwn_alloc ()

theorem exclTok_alloc_fupd [InConstG Extra ExclTokUR] (E : CoPset) :
    (iprop(emp) : MtIPropFor Extra) ⊢ |={E, E}=> iprop(∃ γ : GName, exclTok (Extra := Extra) γ) :=
  exclOwn_alloc_fupd E ()

theorem exclTok_exclusive [InConstG Extra ExclTokUR] (γ : GName) :
    iprop(exclTok (Extra := Extra) γ ∗ exclTok γ) ⊢ ⌜False⌝ :=
  exclOwn_exclusive γ () ()

end ExclLemmas

/-! ## 4. One-Shot State-Transition Camera (`OneShotUR`, `pending`, `shot`) -/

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

/-- Exclusive token witnessing that one-shot ghost cell `γ` has not yet been resolved. -/
def pending {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (OneShotUR α)]
    (γ : GName) : MtIPropFor Extra :=
  ownInG (A := OneShotUR α) γ .pending

/-- Persistent token witnessing that one-shot ghost cell `γ` was resolved to `a`. -/
def shot {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (OneShotUR α)]
    (γ : GName) (a : α) : MtIPropFor Extra :=
  ownInG (A := OneShotUR α) γ (.shot (Iris.toAgree ⟨a⟩))

section OneShotLemmas

variable {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (OneShotUR α)]

instance instTimelessPending (γ : GName) : Timeless (pending (Extra := Extra) (α := α) γ) := by
  unfold pending; infer_instance

instance instTimelessShot (γ : GName) (a : α) : Timeless (shot (Extra := Extra) γ a) := by
  unfold shot; infer_instance

instance instPersistentShot (γ : GName) (a : α) : Persistent (shot (Extra := Extra) γ a) := by
  unfold shot; infer_instance

theorem pending_alloc :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, pending (Extra := Extra) (α := α) γ) := by
  unfold pending
  exact ownInG_alloc (A := OneShotUR α) (a := .pending) trivial

theorem pending_alloc_fupd (E : CoPset) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, pending (Extra := Extra) (α := α) γ) :=
  pending_alloc.trans (bupd_fupd (E := E))

theorem shot_alloc (a : α) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, shot (Extra := Extra) γ a) := by
  unfold shot
  exact ownInG_alloc (A := OneShotUR α) (a := .shot (Iris.toAgree ⟨a⟩)) Agree.toAgree_valid

theorem pending_exclusive (γ : GName) :
    iprop(pending (Extra := Extra) (α := α) γ ∗ pending (α := α) γ) ⊢ ⌜False⌝ := by
  unfold pending
  exact (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => hv)

theorem pending_shot_false (γ : GName) (a : α) :
    iprop(pending (Extra := Extra) (α := α) γ ∗ shot γ a) ⊢ ⌜False⌝ := by
  unfold pending shot
  exact (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => hv)

theorem shot_agree (γ : GName) (a b : α) :
    iprop(shot (Extra := Extra) γ a ∗ shot γ b) ⊢ ⌜a = b⌝ := by
  unfold shot
  refine (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => ?_)
  have h : (⟨a⟩ : DiscreteVal α) = ⟨b⟩ := Iris.toAgree_op_valid_iff_eq.mp hv
  exact congrArg DiscreteVal.val h

theorem pending_shoot (γ : GName) (a : α) :
    pending (Extra := Extra) (α := α) γ ⊢ |==> shot γ a := by
  unfold pending shot
  exact ownInG_update γ (OneShotUR.shoot_update a)

theorem pending_shoot_fupd (E : CoPset) (γ : GName) (a : α) :
    pending (Extra := Extra) (α := α) γ ⊢ |={E, E}=> shot γ a :=
  (pending_shoot γ a).trans (bupd_fupd (E := E))

end OneShotLemmas

/-! ## 5. Fractional & Half-Ownership Ghost Variables (`GhostVarUR`, `ghostVar`, `ghostHalf`) -/

/-- Unital discardable-fractional agreement camera over a discrete type `α`. -/
abbrev GhostVarUR (α : Type) : Type := Option (Iris.DFracAgree.DFracAgreeR (DiscreteVal α))

/-- Fractional ghost variable ownership `γ ↪{dq} a`. -/
def ghostVar {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (GhostVarUR α)]
    (γ : GName) (dq : DFrac) (a : α) : MtIPropFor Extra :=
  ownInG (A := GhostVarUR α) γ (some (Iris.DFracAgree.mk dq ⟨a⟩))

/-- Half-ownership ghost variable `γ ↪{1/2} a` (classic split between invariant and owner). -/
abbrev ghostHalf {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (GhostVarUR α)]
    (γ : GName) (a : α) : MtIPropFor Extra :=
  ghostVar γ (.own (Qp.half 1)) a

section GhostVarLemmas

variable {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (GhostVarUR α)]

instance instTimelessGhostVar (γ : GName) (dq : DFrac) (a : α) :
    Timeless (ghostVar (Extra := Extra) γ dq a) := by
  unfold ghostVar; infer_instance

instance instPersistentGhostVarDiscard (γ : GName) (a : α) :
    Persistent (ghostVar (Extra := Extra) γ .discard a) := by
  unfold ghostVar; infer_instance

theorem ghostVar_op (γ : GName) (dq1 dq2 : DFrac) (a : α) :
    ghostVar (Extra := Extra) γ (dq1 • dq2) a = iprop(ghostVar γ dq1 a ∗ ghostVar γ dq2 a) := by
  unfold ghostVar
  rw [← ownInG_op]
  exact congrArg (ownInG γ) (congrArg some (DFracAgree.mk_op (d₁ := dq1) (d₂ := dq2) (a := DiscreteVal.mk a)))

theorem ghostVar_split (γ : GName) (dq1 dq2 : DFrac) (a : α) :
    ghostVar (Extra := Extra) γ (dq1 • dq2) a ⊢ iprop(ghostVar γ dq1 a ∗ ghostVar γ dq2 a) := by
  rw [ghostVar_op]

theorem ghostVar_combine (γ : GName) (dq1 dq2 : DFrac) (a : α) :
    iprop(ghostVar (Extra := Extra) γ dq1 a ∗ ghostVar γ dq2 a) ⊢ ghostVar γ (dq1 • dq2) a := by
  rw [ghostVar_op]

theorem ghostVar_alloc (a : α) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, ghostVar (Extra := Extra) γ (.own 1) a) := by
  unfold ghostVar
  exact ownInG_alloc (A := GhostVarUR α) (DFracAgree.mk_valid.mpr DFrac.valid_own_one)

theorem ghostVar_alloc_fupd (E : CoPset) (a : α) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, ghostVar (Extra := Extra) γ (.own 1) a) :=
  (ghostVar_alloc a).trans (bupd_fupd (E := E))

theorem ghostVar_valid_2 (γ : GName) (dq1 dq2 : DFrac) (a1 a2 : α) :
    iprop(ghostVar (Extra := Extra) γ dq1 a1 ∗ ghostVar γ dq2 a2) ⊢
      ⌜✓ (dq1 • dq2) ∧ a1 = a2⌝ := by
  unfold ghostVar
  refine (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => ?_)
  have ⟨hd, heq⟩ := DFracAgree.op_valid.mp hv
  exact ⟨hd, congrArg DiscreteVal.val heq⟩

theorem ghostVar_agree (γ : GName) (dq1 dq2 : DFrac) (a1 a2 : α) :
    iprop(ghostVar (Extra := Extra) γ dq1 a1 ∗ ghostVar γ dq2 a2) ⊢ ⌜a1 = a2⌝ :=
  (ghostVar_valid_2 γ dq1 dq2 a1 a2).trans (pure_mono And.right)

theorem ghostVar_full_exclusive (γ : GName) (dq : DFrac) (a1 a2 : α) :
    iprop(ghostVar (Extra := Extra) γ (.own 1) a1 ∗ ghostVar γ dq a2) ⊢ ⌜False⌝ :=
  (ghostVar_valid_2 γ (.own 1) dq a1 a2).trans (pure_mono fun h => dfrac_own_one_op_invalid dq h.1)

theorem ghostVar_update (γ : GName) (a b : α) :
    ghostVar (Extra := Extra) γ (.own 1) a ⊢ |==> ghostVar γ (.own 1) b := by
  unfold ghostVar
  refine ownInG_update γ (option_some_update ?_)
  exact Update.exclusive (DFracAgree.mk_valid.mpr DFrac.valid_own_one)

theorem ghostVar_update_2 (γ : GName) {dq1 dq2 : DFrac} (hd : dq1 • dq2 = .own 1) (a1 a2 b : α) :
    iprop(ghostVar (Extra := Extra) γ dq1 a1 ∗ ghostVar γ dq2 a2) ⊢
      |==> iprop(ghostVar γ dq1 b ∗ ghostVar γ dq2 b) := by
  unfold ghostVar
  exact ownInG_update_2_split γ (option_some_update (DFracAgree.update₂ hd))

theorem ghostVar_persist (γ : GName) (dq : DFrac) (a : α) :
    ghostVar (Extra := Extra) γ dq a ⊢ |==> ghostVar γ .discard a := by
  unfold ghostVar
  exact ownInG_update γ (option_some_update DFracAgree.persist)

theorem ghostHalf_split (γ : GName) (a : α) :
    ghostVar (Extra := Extra) γ (.own 1) a ⊢ iprop(ghostHalf γ a ∗ ghostHalf γ a) := by
  rw [← dfrac_half_op_half]
  exact ghostVar_split γ _ _ a

theorem ghostHalf_combine (γ : GName) (a : α) :
    iprop(ghostHalf (Extra := Extra) γ a ∗ ghostHalf γ a) ⊢ ghostVar γ (.own 1) a := by
  rw [← dfrac_half_op_half]
  exact ghostVar_combine γ _ _ a

theorem ghostHalf_alloc (a : α) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, ghostHalf (Extra := Extra) γ a ∗ ghostHalf γ a) :=
  (ghostVar_alloc a).trans (BIUpdate.mono (exists_mono fun γ => ghostHalf_split γ a))

theorem ghostHalf_alloc_fupd (E : CoPset) (a : α) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, ghostHalf (Extra := Extra) γ a ∗ ghostHalf γ a) :=
  (ghostHalf_alloc a).trans (bupd_fupd (E := E))

theorem ghostHalf_agree (γ : GName) (a1 a2 : α) :
    iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostHalf γ a2) ⊢ ⌜a1 = a2⌝ :=
  ghostVar_agree γ _ _ a1 a2

theorem ghostHalf_update (γ : GName) (a1 a2 b : α) :
    iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostHalf γ a2) ⊢
      |==> iprop(ghostHalf γ b ∗ ghostHalf γ b) :=
  ghostVar_update_2 γ dfrac_half_op_half a1 a2 b

theorem ghostHalf_update_fupd (E : CoPset) (γ : GName) (a1 a2 b : α) :
    iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostHalf γ a2) ⊢
      |={E, E}=> iprop(ghostHalf γ b ∗ ghostHalf γ b) :=
  (ghostHalf_update γ a1 a2 b).trans (bupd_fupd (E := E))

theorem ghostHalf_three_false (γ : GName) (a1 a2 a3 : α) :
    iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostHalf γ a2 ∗ ghostHalf γ a3) ⊢ ⌜False⌝ := by
  refine sep_assoc.mpr.trans ?_
  refine (and_intro (sep_elim_left.trans (ghostHalf_agree γ a1 a2)) .rfl).trans ?_
  refine pure_elim_left fun h12 => ?_
  subst h12
  exact (sep_mono (ghostHalf_combine γ a1) .rfl).trans (ghostVar_full_exclusive γ _ a1 a3)

end GhostVarLemmas

/-! ## 6. Authoritative Monotone Counter (`MonoNatUR`, `monoNatAuth`, `monoNatLb`) -/

/-- Authoritative monotone natural-number camera (re-exporting `Iris.MonoNat`). -/
abbrev MonoNatUR : Type := Iris.MonoNat

/-- Authoritative monotone counter ownership `●MN{dq} n`. -/
def monoNatAuth {Extra : Nat → Iris.GFunctor} [InConstG Extra MonoNatUR]
    (γ : GName) (dq : DFrac) (n : Nat) : MtIPropFor Extra :=
  ownInG (A := MonoNatUR) γ (Iris.MonoNat.auth dq (MaxNat.ofNat n))

/-- Persistent monotone lower-bound witness `◯MN n`. -/
def monoNatLb {Extra : Nat → Iris.GFunctor} [InConstG Extra MonoNatUR]
    (γ : GName) (n : Nat) : MtIPropFor Extra :=
  ownInG (A := MonoNatUR) γ (Iris.MonoNat.lb (MaxNat.ofNat n))

section MonoNatLemmas

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra MonoNatUR]

instance instTimelessMonoNatAuth (γ : GName) (dq : DFrac) (n : Nat) :
    Timeless (monoNatAuth (Extra := Extra) γ dq n) := by
  unfold monoNatAuth; infer_instance

instance instTimelessMonoNatLb (γ : GName) (n : Nat) :
    Timeless (monoNatLb (Extra := Extra) γ n) := by
  unfold monoNatLb; infer_instance

instance instPersistentMonoNatLb (γ : GName) (n : Nat) :
    Persistent (monoNatLb (Extra := Extra) γ n) := by
  unfold monoNatLb; infer_instance

instance instPersistentMonoNatAuthDiscard (γ : GName) (n : Nat) :
    Persistent (monoNatAuth (Extra := Extra) γ .discard n) := by
  unfold monoNatAuth; infer_instance

theorem monoNat_alloc (n : Nat) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, monoNatAuth (Extra := Extra) γ (.own 1) n) := by
  unfold monoNatAuth
  exact ownInG_alloc (A := MonoNatUR) (Iris.MonoNat.auth_valid (MaxNat.ofNat n))

theorem monoNat_alloc_fupd (E : CoPset) (n : Nat) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, monoNatAuth (Extra := Extra) γ (.own 1) n) :=
  (monoNat_alloc n).trans (bupd_fupd (E := E))

theorem monoNat_auth_op (γ : GName) (dq1 dq2 : DFrac) (n : Nat) :
    monoNatAuth (Extra := Extra) γ (dq1 • dq2) n =
      iprop(monoNatAuth γ dq1 n ∗ monoNatAuth γ dq2 n) := by
  unfold monoNatAuth
  rw [Iris.MonoNat.auth_dfrac_op, ownInG_op]

theorem monoNat_auth_split (γ : GName) {dq dq1 dq2 : DFrac} (h : dq1 • dq2 = dq) (n : Nat) :
    monoNatAuth (Extra := Extra) γ dq n ⊢ iprop(monoNatAuth γ dq1 n ∗ monoNatAuth γ dq2 n) := by
  rw [← h, monoNat_auth_op]

theorem monoNat_auth_combine (γ : GName) {dq dq1 dq2 : DFrac} (h : dq1 • dq2 = dq) (n : Nat) :
    iprop(monoNatAuth (Extra := Extra) γ dq1 n ∗ monoNatAuth γ dq2 n) ⊢ monoNatAuth γ dq n := by
  rw [← h, monoNat_auth_op]

theorem monoNat_auth_valid_2 (γ : GName) (dq1 dq2 : DFrac) (n1 n2 : Nat) :
    iprop(monoNatAuth (Extra := Extra) γ dq1 n1 ∗ monoNatAuth γ dq2 n2) ⊢
      ⌜✓ (dq1 • dq2) ∧ n1 = n2⌝ := by
  unfold monoNatAuth
  refine (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => ?_)
  have ⟨hd, heq⟩ := (Iris.MonoNat.auth_dfrac_op_valid dq1 dq2 _ _).mp hv
  exact ⟨hd, congrArg MaxNat.toNat heq⟩

theorem monoNat_auth_agree (γ : GName) (dq1 dq2 : DFrac) (n1 n2 : Nat) :
    iprop(monoNatAuth (Extra := Extra) γ dq1 n1 ∗ monoNatAuth γ dq2 n2) ⊢ ⌜n1 = n2⌝ :=
  (monoNat_auth_valid_2 γ dq1 dq2 n1 n2).trans (pure_mono And.right)

theorem monoNat_auth_exclusive (γ : GName) (n1 n2 : Nat) :
    iprop(monoNatAuth (Extra := Extra) γ (.own 1) n1 ∗ monoNatAuth γ (.own 1) n2) ⊢ ⌜False⌝ :=
  (monoNat_auth_valid_2 γ _ _ n1 n2).trans (pure_mono fun h => dfrac_own_one_op_invalid _ h.1)

theorem monoNat_lb_get (γ : GName) (dq : DFrac) (n : Nat) :
    monoNatAuth (Extra := Extra) γ dq n ⊢ iprop(monoNatAuth γ dq n ∗ monoNatLb γ n) := by
  unfold monoNatAuth monoNatLb
  rw [← ownInG_op, ← Iris.MonoNat.auth_lb_op]

theorem monoNat_lb_le (γ : GName) {m n : Nat} (h : m ≤ n) :
    monoNatLb (Extra := Extra) γ n ⊢ monoNatLb γ m := by
  unfold monoNatLb
  rw [Iris.MonoNat.lb_op_le_l (MaxNat.ofNat n) (MaxNat.ofNat m) h, ownInG_op]
  exact sep_elim_left

theorem monoNat_lb_valid (γ : GName) (dq : DFrac) (n m : Nat) :
    iprop(monoNatAuth (Extra := Extra) γ dq n ∗ monoNatLb γ m) ⊢ ⌜m ≤ n⌝ := by
  unfold monoNatAuth monoNatLb
  refine (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => ?_)
  exact ((Iris.MonoNat.both_dfrac_valid dq _ _).mp hv).2

theorem monoNat_update (γ : GName) {n n' : Nat} (h : n ≤ n') :
    monoNatAuth (Extra := Extra) γ (.own 1) n ⊢ |==> monoNatAuth γ (.own 1) n' := by
  unfold monoNatAuth
  exact ownInG_update γ (Iris.MonoNat.update (MaxNat.ofNat n') h)

theorem monoNat_update_2 (γ : GName) {dq1 dq2 : DFrac} (hd : dq1 • dq2 = .own 1)
    {n n' : Nat} (h : n ≤ n') :
    iprop(monoNatAuth (Extra := Extra) γ dq1 n ∗ monoNatAuth γ dq2 n) ⊢
      |==> iprop(monoNatAuth γ dq1 n' ∗ monoNatAuth γ dq2 n') :=
  (monoNat_auth_combine γ hd n).trans
    ((monoNat_update γ h).trans (BIUpdate.mono (monoNat_auth_split γ hd n')))

theorem monoNat_persist (γ : GName) (dq : DFrac) (n : Nat) :
    monoNatAuth (Extra := Extra) γ dq n ⊢ |==> monoNatAuth γ .discard n := by
  unfold monoNatAuth
  exact ownInG_update γ (Iris.MonoNat.auth_persist (MaxNat.ofNat n) dq)

end MonoNatLemmas

/-! ## 7. Authoritative Additive Counter / Permit Pool (`AuthNatUR`, `natAuth`, `natFrag`) -/

/-- Authoritative additive `Nat` camera (`Iris.Auth AdditiveNat`), reusing `MtCameras.LaterCreditUR`. -/
abbrev AuthNatUR : Type := LaterCreditUR

/-- Authoritative total `n` of an additive ghost counter / permit pool. -/
def natAuth {Extra : Nat → Iris.GFunctor} [InConstG Extra AuthNatUR]
    (γ : GName) (n : Nat) : MtIPropFor Extra :=
  ownInG (A := AuthNatUR) γ (lcAuth n)

/-- Additive fragment `k` of a ghost counter / permit pool. -/
def natFrag {Extra : Nat → Iris.GFunctor} [InConstG Extra AuthNatUR]
    (γ : GName) (k : Nat) : MtIPropFor Extra :=
  ownInG (A := AuthNatUR) γ (lcFrag k)

section AuthNatLemmas

variable {Extra : Nat → Iris.GFunctor} [InConstG Extra AuthNatUR]

instance instTimelessNatAuth (γ : GName) (n : Nat) :
    Timeless (natAuth (Extra := Extra) γ n) := by
  unfold natAuth; infer_instance

instance instTimelessNatFrag (γ : GName) (k : Nat) :
    Timeless (natFrag (Extra := Extra) γ k) := by
  unfold natFrag; infer_instance

theorem natFrag_zero (γ : GName) :
    natFrag (Extra := Extra) γ 0 = (iprop(emp) : MtIPropFor Extra) := by
  unfold natFrag
  rw [lcFrag_zero, ownInG_unit]

theorem natFrag_op (γ : GName) (a b : Nat) :
    natFrag (Extra := Extra) γ (a + b) = iprop(natFrag γ a ∗ natFrag γ b) := by
  unfold natFrag
  rw [lcFrag_op, ownInG_op]

theorem natFrag_split (γ : GName) (a b : Nat) :
    natFrag (Extra := Extra) γ (a + b) ⊢ iprop(natFrag γ a ∗ natFrag γ b) := by
  rw [natFrag_op]

theorem natFrag_combine (γ : GName) (a b : Nat) :
    iprop(natFrag (Extra := Extra) γ a ∗ natFrag γ b) ⊢ natFrag γ (a + b) := by
  rw [natFrag_op]

theorem natAuth_alloc (n : Nat) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, natAuth (Extra := Extra) γ n ∗ natFrag γ n) := by
  have hv : ✓ (lcAuth n • lcFrag n) := (lcAuth_op_lcFrag_valid_iff n n).mpr (Nat.le_refl n)
  refine (ownInG_alloc (A := AuthNatUR) hv).trans (BIUpdate.mono (exists_mono fun γ => ?_))
  unfold natAuth natFrag
  rw [ownInG_op]

theorem natAuth_frag_le (γ : GName) (n k : Nat) :
    iprop(natAuth (Extra := Extra) γ n ∗ natFrag γ k) ⊢ ⌜k ≤ n⌝ := by
  unfold natAuth natFrag
  exact (ownInG_valid_2 γ _ _).trans (pure_mono (lcAuth_op_lcFrag_valid_iff n k).mp)

theorem natAuth_add (γ : GName) (n k : Nat) :
    natAuth (Extra := Extra) γ n ⊢ |==> iprop(natAuth γ (n + k) ∗ natFrag γ k) := by
  unfold natAuth natFrag
  rw [← ownInG_op]
  exact ownInG_update γ (lc_update_alloc n k)

theorem natAuth_sub (γ : GName) (n k : Nat) :
    iprop(natAuth (Extra := Extra) γ (n + k) ∗ natFrag γ k) ⊢ |==> natAuth γ n := by
  unfold natAuth natFrag
  exact ownInG_update_2 γ (lc_update_consume n k)

end AuthNatLemmas

/-! ## 8. Authoritative Disjoint Sets (`AuthSetUR`, `setAuth`, `setElem`) -/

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

/-- Authoritative ownership of the set `S : α → Prop`. -/
def setAuth {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (AuthSetUR α)]
    (γ : GName) (S : α → Prop) : MtIPropFor Extra :=
  ownInG (A := AuthSetUR α) γ (●V (DiscreteVal.mk S))

/-- Exclusive ownership of a single element `k : α` inside `setAuth γ S`. -/
def setElem {Extra : Nat → Iris.GFunctor} {α : Type} [DecidableEq α]
    [InConstG Extra (AuthSetUR α)] (γ : GName) (k : α) : MtIPropFor Extra :=
  ownInG (A := AuthSetUR α) γ (◯V (disjSetSingleton k))

section AuthSetLemmas

variable {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (AuthSetUR α)]

instance instTimelessSetAuth (γ : GName) (S : α → Prop) :
    Timeless (setAuth (Extra := Extra) γ S) := by
  unfold setAuth; infer_instance

instance instTimelessSetElem [DecidableEq α] (γ : GName) (k : α) :
    Timeless (setElem (Extra := Extra) γ k) := by
  unfold setElem; infer_instance

theorem setAuth_congr (γ : GName) {S1 S2 : α → Prop} (h : ∀ x, S1 x ↔ S2 x) :
    setAuth (Extra := Extra) γ S1 = setAuth γ S2 := by
  have heq : S1 = S2 := funext fun x => propext (h x)
  rw [heq]

theorem setAuth_alloc (S : α → Prop) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, setAuth (Extra := Extra) γ S) := by
  unfold setAuth
  refine ownInG_alloc (A := AuthSetUR α) ?_
  refine ORA.valid_iff_validN.mpr fun n => ?_
  exact (Iris.View.auth_one_validN_iff (R := AuthSetViewRel α) n ⟨S⟩).mpr (fun _ => trivial)

theorem setAuth_elem_mem [DecidableEq α] (γ : GName) (S : α → Prop) (k : α) :
    iprop(setAuth (Extra := Extra) γ S ∗ setElem γ k) ⊢ ⌜S k⌝ := by
  unfold setAuth setElem
  refine (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => ?_)
  have hr := (Iris.View.auth_one_op_frag_validN_iff (R := AuthSetViewRel α) (n := 0)).mp
    (hv.validN (n := 0))
  have hk := hr k
  simpa [disjSetSingleton] using hk

theorem setElem_exclusive [DecidableEq α] (γ : GName) (k : α) :
    iprop(setElem (Extra := Extra) γ k ∗ setElem γ k) ⊢ ⌜False⌝ := by
  unfold setElem
  refine (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => ?_)
  have hfrag : ((◯V (disjSetSingleton k) : AuthSetUR α) • (◯V (disjSetSingleton k) : AuthSetUR α)) =
      (◯V (disjSetSingleton k • disjSetSingleton k) : AuthSetUR α) := rfl
  rw [hfrag] at hv
  obtain ⟨_, hr⟩ := (Iris.View.frag_validN_iff (R := AuthSetViewRel α) (n := 0)).mp
    (hv.validN (n := 0))
  have hk := hr k
  change match disjSetSingleton k k • disjSetSingleton k k with
    | none => True | some (.excl _) => _ | some .invalid => False at hk
  simp only [disjSetSingleton, ↓reduceIte, optExcl_some_op_some] at hk

theorem setAuth_insert [DecidableEq α] (γ : GName) {S : α → Prop} {k : α} (hfresh : ¬ S k) :
    setAuth (Extra := Extra) γ S ⊢
      |==> iprop(setAuth γ (fun x => S x ∨ x = k) ∗ setElem γ k) := by
  unfold setAuth setElem
  rw [← ownInG_op]
  refine ownInG_update γ ?_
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

theorem setAuth_delete [DecidableEq α] (γ : GName) (S : α → Prop) (k : α) :
    iprop(setAuth (Extra := Extra) γ S ∗ setElem γ k) ⊢
      |==> setAuth γ (fun x => S x ∧ x ≠ k) := by
  unfold setAuth setElem
  refine ownInG_update_2 γ ?_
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

end AuthSetLemmas


end ProofLib.Arm64.Concurrent.Lib
