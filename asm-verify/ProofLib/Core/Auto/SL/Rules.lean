/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.IPM.Core
public import ProofLib.Core.IPM.Memory

/-!
# Separation-Logic Bi-Abduction Classes & Soundness Rules (`ProofLib.Core.Auto.SL.Rules`)

- **Layer / Role**: Untrusted ISA-agnostic separation-logic foundation (`ProofLibCoreAuto`,
  parameterized over any `{Prop_ : Type} [IpmLogic Prop_]`, zero extra axioms).
- **Purpose**:
  1. Standard Iris/Diaframe-style open typeclasses (`BiAbduct`, `BiAbductBupd`, `Frame`, `SlSplit`,
     `SlMerge`, `FromPure`, `FromExist`, `IntoExist`, `FromWand`, `IntoWand`).
  2. `SlCont`: non-reducible continuation boundary marker so goal-directed bi-abduction can frame
     a precondition `Pre` out of `Pre ∗ SlCont K` (or `|==> (Pre ∗ SlCont K)`) while leaving `K`
     and all untouched named hypotheses in `Δp`/`Δs` intact.
  3. Plain and `|==>`-aware `EnvsEntails` bi-abduction, wand-restoration, existential, and
     pair-replacement rules (all `O(1)` proof terms, zero `ac_rfl`).
  4. Unconditional `ptsTo` / `ptsToUninit` carve, coalesce, and `|==>` reclamation lemmas
     (discharging `≤ 2 ^ 64` internally via `ptsTo_length_le` / `ptsToUninit_length_le`).
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Auto.SL

open AtomSep AtomSep.IPM

/-! ## 1. Continuation Marker & Open Diaframe-Style Typeclasses -/

/-- Opaque-at-reducible marker protecting a continuation conjunct (e.g. a post-call magic wand)
    from being framed, unfolded, or reordered while preceding precondition atoms are bi-abducted. -/
@[expose] def SlCont {Prop_ : Type} (P : Prop_) : Prop_ := P

theorem slCont_eq {Prop_ : Type} (P : Prop_) : SlCont P = P := rfl

/-- Plain bi-abduction: resource `P` supplies target `Q` leaving residual frame `R`. -/
class BiAbduct {Prop_ : Type} [L : IpmLogic Prop_]
    (P Q : Prop_) (R : outParam Prop_) : Prop where
  bi_abduct : L.Entails P (L.sepConj Q R)

/-- View-shift bi-abduction: resource `P` updates to target `Q` plus residual frame `R`. -/
class BiAbductBupd {Prop_ : Type} [L : IpmLogic Prop_]
    (P Q : Prop_) (R : outParam Prop_) : Prop where
  bi_abduct_bupd : L.Entails P (L.bupd (L.sepConj Q R))

/-- Standard Iris-style framing class: framing `R` out of goal `P` leaves `Q`. -/
class Frame {Prop_ : Type} [L : IpmLogic Prop_]
    (R P : Prop_) (Q : outParam Prop_) : Prop where
  frame : L.Entails (L.sepConj R Q) P

/-- Forward splitting / opening class for compound spatial predicates. -/
class SlSplit {Prop_ : Type} [L : IpmLogic Prop_]
    (P : Prop_) (R : outParam Prop_) : Prop where
  sl_split : L.Entails P R

/-- Backward merging / packing class for compound spatial predicates. -/
class SlMerge {Prop_ : Type} [L : IpmLogic Prop_]
    (P : outParam Prop_) (Q : Prop_) : Prop where
  sl_merge : L.Entails P Q

/-- Introduce a pure proposition `φ` to prove `P`. -/
class FromPure {Prop_ : Type} [L : IpmLogic Prop_]
    (P : Prop_) (φ : outParam Prop) : Prop where
  from_pure : φ → L.Entails L.emp P

/-- Introduce an existential witness to prove `P`. -/
class FromExist {Prop_ : Type} [L : IpmLogic Prop_] {α : Type}
    (P : Prop_) (Φ : outParam (α → Prop_)) : Prop where
  from_exist : ∀ x, L.Entails (Φ x) P

/-- Eliminate `P` into an existential `∃ₛ x, Φ x`. -/
class IntoExist {Prop_ : Type} [L : IpmLogic Prop_] {α : Type}
    (P : Prop_) (Φ : outParam (α → Prop_)) : Prop where
  into_exist : L.Entails P (L.sepExistsT Φ)

/-- Introduce a magic wand `Q1 -∗ Q2` to prove `P`. -/
class FromWand {Prop_ : Type} [L : IpmLogic Prop_]
    (P : Prop_) (Q1 Q2 : outParam Prop_) : Prop where
  from_wand : L.Entails (L.sepImp Q1 Q2) P

/-- Eliminate `P` into a magic wand `Q1 -∗ Q2`. -/
class IntoWand {Prop_ : Type} [L : IpmLogic Prop_]
    (P : Prop_) (Q1 Q2 : outParam Prop_) : Prop where
  into_wand : L.Entails P (L.sepImp Q1 Q2)

instance instBiAbductBupdOfPlain {Prop_ : Type} [L : IpmLogic Prop_]
    (P Q R : Prop_) [h : BiAbduct P Q R] : BiAbductBupd P Q R where
  bi_abduct_bupd := L.entails_trans h.bi_abduct (L.bupd_intro _)

/-- Structural `ElimBupd` for `if c then T else E` when both branches absorb `|==>`. -/
instance instElimBupdIte {Prop_ : Type} [L : IpmLogic Prop_]
    (c : Prop) [Decidable c] (T E : Prop_) [hT : ElimBupd T] [hE : ElimBupd E] :
    ElimBupd (if c then T else E) where
  elim_bupd := by
    by_cases hc : c
    · simp only [hc, ↓reduceIte]; exact hT.elim_bupd
    · simp only [hc, ↓reduceIte]; exact hE.elim_bupd

/-! ## 2. `EnvsEntails` Structural, `|==>`, & Existential Rules -/

section EnvRules

variable {Prop_ : Type} [L : IpmLogic Prop_]

theorem slCont_intro {Δp Δs : Env Prop_} {P : Prop_}
    (h : EnvsEntails Δp Δs P) : EnvsEntails Δp Δs (SlCont P) := h

theorem slCont_bupd_intro {Δp Δs : Env Prop_} {P : Prop_}
    (h : EnvsEntails Δp Δs P) : EnvsEntails Δp Δs (L.bupd (SlCont P)) :=
  L.entails_trans h (L.bupd_intro P)

theorem enter_bupd_of_elimBupd {Δp Δs : Env Prop_} {Q : Prop_} [hE : ElimBupd Q]
    (h : EnvsEntails Δp Δs (L.bupd Q)) : EnvsEntails Δp Δs Q :=
  L.entails_trans h hE.elim_bupd

theorem bupd_emp_intro {Δp Δs : Env Prop_} : EnvsEntails Δp Δs (L.bupd L.emp) :=
  L.entails_trans (IpmLogic.affine_elim _) (L.bupd_intro L.emp)

theorem bupd_pure_intro {Δp Δs : Env Prop_} {φ : Prop} (h : φ) :
    EnvsEntails Δp Δs (L.bupd (L.pure φ)) :=
  L.entails_trans (L.pure_intro h) (L.bupd_intro _)

theorem bupd_pure_sepConj_intro {Δp Δs : Env Prop_} {φ : Prop} {Q : Prop_}
    (hφ : φ) (h : EnvsEntails Δp Δs (L.bupd Q)) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj (L.pure φ) Q)) :=
  L.entails_trans h (L.bupd_mono (L.pure_sepConj_intro_left hφ (L.entails_refl Q)))

theorem pure_and_entails (φ ψ : Prop) :
    L.Entails (L.sepConj (L.pure φ) (L.pure ψ)) (L.pure (φ ∧ ψ)) :=
  L.pure_sepConj_elim_left fun hφ => L.pure_elim fun hψ => L.pure_intro ⟨hφ, hψ⟩

theorem bupd_bupd_goal {Δp Δs : Env Prop_} {Q : Prop_}
    (h : EnvsEntails Δp Δs (L.bupd Q)) : EnvsEntails Δp Δs (L.bupd (L.bupd Q)) :=
  L.entails_trans h (L.bupd_intro _)

theorem bupd_left_of_bupd {Δp Δs : Env Prop_} {Q1 Q2 : Prop_}
    (h : EnvsEntails Δp Δs (L.bupd (L.sepConj Q1 Q2))) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj (L.bupd Q1) Q2)) :=
  L.entails_trans h (L.bupd_mono (IpmLogic.sepConj_mono_left Q2 (L.bupd_intro Q1)))

theorem bupd_left_plain {Δp Δs : Env Prop_} {Q1 Q2 : Prop_}
    (h : EnvsEntails Δp Δs (L.sepConj Q1 Q2)) :
    EnvsEntails Δp Δs (L.sepConj (L.bupd Q1) Q2) :=
  L.entails_trans h (IpmLogic.sepConj_mono_left Q2 (L.bupd_intro Q1))

theorem bupd_conseq_goal {Δp Δs : Env Prop_} {Q Q' : Prop_}
    (he : L.Entails Q' Q) (h : EnvsEntails Δp Δs (L.bupd Q')) :
    EnvsEntails Δp Δs (L.bupd Q) :=
  L.entails_trans h (L.bupd_mono he)

theorem bupd_conseq_goal_bupd {Δp Δs : Env Prop_} {Q Q' : Prop_}
    (he : L.Entails Q' (L.bupd Q)) (h : EnvsEntails Δp Δs (L.bupd Q')) :
    EnvsEntails Δp Δs (L.bupd Q) :=
  L.entails_trans h (L.entails_trans (L.bupd_mono he) (L.bupd_idemp Q))

theorem bupd_conseq_goal_eq {Δp Δs : Env Prop_} {Q Q' : Prop_}
    (he : Q = Q') (h : EnvsEntails Δp Δs (L.bupd Q')) :
    EnvsEntails Δp Δs (L.bupd Q) :=
  he ▸ h

theorem conseq_left {Δp Δs : Env Prop_} {Q1 Q1' Q2 : Prop_}
    (he : L.Entails Q1' Q1) (h : EnvsEntails Δp Δs (L.sepConj Q1' Q2)) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) :=
  L.entails_trans h (IpmLogic.sepConj_mono_left Q2 he)

theorem bupd_conseq_left {Δp Δs : Env Prop_} {Q1 Q1' Q2 : Prop_}
    (he : L.Entails Q1' Q1) (h : EnvsEntails Δp Δs (L.bupd (L.sepConj Q1' Q2))) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj Q1 Q2)) :=
  L.entails_trans h (L.bupd_mono (IpmLogic.sepConj_mono_left Q2 he))

theorem bupd_conseq_left_bupd {Δp Δs : Env Prop_} {Q1 Q1' Q2 : Prop_}
    (he : L.Entails Q1' (L.bupd Q1)) (h : EnvsEntails Δp Δs (L.bupd (L.sepConj Q1' Q2))) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj Q1 Q2)) :=
  L.entails_trans h (L.entails_trans
    (L.bupd_mono (L.entails_trans (IpmLogic.sepConj_mono_left Q2 he) (L.bupd_frame_r Q1 Q2)))
    (L.bupd_idemp _))

theorem bupd_goal_assoc_r {Δp Δs : Env Prop_} {A B C : Prop_}
    (h : EnvsEntails Δp Δs (L.bupd (L.sepConj A (L.sepConj B C)))) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj (L.sepConj A B) C)) := by
  rw [L.sepConj_assoc]; exact h

theorem bupd_goal_emp_left {Δp Δs : Env Prop_} {Q : Prop_}
    (h : EnvsEntails Δp Δs (L.bupd Q)) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj L.emp Q)) := by
  rw [L.emp_sepConj]; exact h

theorem bupd_goal_emp_right {Δp Δs : Env Prop_} {Q : Prop_}
    (h : EnvsEntails Δp Δs (L.bupd Q)) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj Q L.emp)) := by
  rw [IpmLogic.sepConj_emp]; exact h

theorem bupd_goal_comm {Δp Δs : Env Prop_} {A B : Prop_}
    (h : EnvsEntails Δp Δs (L.bupd (L.sepConj B A))) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj A B)) := by
  rw [L.sepConj_comm]; exact h

/-- Pull a conjunct `T` out of a right-associated `∗`-spine preserving the relative order of all
    other conjuncts. -/
theorem pull_conj_here_l (A B : Prop_) : L.sepConj A B = L.sepConj A B := rfl
theorem pull_conj_here_r (A B : Prop_) : L.sepConj A B = L.sepConj B A := L.sepConj_comm A B
theorem pull_conj_in_r {A B T R : Prop_} (h : B = L.sepConj T R) :
    L.sepConj A B = L.sepConj T (L.sepConj A R) := by
  rw [h, IpmLogic.sepConj_left_comm]

theorem pull_conj_in_l {A B T R : Prop_} (h : A = L.sepConj T R) :
    L.sepConj A B = L.sepConj T (L.sepConj R B) := by
  rw [h, L.sepConj_assoc]

theorem exists_sepConj_introG {α : Sort _} (ex : (α → Prop_) → Prop_)
    (hex : ∀ (Φ : α → Prop_) (x : α), L.Entails (Φ x) (ex Φ))
    {Δp Δs : Env Prop_} {Φ : α → Prop_} {Q2 : Prop_} (x : α)
    (h : EnvsEntails Δp Δs (L.sepConj (Φ x) Q2)) :
    EnvsEntails Δp Δs (L.sepConj (ex Φ) Q2) :=
  L.entails_trans h (IpmLogic.sepConj_mono_left Q2 (hex Φ x))

theorem bupd_exists_introG {α : Sort _} (ex : (α → Prop_) → Prop_)
    (hex : ∀ (Φ : α → Prop_) (x : α), L.Entails (Φ x) (ex Φ))
    {Δp Δs : Env Prop_} {Φ : α → Prop_} (x : α)
    (h : EnvsEntails Δp Δs (L.bupd (Φ x))) :
    EnvsEntails Δp Δs (L.bupd (ex Φ)) :=
  L.entails_trans h (L.bupd_mono (hex Φ x))

theorem bupd_exists_sepConj_introG {α : Sort _} (ex : (α → Prop_) → Prop_)
    (hex : ∀ (Φ : α → Prop_) (x : α), L.Entails (Φ x) (ex Φ))
    {Δp Δs : Env Prop_} {Φ : α → Prop_} {Q2 : Prop_} (x : α)
    (h : EnvsEntails Δp Δs (L.bupd (L.sepConj (Φ x) Q2))) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj (ex Φ) Q2)) :=
  L.entails_trans h (L.bupd_mono (IpmLogic.sepConj_mono_left Q2 (hex Φ x)))

theorem bupd_sepOr_intro_left {Δp Δs : Env Prop_} {Q1 Q2 : Prop_}
    (h : EnvsEntails Δp Δs (L.bupd Q1)) : EnvsEntails Δp Δs (L.bupd (L.sepOr Q1 Q2)) :=
  bupd_conseq_goal (L.sepOr_intro_left Q1 Q2) h

theorem bupd_sepOr_intro_right {Δp Δs : Env Prop_} {Q1 Q2 : Prop_}
    (h : EnvsEntails Δp Δs (L.bupd Q2)) : EnvsEntails Δp Δs (L.bupd (L.sepOr Q1 Q2)) :=
  bupd_conseq_goal (L.sepOr_intro_right Q1 Q2) h

/-! ## 3. Bi-Abduction, Persistent, Wand, & Replacement Rules -/

theorem frame_emp_entails_exact {Δp Δs : Env Prop_} {Q : Prop_}
    (he : L.Entails L.emp Q) : EnvsEntails Δp Δs Q :=
  L.entails_trans (IpmLogic.affine_elim _) he

theorem frame_emp_entails_bupd_exact {Δp Δs : Env Prop_} {Q : Prop_}
    (he : L.Entails L.emp Q) : EnvsEntails Δp Δs (L.bupd Q) :=
  L.entails_trans (frame_emp_entails_exact he) (L.bupd_intro Q)

theorem frame_emp_entails_left {Δp Δs : Env Prop_} {Q1 Q2 : Prop_}
    (he : L.Entails L.emp Q1) (hrest : EnvsEntails Δp Δs Q2) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) := by
  refine L.entails_trans hrest ?_
  refine L.entails_trans (IpmLogic.entails_of_eq (L.emp_sepConj Q2).symm) ?_
  exact IpmLogic.sepConj_mono_left Q2 he

theorem frame_emp_entails_bupd_left {Δp Δs : Env Prop_} {Q1 Q2 : Prop_}
    (he : L.Entails L.emp Q1) (hrest : EnvsEntails Δp Δs (L.bupd Q2)) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj Q1 Q2)) := by
  refine L.entails_trans hrest (L.bupd_mono ?_)
  refine L.entails_trans (IpmLogic.entails_of_eq (L.emp_sepConj Q2).symm) ?_
  exact IpmLogic.sepConj_mono_left Q2 he

theorem frame_spatial_exact_into_bupd {Δp Δs Δs' : Env Prop_} {P Q : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp) (he : L.Entails P Q) :
    EnvsEntails Δp Δs (L.bupd Q) :=
  L.entails_trans (EnvsEntails.elim_spatial_exact hpull he) (L.bupd_intro Q)

theorem frame_spatial_exact_bupd {Δp Δs Δs' : Env Prop_} {P Q : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp) (he : L.Entails P (L.bupd Q)) :
    EnvsEntails Δp Δs (L.bupd Q) :=
  EnvsEntails.elim_spatial_exact hpull he

theorem frame_spatial_biabduct_left (nm : String) {Δp Δs Δs' : Env Prop_} {P Q1 R Q2 : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P (L.sepConj Q1 R))
    (hrest : EnvsEntails Δp (Env.mkNode Δs' (.leaf nm R)) Q2) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) := by
  unfold EnvsEntails at hrest ⊢
  rw [Env.interp_mkNode, Env.interp] at hrest
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ he) ?_
  rw [L.sepConj_assoc]
  refine IpmLogic.sepConj_mono_right Q1 ?_
  have hcomm : L.sepConj R (L.sepConj (L.pers Δp.interp) Δs'.interp) =
      L.sepConj (L.pers Δp.interp) (L.sepConj Δs'.interp R) := by
    rw [IpmLogic.sepConj_left_comm, L.sepConj_comm R Δs'.interp]
  rw [hcomm]; exact hrest

theorem frame_spatial_biabduct_exact {Δp Δs Δs' : Env Prop_} {P Q R : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P (L.sepConj Q R)) :
    EnvsEntails Δp Δs Q :=
  EnvsEntails.elim_spatial_exact hpull (L.entails_trans he (L.sepConj_elim_left Q R))

theorem frame_spatial_biabduct_bupd_left (nm : String) {Δp Δs Δs' : Env Prop_} {P Q1 R Q2 : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P (L.bupd (L.sepConj Q1 R)))
    (hrest : EnvsEntails Δp (Env.mkNode Δs' (.leaf nm R)) (L.bupd Q2)) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj Q1 Q2)) := by
  unfold EnvsEntails at hrest ⊢
  rw [Env.interp_mkNode, Env.interp] at hrest
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ he) ?_
  refine L.entails_trans (L.bupd_frame_r _ _) ?_
  refine L.entails_trans (L.bupd_mono ?_) (L.bupd_idemp _)
  rw [L.sepConj_assoc]
  have hcomm : L.sepConj R (L.sepConj (L.pers Δp.interp) Δs'.interp) =
      L.sepConj (L.pers Δp.interp) (L.sepConj Δs'.interp R) := by
    rw [IpmLogic.sepConj_left_comm, L.sepConj_comm R Δs'.interp]
  rw [hcomm]
  exact L.entails_trans (IpmLogic.sepConj_mono_right Q1 hrest) (IpmLogic.bupd_frame_l Q1 Q2)

theorem frame_spatial_biabduct_into_bupd_left (nm : String)
    {Δp Δs Δs' : Env Prop_} {P Q1 R Q2 : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P (L.sepConj Q1 R))
    (hrest : EnvsEntails Δp (Env.mkNode Δs' (.leaf nm R)) (L.bupd Q2)) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj Q1 Q2)) :=
  frame_spatial_biabduct_bupd_left nm hpull (L.entails_trans he (L.bupd_intro _)) hrest

theorem frame_spatial_biabduct_bupd_exact {Δp Δs Δs' : Env Prop_} {P Q R : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P (L.bupd (L.sepConj Q R))) :
    EnvsEntails Δp Δs (L.bupd Q) :=
  EnvsEntails.elim_spatial_exact hpull
    (L.entails_trans he (L.bupd_mono (L.sepConj_elim_left Q R)))

theorem frame_spatial_biabduct_into_bupd_exact {Δp Δs Δs' : Env Prop_} {P Q R : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P (L.sepConj Q R)) :
    EnvsEntails Δp Δs (L.bupd Q) :=
  L.entails_trans (frame_spatial_biabduct_exact hpull he) (L.bupd_intro Q)

theorem frame_pers_bupd_left {Δp Δp' Δs : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (he : L.Entails P Q1)
    (hrest : EnvsEntails Δp Δs (L.bupd Q2)) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj Q1 Q2)) :=
  L.entails_trans (EnvsEntails.frame_pers_left hpull he hrest) (IpmLogic.bupd_frame_l Q1 Q2)

theorem frame_pers_box_bupd_left {Δp Δp' Δs : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (he : L.Entails P Q1)
    (hrest : EnvsEntails Δp Δs (L.bupd Q2)) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj (L.pers Q1) Q2)) :=
  L.entails_trans (EnvsEntails.frame_pers_box_left hpull he hrest) (IpmLogic.bupd_frame_l _ Q2)

theorem frame_pers_bupd_exact {Δp Δp' Δs : Env Prop_} {P Q : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (he : L.Entails P Q) :
    EnvsEntails Δp Δs (L.bupd Q) :=
  L.entails_trans (EnvsEntails.elim_pers_exact hpull he) (L.bupd_intro Q)

theorem frame_pers_box_bupd_exact {Δp Δp' Δs : Env Prop_} {P Q : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (he : L.Entails (L.pers P) Q) :
    EnvsEntails Δp Δs (L.bupd Q) :=
  L.entails_trans (EnvsEntails.elim_pers_exact_box hpull he) (L.bupd_intro Q)

/-- Non-consuming frame of a persistent leaf that happens to live in `Δs`. -/
theorem frame_spatial_pers_left {Δp Δs Δs' : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (hpers : L.Persistent P)
    (he : L.Entails P Q1)
    (hrest : EnvsEntails Δp Δs Q2) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) := by
  unfold EnvsEntails at hrest ⊢
  have hdup : P = L.sepConj P P := by
    have hs := L.pers_eq_self P hpers
    calc P = L.pers P := hs.symm
      _ = L.sepConj (L.pers P) (L.pers P) := L.pers_dup_box P
      _ = L.sepConj P P := by rw [hs]
  have h1 : Δs.interp = L.sepConj P Δs.interp := by
    calc Δs.interp = L.sepConj P Δs'.interp := hpull
      _ = L.sepConj (L.sepConj P P) Δs'.interp := by rw [← hdup]
      _ = L.sepConj P (L.sepConj P Δs'.interp) := L.sepConj_assoc P P Δs'.interp
      _ = L.sepConj P Δs.interp := by rw [← hpull]
  have h2 : L.sepConj (L.pers Δp.interp) Δs.interp =
      L.sepConj P (L.sepConj (L.pers Δp.interp) Δs.interp) := by
    calc L.sepConj (L.pers Δp.interp) Δs.interp
        = L.sepConj (L.pers Δp.interp) (L.sepConj P Δs.interp) := by rw [← h1]
      _ = L.sepConj P (L.sepConj (L.pers Δp.interp) Δs.interp) := IpmLogic.sepConj_left_comm _ _ _
  exact L.entails_trans (IpmLogic.entails_of_eq h2) (L.sepConj_mono he hrest)

theorem frame_spatial_pers_bupd_left {Δp Δs Δs' : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (hpers : L.Persistent P)
    (he : L.Entails P Q1)
    (hrest : EnvsEntails Δp Δs (L.bupd Q2)) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj Q1 Q2)) :=
  L.entails_trans (frame_spatial_pers_left hpull hpers he hrest) (IpmLogic.bupd_frame_l Q1 Q2)

/-- Replace a spatial leaf `P` via a view-shift `P ⊢ |==> P'` when the goal is already `|==> Q`. -/
theorem replace_spatial_bupd (nm : String) {Δp Δs Δs' : Env Prop_} {P P' Q : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P (L.bupd P'))
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf nm P')) (L.bupd Q)) :
    EnvsEntails Δp Δs (L.bupd Q) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ he) ?_
  refine L.entails_trans (L.bupd_frame_r _ _) ?_
  refine L.entails_trans (L.bupd_mono ?_) (L.bupd_idemp Q)
  rw [IpmLogic.sepConj_left_comm, L.sepConj_comm P' Δs'.interp]
  exact h

/-- Replace a spatial leaf `P` via a splitting view-shift `P ⊢ |==> (P1 ∗ P2)` when the goal is
    already `|==> Q`, keeping `P2` under `keepNm` and `P1` under `nm`. -/
theorem replace_spatial_bupd_split (nm keepNm : String) {Δp Δs Δs' : Env Prop_}
    {P P1 P2 Q : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P (L.bupd (L.sepConj P1 P2)))
    (h : EnvsEntails Δp (Env.mkNode (Env.mkNode Δs' (.leaf keepNm P2)) (.leaf nm P1)) (L.bupd Q)) :
    EnvsEntails Δp Δs (L.bupd Q) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp_mkNode, Env.interp, Env.interp] at h
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ he) ?_
  refine L.entails_trans (L.bupd_frame_r _ _) ?_
  refine L.entails_trans (L.bupd_mono ?_) (L.bupd_idemp Q)
  have hEq :
      L.sepConj (L.sepConj P1 P2) (L.sepConj (L.pers Δp.interp) Δs'.interp) =
        L.sepConj (L.pers Δp.interp) (L.sepConj (L.sepConj Δs'.interp P2) P1) := by
    calc L.sepConj (L.sepConj P1 P2) (L.sepConj (L.pers Δp.interp) Δs'.interp)
        = L.sepConj (L.pers Δp.interp) (L.sepConj (L.sepConj P1 P2) Δs'.interp) :=
          IpmLogic.sepConj_left_comm _ _ _
      _ = L.sepConj (L.pers Δp.interp) (L.sepConj Δs'.interp (L.sepConj P2 P1)) := by
          rw [L.sepConj_comm (L.sepConj P1 P2) Δs'.interp, L.sepConj_comm P1 P2]
      _ = L.sepConj (L.pers Δp.interp) (L.sepConj (L.sepConj Δs'.interp P2) P1) := by
          rw [L.sepConj_assoc Δs'.interp P2 P1]
  rw [hEq]
  exact h

/-- Pull two spatial leaves `P1` and `P2` and replace them with `P'` via `P1 ∗ P2 ⊢ P'`. -/
theorem replace_spatial_pair (nm : String) {Δp Δs Δs1 Δs2 : Env Prop_} {P1 P2 P' Q : Prop_}
    (hp1 : Δs.interp = L.sepConj P1 Δs1.interp)
    (hp2 : Δs1.interp = L.sepConj P2 Δs2.interp)
    (he : L.Entails (L.sepConj P1 P2) P')
    (h : EnvsEntails Δp (Env.mkNode Δs2 (.leaf nm P')) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  rw [hp1, hp2, ← L.sepConj_assoc P1 P2 Δs2.interp]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_left _ he)) ?_
  rw [L.sepConj_comm P' Δs2.interp]
  exact h

/-- Pull two spatial leaves `P1` and `P2` and replace them with `P'` via `P1 ∗ P2 ⊢ |==> P'`
    under a `|==> Q` goal. -/
theorem replace_spatial_pair_bupd (nm : String) {Δp Δs Δs1 Δs2 : Env Prop_} {P1 P2 P' Q : Prop_}
    (hp1 : Δs.interp = L.sepConj P1 Δs1.interp)
    (hp2 : Δs1.interp = L.sepConj P2 Δs2.interp)
    (he : L.Entails (L.sepConj P1 P2) (L.bupd P'))
    (h : EnvsEntails Δp (Env.mkNode Δs2 (.leaf nm P')) (L.bupd Q)) :
    EnvsEntails Δp Δs (L.bupd Q) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  rw [hp1, hp2, ← L.sepConj_assoc P1 P2 Δs2.interp, IpmLogic.sepConj_left_comm]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ he) ?_
  refine L.entails_trans (L.bupd_frame_r _ _) ?_
  refine L.entails_trans (L.bupd_mono ?_) (L.bupd_idemp Q)
  rw [IpmLogic.sepConj_left_comm, L.sepConj_comm P' Δs2.interp]
  exact h

/-- Apply a spatial wand `P ⊢ A -∗ Q1` to reduce goal `Q1 ∗ Q2` to `A ∗ Q2`. -/
theorem frame_spatial_wand_left {Δp Δs Δs' : Env Prop_} {P A Q1 Q2 : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (hw : L.Entails P (L.sepImp A Q1))
    (hrest : EnvsEntails Δp Δs' (L.sepConj A Q2)) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) := by
  unfold EnvsEntails at hrest ⊢
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine L.entails_trans (L.sepConj_mono hw hrest) ?_
  rw [← L.sepConj_assoc]
  exact IpmLogic.sepConj_mono_left Q2 (IpmLogic.sepImp_mp A Q1)

theorem frame_spatial_wand_exact {Δp Δs Δs' : Env Prop_} {P A Q : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (hw : L.Entails P (L.sepImp A Q))
    (hrest : EnvsEntails Δp Δs' A) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at hrest ⊢
  rw [hpull, IpmLogic.sepConj_left_comm]
  exact L.entails_trans (L.sepConj_mono hw hrest) (IpmLogic.sepImp_mp A Q)

theorem frame_spatial_wand_bupd_left {Δp Δs Δs' : Env Prop_} {P A Q1 Q2 : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (hw : L.Entails P (L.sepImp A Q1))
    (hrest : EnvsEntails Δp Δs' (L.bupd (L.sepConj A Q2))) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj Q1 Q2)) := by
  unfold EnvsEntails at hrest ⊢
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine L.entails_trans (L.sepConj_mono hw hrest) ?_
  refine L.entails_trans (IpmLogic.bupd_frame_l _ _) (L.bupd_mono ?_)
  rw [← L.sepConj_assoc]
  exact IpmLogic.sepConj_mono_left Q2 (IpmLogic.sepImp_mp A Q1)

theorem frame_spatial_wand_bupd_exact {Δp Δs Δs' : Env Prop_} {P A Q : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (hw : L.Entails P (L.sepImp A Q))
    (hrest : EnvsEntails Δp Δs' (L.bupd A)) :
    EnvsEntails Δp Δs (L.bupd Q) := by
  unfold EnvsEntails at hrest ⊢
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine L.entails_trans (L.sepConj_mono hw hrest) ?_
  exact L.entails_trans (IpmLogic.bupd_frame_l _ _) (L.bupd_mono (IpmLogic.sepImp_mp A Q))

/-- Uncurry a nested wand `A -∗ (B -∗ C) ⊢ (A ∗ B) -∗ C`. -/
theorem wand_uncurry_entails (A B C : Prop_) :
    L.Entails (L.sepImp A (L.sepImp B C)) (L.sepImp (L.sepConj A B) C) := by
  apply L.sepImp_intro
  rw [← L.sepConj_assoc]
  exact L.entails_trans (IpmLogic.sepConj_mono_left B (IpmLogic.sepImp_mp A _))
    (IpmLogic.sepImp_mp B C)

/-- Combine `P ⊢ A -∗ W` with `W ⊢ B -∗ C` into `P ⊢ (A ∗ B) -∗ C`. -/
theorem wand_chain {P A W B C : Prop_}
    (h1 : L.Entails P (L.sepImp A W)) (h2 : L.Entails W (L.sepImp B C)) :
    L.Entails P (L.sepImp (L.sepConj A B) C) :=
  L.entails_trans h1
    (L.entails_trans (IpmLogic.sepImp_mono (L.entails_refl A) h2) (wand_uncurry_entails A B C))

/-- Forward bi-abductive `sl_have`: given `P ⊢ Q`, prove `G` by framing `P` and continuing with
    `Q -∗ G` in the residual environment. -/
theorem sl_have_plain {Δp Δs : Env Prop_} {P Q G : Prop_}
    (he : L.Entails P Q)
    (h : EnvsEntails Δp Δs (L.sepConj P (SlCont (L.sepImp Q G)))) :
    EnvsEntails Δp Δs G := by
  refine L.entails_trans h ?_
  dsimp only [SlCont]
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ he) (IpmLogic.sepImp_mp_symm Q G)

/-- Forward bi-abductive `sl_have` with `|==>` under an `ElimBupd G` goal. -/
theorem sl_have_bupd {Δp Δs : Env Prop_} {P Q G : Prop_} [hE : ElimBupd G]
    (he : L.Entails P (L.bupd Q))
    (h : EnvsEntails Δp Δs (L.bupd (L.sepConj P (SlCont (L.sepImp Q G))))) :
    EnvsEntails Δp Δs G := by
  refine L.entails_trans h (L.entails_trans (L.bupd_mono ?_) (L.entails_trans (L.bupd_idemp G) hE.elim_bupd))
  dsimp only [SlCont]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ he) ?_
  refine L.entails_trans (L.bupd_frame_r Q _) (L.bupd_mono (IpmLogic.sepImp_mp_symm Q G))

/-- Forward bi-abductive `sl_have` with plain `P ⊢ Q` allowing `|==>` while framing `P`. -/
theorem sl_have_plain_bupd {Δp Δs : Env Prop_} {P Q G : Prop_} [hE : ElimBupd G]
    (he : L.Entails P Q)
    (h : EnvsEntails Δp Δs (L.bupd (L.sepConj P (SlCont (L.sepImp Q G))))) :
    EnvsEntails Δp Δs G :=
  sl_have_bupd (L.entails_trans he (L.bupd_intro Q)) h

/-- `sl_apply` with `|==>` absorption when the goal satisfies `ElimBupd Q`. -/
theorem conseq_goal_bupd_elim {Δp Δs : Env Prop_} {P Q : Prop_} [hE : ElimBupd Q]
    (he : L.Entails P Q) (h : EnvsEntails Δp Δs (L.bupd P)) :
    EnvsEntails Δp Δs Q :=
  L.entails_trans h (L.entails_trans (L.bupd_mono he) hE.elim_bupd)

/-! ## 4. Unconditional Memory Carve, Coalesce, & Reclaim Lemmas -/

theorem emp_to_ptsTo_nil (a : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (h : bs = []) :
    L.Entails L.emp (L.ptsTo a dq bs) := by
  subst h; rw [L.ptsTo_nil]; exact L.entails_refl _

theorem emp_to_ptsToUninit_zero (a : BitVec 64) {n : Nat} (h : n = 0) :
    L.Entails L.emp (L.ptsToUninit a n) := by
  subst h; rw [L.ptsToUninit_zero]; exact L.entails_refl _

theorem ptsTo_eq_entails {a1 a2 : BitVec 64} {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (ha : a1 = a2) (hdq : dq1 = dq2) (hbs : bs1 = bs2) :
    L.Entails (L.ptsTo a1 dq1 bs1) (L.ptsTo a2 dq2 bs2) := by
  subst ha; subst hdq; subst hbs; exact L.entails_refl _

theorem ptsToUninit_eq_entails {a1 a2 : BitVec 64} {n1 n2 : Nat}
    (ha : a1 = a2) (hn : n1 = n2) :
    L.Entails (L.ptsToUninit a1 n1) (L.ptsToUninit a2 n2) := by
  subst ha; subst hn; exact L.entails_refl _

theorem ptsTo_discarded_persistent (a : BitVec 64) (bs : List (BitVec 8)) :
    L.Persistent (L.ptsTo a .discarded bs) :=
  L.ptsTo_discarded_pers a bs

theorem ptsToUninit_carve_prefix {base dst tailA : BitVec 64} {total len tailN : Nat}
    (hAddr : base = dst) (hLe : len ≤ total)
    (hTailA : base + BitVec.ofNat 64 len = tailA) (hTailN : total - len = tailN) :
    L.Entails (L.ptsToUninit base total)
      (L.sepConj (L.ptsToUninit dst len) (L.ptsToUninit tailA tailN)) := by
  have h := AtomSep.IPM.ptsToUninit_slice0 (L := L) len (base := base) (total := total) hLe
  rw [hTailA, hTailN] at h
  rwa [← hAddr]

theorem ptsToUninit_carve_suffix {base dst : BitVec 64} {total off len : Nat}
    (hAddr : dst = base + BitVec.ofNat 64 off) (hEnd : off + len = total) :
    L.Entails (L.ptsToUninit base total)
      (L.sepConj (L.ptsToUninit dst len) (L.ptsToUninit base off)) := by
  have h := AtomSep.IPM.ptsToUninit_slice0 (L := L) off (base := base) (total := total) (by omega)
  have hsub : total - off = len := by omega
  rw [hsub, ← hAddr, L.sepConj_comm] at h
  exact h

theorem ptsToUninit_carve_mid {base dst tailA : BitVec 64} {total off len tailN : Nat}
    (hAddr : dst = base + BitVec.ofNat 64 off) (hBnd : off + len ≤ total)
    (hTailA : base + BitVec.ofNat 64 (off + len) = tailA)
    (hTailN : total - (off + len) = tailN) :
    L.Entails (L.ptsToUninit base total)
      (L.sepConj (L.ptsToUninit dst len)
        (L.sepConj (L.ptsToUninit base off) (L.ptsToUninit tailA tailN))) := by
  have h1 := AtomSep.IPM.ptsToUninit_slice0 (L := L) off (base := base) (total := total) (by omega)
  have h2 := AtomSep.IPM.ptsToUninit_slice0 (L := L) len
    (base := base + BitVec.ofNat 64 off) (total := total - off) (by omega)
  have hA : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len = tailA := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hTailA]
  have hN : total - off - len = tailN := by omega
  rw [hA, hN, ← hAddr] at h2
  refine L.entails_trans h1 ?_
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ (by rwa [← hAddr])) ?_
  exact IpmLogic.entails_of_eq (IpmLogic.sepConj_left_comm _ _ _)

/-- Unconditional split of `ptsTo base dq bs` at index `n ≤ bs.length`. -/
theorem ptsTo_split_at_entails {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo base dq (bs.take n))
        (L.ptsTo (base + BitVec.ofNat 64 n) dq (bs.drop n))) := by
  refine L.entails_trans (L.assert_pure_left (L.ptsTo_length_le base dq bs)) ?_
  refine L.pure_sepConj_elim_left fun h264 => ?_
  have hlen : (bs.take n).length + (bs.drop n).length ≤ 2 ^ 64 := by
    simp only [List.length_take, List.length_drop]; omega
  have happ := L.ptsTo_append (addr := base) (dq := dq) (bs1 := bs.take n) (bs2 := bs.drop n) hlen
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hn] at happ
  exact IpmLogic.entails_of_eq happ

theorem ptsTo_carve_prefix {base dst tailA : BitVec 64} {dq dstDq : Dfrac}
    {bs dstBs : List (BitVec 8)} {len : Nat}
    (hAddr : base = dst) (hDq : dq = dstDq) (hLe : len ≤ bs.length)
    (hBs : bs.take len = dstBs)
    (hTailA : base + BitVec.ofNat 64 len = tailA) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo dst dstDq dstBs) (L.ptsTo tailA dq (bs.drop len))) := by
  have h := ptsTo_split_at_entails (L := L) (base := base) (dq := dq) (bs := bs) hLe
  rw [hBs, hTailA] at h
  subst hAddr; subst hDq; exact h

theorem ptsTo_carve_suffix {base dst : BitVec 64} {dq dstDq : Dfrac}
    {bs dstBs : List (BitVec 8)} {off len : Nat}
    (hAddr : dst = base + BitVec.ofNat 64 off) (hDq : dq = dstDq)
    (hEnd : off + len = bs.length)
    (hBs : (bs.drop off).take len = dstBs) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo dst dstDq dstBs) (L.ptsTo base dq (bs.take off))) := by
  have h := ptsTo_split_at_entails (L := L) (base := base) (dq := dq) (bs := bs) (n := off) (by omega)
  have hdrop : bs.drop off = dstBs := by
    have hl : (bs.drop off).length ≤ len := by simp only [List.length_drop]; omega
    rw [← hBs, List.take_of_length_le hl]
  rw [hdrop, ← hAddr, L.sepConj_comm] at h
  subst hDq; exact h

theorem ptsTo_carve_mid {base dst tailA : BitVec 64} {dq dstDq : Dfrac}
    {bs dstBs : List (BitVec 8)} {off len endOff : Nat}
    (hAddr : dst = base + BitVec.ofNat 64 off) (hDq : dq = dstDq)
    (hBnd : off + len ≤ bs.length) (hEnd : off + len = endOff)
    (hBs : (bs.drop off).take len = dstBs)
    (hTailA : base + BitVec.ofNat 64 endOff = tailA) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo dst dstDq dstBs)
        (L.sepConj (L.ptsTo base dq (bs.take off)) (L.ptsTo tailA dq (bs.drop endOff)))) := by
  have h1 := ptsTo_split_at_entails (L := L) (base := base) (dq := dq) (bs := bs) (n := off) (by omega)
  have h2 := ptsTo_split_at_entails (L := L) (base := base + BitVec.ofNat 64 off) (dq := dq)
    (bs := bs.drop off) (n := len) (by simp only [List.length_drop]; omega)
  have hA : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len = tailA := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hEnd, hTailA]
  rw [List.drop_drop, hEnd, hBs, hA] at h2
  refine L.entails_trans h1 (L.entails_trans (IpmLogic.sepConj_mono_right _ h2) ?_)
  rw [← hAddr]
  subst hDq
  exact IpmLogic.entails_of_eq (IpmLogic.sepConj_left_comm _ _ _)

theorem ptsTo_carve_pers {base dst : BitVec 64} {dq dstDq : Dfrac}
    {bs dstBs : List (BitVec 8)} {off len : Nat}
    (hAddr : dst = base + BitVec.ofNat 64 off) (hDq : dq = dstDq)
    (hBnd : off + len ≤ bs.length) (hBs : (bs.drop off).take len = dstBs) :
    L.Entails (L.ptsTo base dq bs) (L.ptsTo dst dstDq dstBs) := by
  have h := AtomSep.IPM.ptsTo_slice_ro_pers (L := L) off len (base := base) (dq := dq) (bs := bs) hBnd
  rw [← hAddr, hBs] at h
  subst hDq; exact h

theorem ptsTo_to_uninit_eq {base dst : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hAddr : base = dst) (hLen : bs.length = len) :
    L.Entails (L.ptsTo base .full bs) (L.bupd (L.ptsToUninit dst len)) := by
  subst hAddr; subst hLen; exact L.ptsTo_uninit_of_full base bs

theorem ptsTo_to_uninit_prefix {base dst tailA : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hAddr : base = dst) (hLe : len ≤ bs.length)
    (hTailA : base + BitVec.ofNat 64 len = tailA) :
    L.Entails (L.ptsTo base .full bs)
      (L.bupd (L.sepConj (L.ptsToUninit dst len) (L.ptsTo tailA .full (bs.drop len)))) := by
  have h := ptsTo_carve_prefix (L := L) (dq := .full) hAddr rfl hLe rfl hTailA
  have hlen : (bs.take len).length = len := by simp [List.length_take, Nat.min_eq_left hLe]
  refine L.entails_trans h ?_
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (ptsTo_to_uninit_eq rfl hlen)) ?_
  exact L.bupd_frame_r _ _

theorem ptsTo_to_uninit_suffix {base dst : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hAddr : dst = base + BitVec.ofNat 64 off) (hEnd : off + len = bs.length) :
    L.Entails (L.ptsTo base .full bs)
      (L.bupd (L.sepConj (L.ptsToUninit dst len) (L.ptsTo base .full (bs.take off)))) := by
  have h := ptsTo_carve_suffix (L := L) (dq := .full) hAddr rfl hEnd rfl
  have hlen : ((bs.drop off).take len).length = len := by
    simp only [List.length_take, List.length_drop]; omega
  refine L.entails_trans h ?_
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (ptsTo_to_uninit_eq rfl hlen)) ?_
  exact L.bupd_frame_r _ _

theorem ptsTo_to_uninit_mid {base dst tailA : BitVec 64} {bs : List (BitVec 8)}
    {off len endOff : Nat}
    (hAddr : dst = base + BitVec.ofNat 64 off) (hBnd : off + len ≤ bs.length)
    (hEnd : off + len = endOff) (hTailA : base + BitVec.ofNat 64 endOff = tailA) :
    L.Entails (L.ptsTo base .full bs)
      (L.bupd (L.sepConj (L.ptsToUninit dst len)
        (L.sepConj (L.ptsTo base .full (bs.take off)) (L.ptsTo tailA .full (bs.drop endOff))))) := by
  have h := ptsTo_carve_mid (L := L) (dq := .full) hAddr rfl hBnd hEnd rfl hTailA
  have hlen : ((bs.drop off).take len).length = len := by
    simp only [List.length_take, List.length_drop]; omega
  refine L.entails_trans h ?_
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (ptsTo_to_uninit_eq rfl hlen)) ?_
  exact L.bupd_frame_r _ _

theorem ptsToUninit_merge_norm {a1 a2 : BitVec 64} {n1 n2 nSum : Nat}
    (hAddr : a2 = a1 + BitVec.ofNat 64 n1) (hSum : n1 + n2 = nSum) :
    L.Entails (L.sepConj (L.ptsToUninit a1 n1) (L.ptsToUninit a2 n2))
      (L.ptsToUninit a1 nSum) := by
  subst hSum; exact AtomSep.IPM.ptsToUninit_merge_at hAddr

theorem ptsTo_merge_norm {a1 a2 : BitVec 64} {dq : Dfrac}
    {bs1 bs2 bsOut : List (BitVec 8)}
    (hAddr : a2 = a1 + BitVec.ofNat 64 bs1.length) (hOut : bs1 ++ bs2 = bsOut) :
    L.Entails (L.sepConj (L.ptsTo a1 dq bs1) (L.ptsTo a2 dq bs2))
      (L.ptsTo a1 dq bsOut) := by
  subst hOut; exact AtomSep.IPM.ptsTo_merge_at hAddr

end EnvRules

end ProofLib.Core.Auto.SL
