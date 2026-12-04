/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA  -- proof-setup: allow-public-import SuppCA appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import callSub2C / callSub1C appear in exported signatures

/-!
# `renameM` / `callSub*C` transport for `SuppE` / `SuppCA` (`#22`, `F8ChalNatInv`)

**Not trusted.** Public versions of the (private) `OuterDFSimHonestSerLeF8Recv` renaming lemmas,
lifted to the answer-aware `SuppCA`, plus `callSub1C` / `callSub2C` inversion.
-/

public section

set_option autoImplicit false

open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var get_liftRen)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppC SuppE)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename

theorem qFree_renameM {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S₀} (e : Expr O Γ t),
      qFree tbl (Expr.renameM ξ e) = qFree tbl e := by
  intro Γ Δ ξ t e
  induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

private theorem suppE_leaf_imp {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    {e₂ : Expr O Δ t} {e₁ : Expr O Γ t} {ρ₂ : Env Δ} {ρ₁ : Env Γ} {v : t.denote}
    (hq : qFree tbl e₂ = qFree tbl e₁) (hev : e₂.eval ρ₂ = e₁.eval ρ₁)
    (h₂ : if qFree tbl e₂ then v = e₂.eval ρ₂ else True) :
    if qFree tbl e₁ then v = e₁.eval ρ₁ else True := by
  rw [hq, hev] at h₂
  exact h₂

theorem suppE_renameM {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀} (e : Expr O Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      ∀ {v : t.denote},
      SuppE tbl (Expr.renameM ξ e) ρ₂ v → SuppE tbl e ρ₁ v := by
  intro Γ Δ ξ t e
  induction e generalizing Δ with
  | var x =>
      intro _ _ hξ _ hv
      exact hv.trans (hξ x)
  | pair a b iha ihb =>
      intro _ _ hξ _ hv
      obtain ⟨va, vb, ha, hb, rfl⟩ := hv
      exact ⟨va, vb, iha hξ ha, ihb hξ hb, rfl⟩
  | fst a iha =>
      intro _ _ hξ _ hv
      obtain ⟨va, ha, rfl⟩ := hv
      exact ⟨va, iha hξ ha, rfl⟩
  | snd a iha =>
      intro _ _ hξ _ hv
      obtain ⟨va, ha, rfl⟩ := hv
      exact ⟨va, iha hξ ha, rfl⟩
  | inl a iha =>
      intro _ _ hξ _ hv
      obtain ⟨va, ha, rfl⟩ := hv
      exact ⟨va, iha hξ ha, rfl⟩
  | inr a iha =>
      intro _ _ hξ _ hv
      obtain ⟨va, ha, rfl⟩ := hv
      exact ⟨va, iha hξ ha, rfl⟩
  | none =>
      intro _ _ _ _ hv
      exact hv
  | some a iha =>
      intro _ _ hξ _ hv
      obtain ⟨va, ha, rfl⟩ := hv
      exact ⟨va, iha hξ ha, rfl⟩
  | letE a b iha ihb =>
      intro _ _ hξ _ hv
      obtain ⟨va, ha, hb⟩ := hv
      exact ⟨va, iha hξ ha, ihb (get_liftRen hξ va) hb⟩
  | ite c a b ihc iha ihb =>
      intro _ _ hξ _ hv
      obtain ⟨vc, hc, hbr⟩ := hv
      refine ⟨vc, ihc hξ hc, ?_⟩
      cases vc
      · exact ihb hξ hbr
      · exact iha hξ hbr
  | caseOpt e n s ihe ihn ihs =>
      intro _ _ hξ _ hv
      obtain ⟨ve, he, hbr⟩ := hv
      refine ⟨ve, ihe hξ he, ?_⟩
      cases ve with
      | none => exact ihn hξ hbr
      | some x => exact ihs (get_liftRen hξ x) hbr
  | caseSum e l r ihe ihl ihr =>
      intro _ _ hξ _ hv
      obtain ⟨ve, he, hbr⟩ := hv
      refine ⟨ve, ihe hξ he, ?_⟩
      cases ve with
      | inl x => exact ihl (get_liftRen hξ x) hbr
      | inr y => exact ihr (get_liftRen hξ y) hbr
  | appendL _ a b iha ihb =>
      intro _ _ hξ _ hv
      obtain ⟨va, vb, ha, hb, rfl⟩ := hv
      exact ⟨va, vb, iha hξ ha, ihb hξ hb, rfl⟩
  | op o a _ =>
      intro ρ₁ ρ₂ hξ v hv
      have hq := qFree_renameM tbl ξ (.op o a)
      have hev := Expr.renameM_eval (.op o a) hξ
      dsimp only [Expr.renameM, SuppE] at hv ⊢
      change (if qFree tbl (Expr.renameM ξ (.op o a)) then
          v = (Expr.renameM ξ (.op o a)).eval ρ₂ else _) at hv
      rw [hq, hev] at hv
      exact hv
  | unit =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ .unit) (Expr.renameM_eval .unit hξ) hv
  | bool b =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.bool b)) (Expr.renameM_eval (.bool b) hξ) hv
  | nat n =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.nat n)) (Expr.renameM_eval (.nat n) hξ) hv
  | nil =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ .nil) (Expr.renameM_eval .nil hξ) hv
  | add a b _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.add a b)) (Expr.renameM_eval (.add a b) hξ) hv
  | sub a b _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.sub a b)) (Expr.renameM_eval (.sub a b) hξ) hv
  | mulK k a _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.mulK k a)) (Expr.renameM_eval (.mulK k a) hξ) hv
  | divK k a _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.divK k a)) (Expr.renameM_eval (.divK k a) hξ) hv
  | modK k a _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.modK k a)) (Expr.renameM_eval (.modK k a) hξ) hv
  | lt a b _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.lt a b)) (Expr.renameM_eval (.lt a b) hξ) hv
  | eqN a b _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.eqN a b)) (Expr.renameM_eval (.eqN a b) hξ) hv
  | not a _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.not a)) (Expr.renameM_eval (.not a) hξ) hv
  | and a b _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.and a b)) (Expr.renameM_eval (.and a b) hξ) hv
  | cons a b _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.cons a b)) (Expr.renameM_eval (.cons a b) hξ) hv
  | len a _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.len a)) (Expr.renameM_eval (.len a) hξ) hv
  | take a b _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.take a b)) (Expr.renameM_eval (.take a b) hξ) hv
  | findB K a b _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.findB K a b)) (Expr.renameM_eval (.findB K a b) hξ) hv
  | anyB K a b _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.anyB K a b)) (Expr.renameM_eval (.anyB K a b) hξ) hv
  | mapB K a b _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.mapB K a b)) (Expr.renameM_eval (.mapB K a b) hξ) hv
  | foldrB K c a b _ _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.foldrB K c a b)) (Expr.renameM_eval (.foldrB K c a b) hξ) hv
  | tconst a _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.tconst a)) (Expr.renameM_eval (.tconst a) hξ) hv
  | tget a b _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.tget a b)) (Expr.renameM_eval (.tget a b) hξ) hv
  | tset c a b _ _ _ =>
      intro _ _ hξ _ hv
      exact suppE_leaf_imp tbl (qFree_renameM tbl ξ (.tset c a b)) (Expr.renameM_eval (.tset c a b) hξ) hv
theorem suppCA_renameM {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (tbl : OpQTbl O T')
    (Qa : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → Prop) :
    ∀ {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀} (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      ∀ {v : t.denote},
      SuppCA tbl Qa (Comp.renameM ξ c) ρ₂ v → SuppCA tbl Qa c ρ₁ v := by
  intro Γ Δ ξ t c
  induction c generalizing Δ with
  | ret e =>
      intro _ _ hξ _ hv
      exact suppE_renameM tbl e hξ hv
  | bind c k ihc ihk =>
      intro _ _ hξ _ hv
      obtain ⟨vc, hc, hk⟩ := hv
      exact ⟨vc, ihc hξ hc, ihk (get_liftRen hξ vc) hk⟩
  | ite b c d ihc ihd =>
      intro _ _ hξ _ hv
      obtain ⟨vb, hb, hbr⟩ := hv
      refine ⟨vb, suppE_renameM tbl b hξ hb, ?_⟩
      cases vb
      · exact ihd hξ hbr
      · exact ihc hξ hbr
  | caseOpt e n s ihn ihs =>
      intro _ _ hξ _ hv
      obtain ⟨ve, he, hbr⟩ := hv
      refine ⟨ve, suppE_renameM tbl e hξ he, ?_⟩
      cases ve with
      | none => exact ihn hξ hbr
      | some x => exact ihs (get_liftRen hξ x) hbr
  | caseSum e l r ihl ihr =>
      intro _ _ hξ _ hv
      obtain ⟨ve, he, hbr⟩ := hv
      refine ⟨ve, suppE_renameM tbl e hξ he, ?_⟩
      cases ve with
      | inl x => exact ihl (get_liftRen hξ x) hbr
      | inr y => exact ihr (get_liftRen hξ y) hbr
  | query g e =>
      intro _ _ hξ _ hv
      obtain ⟨x, hx, hq⟩ := hv
      exact ⟨x, suppE_renameM tbl e hξ hx, hq⟩
  | sample _ _ | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
      intro _ _ _ _ _
      trivial

/-- Inversion of `SimFig8StepRecvNewCost.callSub1C` under `SuppCA`. -/
theorem suppCA_callSub1C {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (tbl : OpQTbl O T')
    (Qa : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → Prop)
    {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I [a] t) (argE : Expr O Γ a) {ρ : Env Γ} {v : t.denote}
    (hv : SuppCA tbl Qa
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost.callSub1C c argE) ρ v) :
    ∃ va : a.denote, SuppE tbl argE ρ va ∧ SuppCA tbl Qa c (.cons va .nil) v := by
  obtain ⟨va, hva, hwk⟩ := hv
  refine ⟨va, hva, suppCA_renameM tbl Qa c ?_ hwk⟩
  intro _ w
  cases w with
  | zero => rfl
  | succ w' => nomatch w'

/-- Inversion of `SimFig8Halted.callSub2C` under `SuppCA`. -/
theorem suppCA_callSub2C {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (tbl : OpQTbl O T')
    (Qa : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → Prop)
    {Γ : List (Ty S₀)} {A B R : Ty S₀} (c : Comp O I [A, B] R) (aE : Expr O Γ A)
    (bE : Expr O Γ B) {ρ : Env Γ} {v : R.denote} (hv : SuppCA tbl Qa
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.callSub2C c aE bE) ρ v) :
    ∃ (va : A.denote) (vb : B.denote), SuppE tbl aE ρ va ∧ SuppE tbl bE ρ vb ∧
      SuppCA tbl Qa c (.cons va (.cons vb .nil)) v := by
  obtain ⟨vb, hvb, va, hva, hwk⟩ := hv
  refine ⟨va, vb, suppE_renameM tbl aE (ρ₁ := ρ) (ρ₂ := .cons vb ρ) (fun _ _ => rfl) hva, hvb,
    suppCA_renameM tbl Qa c ?_ hwk⟩
  intro _ w
  cases w with
  | zero => rfl
  | succ w' =>
      cases w' with
      | zero => rfl
      | succ w'' => nomatch w''

end Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename
