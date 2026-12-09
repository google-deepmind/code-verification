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

open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var get_liftRen)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppE suppE_of_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename

theorem qFree_renameM {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S₀} (e : Expr O Γ t),
      qFree tbl (Expr.renameM ξ e) = qFree tbl e := by
  intro Γ Δ ξ t e
  induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

theorem suppE_renameM {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀} (e : Expr O Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      ∀ {v : t.denote},
      SuppE tbl (Expr.renameM ξ e) ρ₂ v → SuppE tbl e ρ₁ v :=
  by intro _ _ _ _ e _ _ hξ _ hv; exact suppE_of_renameM tbl e _ _ _ hξ hv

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
  rintro _ (_ | w')
  · rfl
  · nomatch w'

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
  rintro _ (_ | _ | w'')
  · rfl
  · rfl
  · nomatch w''

end Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename
