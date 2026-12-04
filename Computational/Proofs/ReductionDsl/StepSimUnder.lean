/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimTwoStage -- proof-setup: allow-public-import

/-!
# Forgetful Simulation Modulo a Target Interpretation `φ`

Generalizes `StepSim.ForgetSim` and `StepSimTwoStage.TwoStageForgetSim` so that step equalities
only need to hold after the target-side queries are interpreted by a fixed
`φ : QueryImpl T (OracleComp T')` (`simulateQ φ`). Typical use: `φ` answers stateless primitive
queries purely, so two reductions that compute the same primitive values at different program
points (e.g. hoisted vs per-iteration `pow8`) become step-equal.

The `forget` map relates the states as in `StepSim`; invariant preservation is still stated over
the support of the un-interpreted step (which contains the support of the interpreted one).

The absorption lemma `simulateQ_simulateQ_of_absorb` lets every challenger `impl` with
`simulateQ impl (φ q) = impl q` consume the `φ`-level equalities.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (
  Sig Ty Comp Ops Iface GameCodec Mid
  handlerImpl CostedReduction runFuel TwoStageCostedReduction
)
open Computational.Proofs.ReductionDsl.StepSim (
  isGamePred bumpPred decPred
  isQueryBoundP_coin_byPred isQueryBoundP_game_byPred bumpPred_add_decPred_le
  bind_congr_support mem_support_simulateQ
)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (forgetPreOut forgetMid MidSimInv)

namespace Computational.Proofs.ReductionDsl.StepSimUnder

section Absorb

/-- If `impl` absorbs `φ` pointwise, then `simulateQ impl ∘ simulateQ φ = simulateQ impl`. -/
theorem simulateQ_simulateQ_of_absorb {ι₁ : Type} {T₁ : OracleSpec.{0} ι₁}
    {m : Type → Type*} [Monad m] [LawfulMonad m]
    (φ : QueryImpl T₁ (OracleComp T₁)) (impl : QueryImpl T₁ m)
    (h : ∀ q, simulateQ impl (φ q) = impl q) {α : Type} (oa : OracleComp T₁ α) :
    simulateQ impl (simulateQ φ oa) = simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q mx ih =>
    simp only [simulateQ_bind, ih, simulateQ_spec_query, h]

end Absorb

section OneStage

variable {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
  {G : OracleSpec κ} {C : GameCodec S G}
  {rIn aIn aOut out : Ty S}
  {ι' : Type} {T' : OracleSpec ι'} (φ : QueryImpl T (OracleComp T'))

/-- `simulateQ_handlerImpl_forget` with step equalities modulo `simulateQ φ`. -/
theorem simulateQ_handlerImpl_forget_under
    {σ' σ : Ty S}
    (h' : Comp O I [σ', C.Q] (.prod C.R σ'))
    (h : Comp O I [σ, C.Q] (.prod C.R σ))
    (forget : σ'.denote → σ.denote)
    {m : ℕ} (P : Fin m → κ → Prop) [∀ j, DecidablePred (P j)] (B : Fin m → ℕ)
    (Inv : (Fin m → ℕ) → σ'.denote → Prop)
    (hStep : ∀ (c : Fin m → ℕ) (s' : σ'.denote) (t : κ),
      (∀ j, c j ≤ B j) →
      (∀ j, P j t → c j + 1 ≤ B j) →
      Inv c s' →
      simulateQ φ (Prod.map id forget <$> h'.eval (.cons s' (.cons (C.qenc t) .nil))) =
        simulateQ φ (h.eval (.cons (forget s') (.cons (C.qenc t) .nil))) ∧
      ∀ p ∈ support (h'.eval (.cons s' (.cons (C.qenc t) .nil))),
        Inv (bumpPred P c t) p.2)
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (c qRem : Fin m → ℕ),
      (∀ j, oa.IsQueryBoundP (isGamePred (G := G) (P j)) (qRem j)) →
      (∀ j, c j + qRem j ≤ B j) →
      ∀ (s' : σ'.denote), Inv c s' →
        simulateQ φ (Prod.map id forget <$> ((simulateQ (handlerImpl (C := C) h') oa).run s')) =
          simulateQ φ ((simulateQ (handlerImpl (C := C) h) oa).run (forget s')) ∧
        ∀ bs' ∈ support ((simulateQ (handlerImpl (C := C) h') oa).run s'),
          ∃ c', (∀ j, c' j ≤ B j) ∧ Inv c' bs'.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c qRem _ hc s' hInv
    refine ⟨by simp [simulateQ_pure], ?_⟩
    intro bs' hbs'
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hbs'
    subst hbs'
    exact ⟨c, fun j => Nat.le_trans (Nat.le_add_right _ _) (hc j), hInv⟩
  | query_bind q mx ih =>
    intro c qRem hA hc s' hInv
    cases q with
    | inl num =>
      have hcont := isQueryBoundP_coin_byPred hA
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, handlerImpl, StateT.run_bind, StateT.run_lift, map_bind,
        bind_assoc, pure_bind, id_eq]
      refine ⟨?_, ?_⟩
      · rw [simulateQ_bind, simulateQ_bind]
        exact bind_congr fun u => (ih u c qRem (hcont u) hc s' hInv).1
      · intro bs' hbs'
        rw [mem_support_bind_iff] at hbs'
        obtain ⟨u, -, hbs'⟩ := hbs'
        exact (ih u c qRem (hcont u) hc s' hInv).2 bs' hbs'
    | inr t =>
      obtain ⟨hpos, hcont⟩ := isQueryBoundP_game_byPred hA
      have hcB : ∀ j, c j ≤ B j := fun j => Nat.le_trans (Nat.le_add_right _ _) (hc j)
      have hroom : ∀ j, P j t → c j + 1 ≤ B j := fun j hp => by
        have := hc j; have := hpos j hp; omega
      have hc' : ∀ j, bumpPred P c t j + decPred P qRem t j ≤ B j :=
        bumpPred_add_decPred_le P hc hpos
      obtain ⟨hEq, hPres⟩ := hStep c s' t hcB hroom hInv
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, handlerImpl, StateT.run_bind, StateT.run_mk, map_bind, bind_assoc,
        pure_bind, id_eq]
      refine ⟨?_, ?_⟩
      · rw [simulateQ_bind, simulateQ_bind, ← hEq, simulateQ_map, bind_map_left]
        refine bind_congr_support _ _ _ fun p hp => ?_
        have hp' := mem_support_simulateQ φ _ hp
        dsimp only [Prod.map, id_eq]
        exact (ih (C.rdec t p.1) (bumpPred P c t) (decPred P qRem t)
          (hcont (C.rdec t p.1)) hc' p.2 (hPres p hp')).1
      · intro bs' hbs'
        rw [mem_support_bind_iff] at hbs'
        obtain ⟨p, hp, hbs'⟩ := hbs'
        exact (ih (C.rdec t p.1) (bumpPred P c t) (decPred P qRem t)
          (hcont (C.rdec t p.1)) hc' p.2 (hPres p hp)).2 bs' hbs'

/-- Step-simulation obligations modulo `simulateQ φ` for one-stage `CostedReduction`s. -/
structure ForgetSimUnder
    (R' R : CostedReduction O I G C rIn aIn aOut out)
    (forget : R'.σ.denote → R.σ.denote)
    {m : ℕ} (P : Fin m → κ → Prop) [∀ j, DecidablePred (P j)] (B : Fin m → ℕ)
    (x : rIn.denote)
    (Inv : (Fin m → ℕ) → R'.σ.denote → Prop) : Prop where
  hInit :
    simulateQ φ (Prod.map id forget <$> R'.init.eval (.cons x .nil)) =
      simulateQ φ (R.init.eval (.cons x .nil)) ∧
    ∀ as' ∈ support (R'.init.eval (.cons x .nil)), Inv 0 as'.2
  hHandle : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (t : κ),
    (∀ j, c j ≤ B j) →
    (∀ j, P j t → c j + 1 ≤ B j) →
    Inv c s' →
    simulateQ φ (Prod.map id forget <$> R'.handle.eval (.cons s' (.cons (C.qenc t) .nil))) =
      simulateQ φ (R.handle.eval (.cons (forget s') (.cons (C.qenc t) .nil))) ∧
    ∀ p ∈ support (R'.handle.eval (.cons s' (.cons (C.qenc t) .nil))),
      Inv (bumpPred P c t) p.2
  hFinish : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (b : aOut.denote),
    (∀ j, c j ≤ B j) →
    Inv c s' →
    simulateQ φ (R'.finish.eval (.cons s' (.cons b .nil))) =
      simulateQ φ (R.finish.eval (.cons (forget s') (.cons b .nil)))

/-- `ForgetSimUnder` yields `simulateQ φ (R'.eval A x) = simulateQ φ (R.eval A x)` for every
`(P, B)`-bounded adversary. -/
theorem ForgetSimUnder.eval_eq
    {R' R : CostedReduction O I G C rIn aIn aOut out}
    {forget : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ}
    {x : rIn.denote}
    {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    (hSim : ForgetSimUnder φ R' R forget P B x Inv)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hA : ∀ a j, (A a).IsQueryBoundP (isGamePred (G := G) (P j)) (B j)) :
    simulateQ φ (R'.eval A x) = simulateQ φ (R.eval A x) := by
  unfold CostedReduction.eval CostedReduction.impl
  rw [simulateQ_bind, simulateQ_bind, ← hSim.hInit.1, simulateQ_map, bind_map_left]
  refine bind_congr_support _ _ _ fun as' has' => ?_
  have has'' := mem_support_simulateQ φ _ has'
  have hRun := simulateQ_handlerImpl_forget_under φ R'.handle R.handle forget P B Inv
    hSim.hHandle (A as'.1) 0 B (hA as'.1) (fun j => by simp) as'.2 (hSim.hInit.2 as' has'')
  dsimp only [Prod.map, id_eq]
  rw [simulateQ_bind, simulateQ_bind, ← hRun.1, simulateQ_map, bind_map_left]
  refine bind_congr_support _ _ _ fun bs' hbs' => ?_
  obtain ⟨c', hc', hInv'⟩ := hRun.2 bs' (mem_support_simulateQ φ _ hbs')
  exact hSim.hFinish c' bs'.2 bs'.1 hc' hInv'

/-- Challenger-level corollary: any `impl` absorbing `φ` sees equal one-stage evaluations. -/
theorem ForgetSimUnder.simulateQ_eval_eq
    {φ : QueryImpl T (OracleComp T)}
    {R' R : CostedReduction O I G C rIn aIn aOut out}
    {forget : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ}
    {x : rIn.denote}
    {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    (hSim : ForgetSimUnder φ R' R forget P B x Inv)
    {mm : Type → Type} [Monad mm] [LawfulMonad mm] (impl : QueryImpl T mm)
    (hAbs : ∀ q, simulateQ impl (φ q) = impl q)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hA : ∀ a j, (A a).IsQueryBoundP (isGamePred (G := G) (P j)) (B j)) :
    simulateQ impl (R'.eval A x) = simulateQ impl (R.eval A x) := by
  rw [← simulateQ_simulateQ_of_absorb φ impl hAbs (R'.eval A x),
    ← simulateQ_simulateQ_of_absorb φ impl hAbs (R.eval A x),
    hSim.eval_eq φ A hA]

end OneStage

section TwoStage

variable {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
  {G : OracleSpec κ} {C : GameCodec S G}
  {rIn aIn aOut ch rIn2 out : Ty S}
  {ι' : Type} {T' : OracleSpec ι'} (φ : QueryImpl T (OracleComp T'))

/-- `runFuel_forget` with step equalities modulo `simulateQ φ`. -/
theorem runFuel_forget_under
    {σ' σ : Ty S}
    (h' : Comp O I [σ', C.Q] (.prod C.R σ'))
    (h : Comp O I [σ, C.Q] (.prod C.R σ))
    (forgetσ : σ'.denote → σ.denote)
    {m : ℕ} (P : Fin m → κ → Prop) [∀ j, DecidablePred (P j)] (B : Fin m → ℕ)
    (Inv : (Fin m → ℕ) → σ'.denote → Prop)
    (hStep : ∀ (c : Fin m → ℕ) (s' : σ'.denote) (t : κ),
      (∀ j, c j ≤ B j) →
      (∀ j, P j t → c j + 1 ≤ B j) →
      Inv c s' →
      simulateQ φ (Prod.map id forgetσ <$> h'.eval (.cons s' (.cons (C.qenc t) .nil))) =
        simulateQ φ (h.eval (.cons (forgetσ s') (.cons (C.qenc t) .nil))) ∧
      ∀ p ∈ support (h'.eval (.cons s' (.cons (C.qenc t) .nil))),
        Inv (bumpPred P c t) p.2)
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    ∀ (c qRem : Fin m → ℕ),
      (∀ j, oa.IsQueryBoundP (isGamePred (G := G) (P j)) (qRem j)) →
      (∀ j, c j + qRem j ≤ B j) →
      ∀ (fuel : ℕ) (s' : σ'.denote), Inv c s' →
        simulateQ φ (Prod.map id forgetσ <$> runFuel (C := C) h' dflt oa fuel s') =
          simulateQ φ (runFuel (C := C) h dflt oa fuel (forgetσ s')) ∧
        ∀ bs' ∈ support (runFuel (C := C) h' dflt oa fuel s'),
          ∃ c', (∀ j, c' j ≤ B j) ∧ Inv c' bs'.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c qRem _ hc fuel s' hInv
    refine ⟨by simp [runFuel], ?_⟩
    intro bs' hbs'
    simp only [runFuel, construct_pure, support_pure, Set.mem_singleton_iff] at hbs'
    subst hbs'
    exact ⟨c, fun j => Nat.le_trans (Nat.le_add_right _ _) (hc j), hInv⟩
  | query_bind q mx ih =>
    intro c qRem hA hc fuel s' hInv
    cases q with
    | inl num =>
      have hcont := isQueryBoundP_coin_byPred hA
      simp only [runFuel, construct_query_bind, map_bind]
      refine ⟨?_, ?_⟩
      · rw [simulateQ_bind, simulateQ_bind]
        exact bind_congr fun u => (ih u c qRem (hcont u) hc fuel s' hInv).1
      · intro bs' hbs'
        rw [mem_support_bind_iff] at hbs'
        obtain ⟨u, -, hbs'⟩ := hbs'
        exact (ih u c qRem (hcont u) hc fuel s' hInv).2 bs' hbs'
    | inr t =>
      cases fuel with
      | zero =>
        simp only [runFuel, construct_query_bind, map_pure]
        refine ⟨rfl, ?_⟩
        intro bs' hbs'
        simp only [support_pure, Set.mem_singleton_iff] at hbs'
        subst hbs'
        exact ⟨c, fun j => Nat.le_trans (Nat.le_add_right _ _) (hc j), hInv⟩
      | succ f =>
        obtain ⟨hpos, hcont⟩ := isQueryBoundP_game_byPred hA
        have hcB : ∀ j, c j ≤ B j := fun j => Nat.le_trans (Nat.le_add_right _ _) (hc j)
        have hroom : ∀ j, P j t → c j + 1 ≤ B j := fun j hp => by
          have := hc j; have := hpos j hp; omega
        have hc' : ∀ j, bumpPred P c t j + decPred P qRem t j ≤ B j :=
          bumpPred_add_decPred_le P hc hpos
        obtain ⟨hEq, hPres⟩ := hStep c s' t hcB hroom hInv
        simp only [runFuel, construct_query_bind, map_bind]
        refine ⟨?_, ?_⟩
        · rw [simulateQ_bind, simulateQ_bind, ← hEq, simulateQ_map, bind_map_left]
          refine bind_congr_support _ _ _ fun p hp => ?_
          exact (ih (C.rdec t p.1) (bumpPred P c t) (decPred P qRem t)
            (hcont (C.rdec t p.1)) hc' f p.2 (hPres p (mem_support_simulateQ φ _ hp))).1
        · intro bs' hbs'
          rw [mem_support_bind_iff] at hbs'
          obtain ⟨p, hp, hbs'⟩ := hbs'
          exact (ih (C.rdec t p.1) (bumpPred P c t) (decPred P qRem t)
            (hcont (C.rdec t p.1)) hc' f p.2 (hPres p hp)).2 bs' hbs'

/-- `twoStage_run1_forget` with step equalities modulo `simulateQ φ`. -/
theorem twoStage_run1_forget_under
    (R' R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (forgetπ : R'.π.denote → R.π.denote)
    (forgetσ : R'.σ.denote → R.σ.denote)
    {m : ℕ} (P : Fin m → κ → Prop) [∀ j, DecidablePred (P j)] (B : Fin m → ℕ)
    (Inv : (Fin m → ℕ) → R'.σ.denote → Prop)
    (InvPause : (Fin m → ℕ) → R'.π.denote → R'.σ.denote → Prop)
    (hPre : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (t : κ),
      (∀ j, c j ≤ B j) →
      (∀ j, P j t → c j + 1 ≤ B j) →
      Inv c s' →
      simulateQ φ (forgetPreOut forgetπ forgetσ <$>
          R'.handlePre.eval (.cons s' (.cons (C.qenc t) .nil))) =
        simulateQ φ (R.handlePre.eval (.cons (forgetσ s') (.cons (C.qenc t) .nil))) ∧
      (∀ v s'₁, .inl (v, s'₁) ∈ support (R'.handlePre.eval (.cons s' (.cons (C.qenc t) .nil))) →
        Inv (bumpPred P c t) s'₁) ∧
      (∀ c_out p' s'₁,
        .inr (c_out, p', s'₁) ∈ support (R'.handlePre.eval (.cons s' (.cons (C.qenc t) .nil))) →
        InvPause (bumpPred P c t) p' s'₁))
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    ∀ (c qRem : Fin m → ℕ),
      (∀ j, oa.IsQueryBoundP (isGamePred (G := G) (P j)) (qRem j)) →
      (∀ j, c j + qRem j ≤ B j) →
      ∀ (fuel : ℕ) (s' : R'.σ.denote), Inv c s' →
        simulateQ φ (forgetMid (G := G) forgetπ forgetσ <$> R'.run1 dflt oa fuel s') =
          simulateQ φ (R.run1 dflt oa fuel (forgetσ s')) ∧
        ∀ m' ∈ support (R'.run1 dflt oa fuel s'), MidSimInv P B Inv InvPause m' := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c qRem _ hc fuel s' hInv
    refine ⟨by simp [TwoStageCostedReduction.run1, forgetMid], ?_⟩
    intro m' hm'
    simp only [TwoStageCostedReduction.run1, construct_pure, support_pure,
      Set.mem_singleton_iff] at hm'
    subst hm'
    exact ⟨c, fun j => Nat.le_trans (Nat.le_add_right _ _) (hc j), hInv⟩
  | query_bind q mx ih =>
    intro c qRem hA hc fuel s' hInv
    cases q with
    | inl num =>
      have hcont := isQueryBoundP_coin_byPred hA
      simp only [TwoStageCostedReduction.run1, construct_query_bind, map_bind]
      refine ⟨?_, ?_⟩
      · rw [simulateQ_bind, simulateQ_bind]
        exact bind_congr fun u => (ih u c qRem (hcont u) hc fuel s' hInv).1
      · intro m' hm'
        rw [mem_support_bind_iff] at hm'
        obtain ⟨u, -, hm'⟩ := hm'
        exact (ih u c qRem (hcont u) hc fuel s' hInv).2 m' hm'
    | inr t =>
      cases fuel with
      | zero =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, map_pure, forgetMid]
        refine ⟨trivial, ?_⟩
        intro m' hm'
        simp only [support_pure, Set.mem_singleton_iff] at hm'
        subst hm'
        exact ⟨c, fun j => Nat.le_trans (Nat.le_add_right _ _) (hc j), hInv⟩
      | succ f =>
        obtain ⟨hpos, hcont⟩ := isQueryBoundP_game_byPred hA
        have hcB : ∀ j, c j ≤ B j := fun j => Nat.le_trans (Nat.le_add_right _ _) (hc j)
        have hroom : ∀ j, P j t → c j + 1 ≤ B j := fun j hp => by
          have := hc j; have := hpos j hp; omega
        have hc' : ∀ j, bumpPred P c t j + decPred P qRem t j ≤ B j :=
          bumpPred_add_decPred_le P hc hpos
        obtain ⟨hEq, hPresL, hPresR⟩ := hPre c s' t hcB hroom hInv
        simp only [TwoStageCostedReduction.run1, construct_query_bind, map_bind]
        refine ⟨?_, ?_⟩
        · rw [simulateQ_bind, simulateQ_bind, ← hEq, simulateQ_map, bind_map_left]
          refine bind_congr_support _ _ _ fun res hres => ?_
          have hres' := mem_support_simulateQ φ _ hres
          rcases res with ⟨v, s'₁⟩ | ⟨c_out, p', s'₁⟩
          · exact (ih (C.rdec t v) (bumpPred P c t) (decPred P qRem t)
              (hcont (C.rdec t v)) hc' f s'₁ (hPresL v s'₁ hres')).1
          · simp [forgetPreOut, forgetMid]
        · intro m' hm'
          rw [mem_support_bind_iff] at hm'
          obtain ⟨res, hres, hm'⟩ := hm'
          rcases res with ⟨v, s'₁⟩ | ⟨c_out, p', s'₁⟩
          · exact (ih (C.rdec t v) (bumpPred P c t) (decPred P qRem t)
              (hcont (C.rdec t v)) hc' f s'₁ (hPresL v s'₁ hres)).2 m' hm'
          · simp only [support_pure, Set.mem_singleton_iff] at hm'
            subst hm'
            exact ⟨bumpPred P c t, decPred P qRem t, hc', hPresR c_out p' s'₁ hres, hcont⟩

/-- Step-simulation obligations modulo `simulateQ φ` for `TwoStageCostedReduction`s. -/
structure TwoStageForgetSimUnder
    (R' R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (forgetπ : R'.π.denote → R.π.denote)
    (forgetσ : R'.σ.denote → R.σ.denote)
    {m : ℕ} (P : Fin m → κ → Prop) [∀ j, DecidablePred (P j)] (B : Fin m → ℕ)
    (x : rIn.denote)
    (Inv : (Fin m → ℕ) → R'.σ.denote → Prop)
    (InvPause : (Fin m → ℕ) → R'.π.denote → R'.σ.denote → Prop) : Prop where
  hInit :
    simulateQ φ (Prod.map id forgetσ <$> R'.init.eval (.cons x .nil)) =
      simulateQ φ (R.init.eval (.cons x .nil)) ∧
    ∀ as' ∈ support (R'.init.eval (.cons x .nil)), Inv 0 as'.2
  hPre : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (t : κ),
    (∀ j, c j ≤ B j) → (∀ j, P j t → c j + 1 ≤ B j) → Inv c s' →
    simulateQ φ (forgetPreOut forgetπ forgetσ <$>
        R'.handlePre.eval (.cons s' (.cons (C.qenc t) .nil))) =
      simulateQ φ (R.handlePre.eval (.cons (forgetσ s') (.cons (C.qenc t) .nil))) ∧
    (∀ v s'₁, .inl (v, s'₁) ∈ support (R'.handlePre.eval (.cons s' (.cons (C.qenc t) .nil))) →
      Inv (bumpPred P c t) s'₁) ∧
    (∀ c_out p' s'₁,
      .inr (c_out, p', s'₁) ∈ support (R'.handlePre.eval (.cons s' (.cons (C.qenc t) .nil))) →
      InvPause (bumpPred P c t) p' s'₁)
  hChDone : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (b : aOut.denote),
    (∀ j, c j ≤ B j) → Inv c s' →
    simulateQ φ (R'.chDone.eval (.cons s' (.cons b .nil))) =
      simulateQ φ (R.chDone.eval (.cons (forgetσ s') (.cons b .nil)))
  hResume : ∀ (c : Fin m → ℕ) (p' : R'.π.denote) (s' : R'.σ.denote) (y : rIn2.denote),
    (∀ j, c j ≤ B j) → InvPause c p' s' →
    simulateQ φ (Prod.map id forgetσ <$> R'.resume.eval (.cons s' (.cons p' (.cons y .nil)))) =
      simulateQ φ (R.resume.eval (.cons (forgetσ s') (.cons (forgetπ p') (.cons y .nil)))) ∧
    ∀ vs' ∈ support (R'.resume.eval (.cons s' (.cons p' (.cons y .nil)))),
      Inv c vs'.2
  hPost : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (t : κ),
    (∀ j, c j ≤ B j) → (∀ j, P j t → c j + 1 ≤ B j) → Inv c s' →
    simulateQ φ (Prod.map id forgetσ <$> R'.handlePost.eval (.cons s' (.cons (C.qenc t) .nil))) =
      simulateQ φ (R.handlePost.eval (.cons (forgetσ s') (.cons (C.qenc t) .nil))) ∧
    ∀ p ∈ support (R'.handlePost.eval (.cons s' (.cons (C.qenc t) .nil))),
      Inv (bumpPred P c t) p.2
  hFinish : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (b : aOut.denote) (y : rIn2.denote),
    (∀ j, c j ≤ B j) → Inv c s' →
    simulateQ φ (R'.finish.eval (.cons s' (.cons b (.cons y .nil)))) =
      simulateQ φ (R.finish.eval (.cons (forgetσ s') (.cons b (.cons y .nil))))

variable {φ}

/-- Stage-1 `eval1` simulation modulo `φ`, with `MidSimInv` on the un-interpreted support. -/
theorem TwoStageForgetSimUnder.eval1_eq
    {R' R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out}
    {forgetπ : R'.π.denote → R.π.denote}
    {forgetσ : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ}
    {x : rIn.denote}
    {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    {InvPause : (Fin m → ℕ) → R'.π.denote → R'.σ.denote → Prop}
    (hSim : TwoStageForgetSimUnder φ R' R forgetπ forgetσ P B x Inv InvPause)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hA : ∀ a j, (A a).IsQueryBoundP (isGamePred (G := G) (P j)) (B j))
    (fuel1 : ℕ) (dflt : aOut.denote) :
    simulateQ φ (Prod.map id (forgetMid (G := G) forgetπ forgetσ) <$> R'.eval1 A x fuel1 dflt) =
      simulateQ φ (R.eval1 A x fuel1 dflt) ∧
    ∀ cm' ∈ support (R'.eval1 A x fuel1 dflt), MidSimInv P B Inv InvPause cm'.2 := by
  unfold TwoStageCostedReduction.eval1
  refine ⟨?_, ?_⟩
  · rw [map_bind, simulateQ_bind, simulateQ_bind, ← hSim.hInit.1, simulateQ_map, bind_map_left]
    refine bind_congr_support _ _ _ fun as' has' => ?_
    have has'' := mem_support_simulateQ φ _ has'
    have hRun1 := twoStage_run1_forget_under φ R' R forgetπ forgetσ P B Inv InvPause hSim.hPre
      dflt (A as'.1) 0 B (hA as'.1) (fun j => by simp) fuel1 as'.2 (hSim.hInit.2 as' has'')
    dsimp only [Prod.map, id_eq]
    rw [map_bind, simulateQ_bind, simulateQ_bind, ← hRun1.1, simulateQ_map, bind_map_left]
    refine bind_congr_support _ _ _ fun m' hm' => ?_
    have hMid := hRun1.2 m' (mem_support_simulateQ φ _ hm')
    cases m' with
    | done b s' =>
      obtain ⟨c', hc', hInv'⟩ := hMid
      simp only [forgetMid, map_bind, map_pure, Prod.map, id_eq]
      rw [simulateQ_bind, simulateQ_bind, hSim.hChDone c' s' b hc' hInv']
    | paused t c_out p' s' cont =>
      simp [forgetMid, Prod.map]
  · intro cm' hcm'
    rw [mem_support_bind_iff] at hcm'
    obtain ⟨as', has', hcm'⟩ := hcm'
    rw [mem_support_bind_iff] at hcm'
    obtain ⟨m', hm', hcm'⟩ := hcm'
    have hMid := (twoStage_run1_forget_under φ R' R forgetπ forgetσ P B Inv InvPause hSim.hPre
      dflt (A as'.1) 0 B (hA as'.1) (fun j => by simp) fuel1 as'.2
        (hSim.hInit.2 as' has')).2 m' hm'
    cases m' with
    | done b s' =>
      rw [mem_support_bind_iff] at hcm'
      obtain ⟨c_out, -, hcm'⟩ := hcm'
      simp only [support_pure, Set.mem_singleton_iff] at hcm'
      subst hcm'
      exact hMid
    | paused t c_out p' s' cont =>
      simp only [support_pure, Set.mem_singleton_iff] at hcm'
      subst hcm'
      exact hMid

/-- Stage-2 `eval2` simulation modulo `φ` from any `Mid` satisfying `MidSimInv`. -/
theorem TwoStageForgetSimUnder.eval2_eq
    {R' R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out}
    {forgetπ : R'.π.denote → R.π.denote}
    {forgetσ : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ}
    {x : rIn.denote}
    {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    {InvPause : (Fin m → ℕ) → R'.π.denote → R'.σ.denote → Prop}
    (hSim : TwoStageForgetSimUnder φ R' R forgetπ forgetσ P B x Inv InvPause)
    (m' : Mid G aOut.denote R'.π.denote R'.σ.denote ch.denote)
    (hm' : MidSimInv P B Inv InvPause m')
    (y : rIn2.denote) (fuel2 : ℕ) (dflt : aOut.denote) :
    simulateQ φ (R'.eval2 m' y fuel2 dflt) =
      simulateQ φ (R.eval2 (forgetMid (G := G) forgetπ forgetσ m') y fuel2 dflt) := by
  unfold TwoStageCostedReduction.eval2
  cases m' with
  | done b s' =>
    obtain ⟨c', hc', hInv'⟩ := hm'
    simp only [forgetMid, pure_bind]
    exact hSim.hFinish c' s' b y hc' hInv'
  | paused t c_out p' s' cont =>
    obtain ⟨c', qRem, hc', hInvP, hcont⟩ := hm'
    have hcB : ∀ j, c' j ≤ B j := fun j => Nat.le_trans (Nat.le_add_right _ _) (hc' j)
    obtain ⟨hResEq, hResPres⟩ := hSim.hResume c' p' s' y hcB hInvP
    simp only [forgetMid]
    rw [simulateQ_bind, simulateQ_bind, ← hResEq, simulateQ_map, bind_map_left]
    refine bind_congr_support _ _ _ fun vs' hvs' => ?_
    have hvs'' := mem_support_simulateQ φ _ hvs'
    have hRun2 := runFuel_forget_under φ R'.handlePost R.handlePost forgetσ P B Inv hSim.hPost
      dflt (cont (C.rdec t vs'.1)) c' qRem (hcont (C.rdec t vs'.1)) hc' fuel2 vs'.2
      (hResPres vs' hvs'')
    dsimp only [Prod.map, id_eq]
    rw [simulateQ_bind, simulateQ_bind, ← hRun2.1, simulateQ_map, bind_map_left]
    refine bind_congr_support _ _ _ fun bs' hbs' => ?_
    obtain ⟨c₂, hc₂, hInv₂⟩ := hRun2.2 bs' (mem_support_simulateQ φ _ hbs')
    exact hSim.hFinish c₂ bs'.2 bs'.1 y hc₂ hInv₂

/-- Two-stage experiment equality for every challenger `impl` absorbing `φ` (the analogue of
`twoStage_simulateQ_eval_bind_eq_of_forgetSim`). -/
theorem TwoStageForgetSimUnder.simulateQ_eval_bind_eq
    {φ : QueryImpl T (OracleComp T)}
    {ι'' : Type} {T'' : OracleSpec ι''} {β : Type}
    (impl : QueryImpl T (OracleComp T''))
    (hAbs : ∀ q, simulateQ impl (φ q) = impl q)
    {R' R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out}
    {forgetπ : R'.π.denote → R.π.denote}
    {forgetσ : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ}
    {x : rIn.denote}
    {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    {InvPause : (Fin m → ℕ) → R'.π.denote → R'.σ.denote → Prop}
    (hSim : TwoStageForgetSimUnder φ R' R forgetπ forgetσ P B x Inv InvPause)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hA : ∀ a j, (A a).IsQueryBoundP (isGamePred (G := G) (P j)) (B j))
    (fuel1 fuel2 : ℕ) (dflt : aOut.denote)
    (chall : ch.denote → (rIn2.denote → OracleComp T'' out.denote) → OracleComp T'' β) :
    (simulateQ impl (R'.eval1 A x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y => simulateQ impl (R'.eval2 cm.2 y fuel2 dflt))) =
    (simulateQ impl (R.eval1 A x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y => simulateQ impl (R.eval2 cm.2 y fuel2 dflt))) := by
  have h1 := hSim.eval1_eq A hA fuel1 dflt
  have hR : simulateQ impl (R.eval1 A x fuel1 dflt) =
      Prod.map id (forgetMid (G := G) forgetπ forgetσ) <$>
        simulateQ impl (R'.eval1 A x fuel1 dflt) := by
    rw [← simulateQ_simulateQ_of_absorb φ impl hAbs (R.eval1 A x fuel1 dflt),
      ← h1.1, simulateQ_simulateQ_of_absorb φ impl hAbs, simulateQ_map]
  rw [hR, bind_map_left]
  refine bind_congr_support _ _ _ fun cm' hcm' => ?_
  have hcm'_supp : cm' ∈ support (R'.eval1 A x fuel1 dflt) :=
    mem_support_simulateQ impl (R'.eval1 A x fuel1 dflt) hcm'
  dsimp only [Prod.map, id_eq]
  congr 1
  funext y
  rw [← simulateQ_simulateQ_of_absorb φ impl hAbs (R'.eval2 cm'.2 y fuel2 dflt),
    hSim.eval2_eq cm'.2 (h1.2 cm' hcm'_supp) y fuel2 dflt,
    simulateQ_simulateQ_of_absorb φ impl hAbs]

end TwoStage

end Computational.Proofs.ReductionDsl.StepSimUnder
