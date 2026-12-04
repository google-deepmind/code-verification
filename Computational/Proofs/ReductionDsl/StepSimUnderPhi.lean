/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import

/-!
# Forgetful Simulation Modulo `φ`, with `φ`-Interpreted Invariants

`StepSimUnder.ForgetSimUnder` asks for invariant preservation on the support of the
*un-interpreted* step. That is too strong when the target state stores answers of queries that `φ`
answers deterministically (e.g. hoisted `pow8` values kept in a shadow): the raw support allows any
answer, and only the `φ`-interpreted support satisfies "stored value = `φ`-answer".

`ForgetSimUnderPhi` states every invariant obligation over the support of `simulateQ φ (·)`
(a subset of the raw support, `StepSim.mem_support_simulateQ`), so every `ForgetSimUnder` instance
is a `ForgetSimUnderPhi` instance (`ForgetSimUnder.toPhi`). It yields the same
`simulateQ φ`-equalities and challenger corollary.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Comp Ops Iface GameCodec handlerImpl CostedReduction)
open Computational.Proofs.ReductionDsl.StepSim (
  isGamePred bumpPred decPred
  isQueryBoundP_coin_byPred isQueryBoundP_game_byPred bumpPred_add_decPred_le
  bind_congr_support mem_support_simulateQ
)
open Computational.Proofs.ReductionDsl.StepSimUnder (ForgetSimUnder simulateQ_simulateQ_of_absorb)

namespace Computational.Proofs.ReductionDsl.StepSimUnderPhi

section OneStage

variable {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
  {G : OracleSpec κ} {C : GameCodec S G}
  {rIn aIn aOut out : Ty S}
  {ι' : Type} {T' : OracleSpec ι'} (φ : QueryImpl T (OracleComp T'))

/-- `StepSimUnder.simulateQ_handlerImpl_forget_under` with invariants on `φ`-interpreted supports. -/
theorem simulateQ_handlerImpl_forget_underPhi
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
      ∀ p ∈ support (simulateQ φ (h'.eval (.cons s' (.cons (C.qenc t) .nil)))),
        Inv (bumpPred P c t) p.2)
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (c qRem : Fin m → ℕ),
      (∀ j, oa.IsQueryBoundP (isGamePred (G := G) (P j)) (qRem j)) →
      (∀ j, c j + qRem j ≤ B j) →
      ∀ (s' : σ'.denote), Inv c s' →
        simulateQ φ (Prod.map id forget <$> ((simulateQ (handlerImpl (C := C) h') oa).run s')) =
          simulateQ φ ((simulateQ (handlerImpl (C := C) h) oa).run (forget s')) ∧
        ∀ bs' ∈ support (simulateQ φ ((simulateQ (handlerImpl (C := C) h') oa).run s')),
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
        rw [simulateQ_bind, mem_support_bind_iff] at hbs'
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
        dsimp only [Prod.map, id_eq]
        exact (ih (C.rdec t p.1) (bumpPred P c t) (decPred P qRem t)
          (hcont (C.rdec t p.1)) hc' p.2 (hPres p hp)).1
      · intro bs' hbs'
        rw [simulateQ_bind, mem_support_bind_iff] at hbs'
        obtain ⟨p, hp, hbs'⟩ := hbs'
        exact (ih (C.rdec t p.1) (bumpPred P c t) (decPred P qRem t)
          (hcont (C.rdec t p.1)) hc' p.2 (hPres p hp)).2 bs' hbs'

/-- `ForgetSimUnder` with invariants on `φ`-interpreted supports. -/
structure ForgetSimUnderPhi
    (R' R : CostedReduction O I G C rIn aIn aOut out)
    (forget : R'.σ.denote → R.σ.denote)
    {m : ℕ} (P : Fin m → κ → Prop) [∀ j, DecidablePred (P j)] (B : Fin m → ℕ)
    (x : rIn.denote)
    (Inv : (Fin m → ℕ) → R'.σ.denote → Prop) : Prop where
  hInit :
    simulateQ φ (Prod.map id forget <$> R'.init.eval (.cons x .nil)) =
      simulateQ φ (R.init.eval (.cons x .nil)) ∧
    ∀ as' ∈ support (simulateQ φ (R'.init.eval (.cons x .nil))), Inv 0 as'.2
  hHandle : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (t : κ),
    (∀ j, c j ≤ B j) →
    (∀ j, P j t → c j + 1 ≤ B j) →
    Inv c s' →
    simulateQ φ (Prod.map id forget <$> R'.handle.eval (.cons s' (.cons (C.qenc t) .nil))) =
      simulateQ φ (R.handle.eval (.cons (forget s') (.cons (C.qenc t) .nil))) ∧
    ∀ p ∈ support (simulateQ φ (R'.handle.eval (.cons s' (.cons (C.qenc t) .nil)))),
      Inv (bumpPred P c t) p.2
  hFinish : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (b : aOut.denote),
    (∀ j, c j ≤ B j) →
    Inv c s' →
    simulateQ φ (R'.finish.eval (.cons s' (.cons b .nil))) =
      simulateQ φ (R.finish.eval (.cons (forget s') (.cons b .nil)))

/-- Every raw-support `ForgetSimUnder` is a `ForgetSimUnderPhi`. -/
theorem _root_.Computational.Proofs.ReductionDsl.StepSimUnder.ForgetSimUnder.toPhi
    {R' R : CostedReduction O I G C rIn aIn aOut out}
    {forget : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ}
    {x : rIn.denote} {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    (hSim : ForgetSimUnder φ R' R forget P B x Inv) :
    ForgetSimUnderPhi φ R' R forget P B x Inv where
  hInit := ⟨hSim.hInit.1, fun as' h => hSim.hInit.2 as' (mem_support_simulateQ φ _ h)⟩
  hHandle c s' t hc hr hI :=
    ⟨(hSim.hHandle c s' t hc hr hI).1,
      fun p hp => (hSim.hHandle c s' t hc hr hI).2 p (mem_support_simulateQ φ _ hp)⟩
  hFinish := hSim.hFinish

/-- `ForgetSimUnderPhi` yields `simulateQ φ (R'.eval A x) = simulateQ φ (R.eval A x)` for every
`(P, B)`-bounded adversary. -/
theorem ForgetSimUnderPhi.eval_eq
    {R' R : CostedReduction O I G C rIn aIn aOut out}
    {forget : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ}
    {x : rIn.denote}
    {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    (hSim : ForgetSimUnderPhi φ R' R forget P B x Inv)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hA : ∀ a j, (A a).IsQueryBoundP (isGamePred (G := G) (P j)) (B j)) :
    simulateQ φ (R'.eval A x) = simulateQ φ (R.eval A x) := by
  unfold CostedReduction.eval CostedReduction.impl
  rw [simulateQ_bind, simulateQ_bind, ← hSim.hInit.1, simulateQ_map, bind_map_left]
  refine bind_congr_support _ _ _ fun as' has' => ?_
  have hRun := simulateQ_handlerImpl_forget_underPhi φ R'.handle R.handle forget P B Inv
    hSim.hHandle (A as'.1) 0 B (hA as'.1) (fun j => by simp) as'.2 (hSim.hInit.2 as' has')
  dsimp only [Prod.map, id_eq]
  rw [simulateQ_bind, simulateQ_bind, ← hRun.1, simulateQ_map, bind_map_left]
  refine bind_congr_support _ _ _ fun bs' hbs' => ?_
  obtain ⟨c', hc', hInv'⟩ := hRun.2 bs' hbs'
  exact hSim.hFinish c' bs'.2 bs'.1 hc' hInv'

/-- Challenger-level corollary: any `impl` absorbing `φ` sees equal one-stage evaluations. -/
theorem ForgetSimUnderPhi.simulateQ_eval_eq
    {φ : QueryImpl T (OracleComp T)}
    {R' R : CostedReduction O I G C rIn aIn aOut out}
    {forget : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ}
    {x : rIn.denote}
    {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    (hSim : ForgetSimUnderPhi φ R' R forget P B x Inv)
    {mm : Type → Type} [Monad mm] [LawfulMonad mm] (impl : QueryImpl T mm)
    (hAbs : ∀ q, simulateQ impl (φ q) = impl q)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hA : ∀ a j, (A a).IsQueryBoundP (isGamePred (G := G) (P j)) (B j)) :
    simulateQ impl (R'.eval A x) = simulateQ impl (R.eval A x) := by
  rw [← simulateQ_simulateQ_of_absorb φ impl hAbs (R'.eval A x),
    ← simulateQ_simulateQ_of_absorb φ impl hAbs (R.eval A x),
    hSim.eval_eq φ A hA]

end OneStage

end Computational.Proofs.ReductionDsl.StepSimUnderPhi
