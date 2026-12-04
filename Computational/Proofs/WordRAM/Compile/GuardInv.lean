/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Guard  -- proof-setup: allow-public-import

/-!
# The answer guard is invisible to a stateful challenger answering inside `A` on an invariant

Untrusted. `Guard.AnswersInS` asks for answers inside `A` from *every* state. Real challengers
(e.g. the PQXDH `KeyInd` oracles) only answer inside a length predicate from *reachable* states,
characterised by an invariant `Inv` that coin queries and wire queries preserve. Under
`AnswersInSInv impl A Inv`, the guarded run simulates, from every `Inv` state, to `some <$>` the
unguarded run (`simulateQ_ansGuard_run_inv`), and `guardRun` disappears (`simulateQ_guardRun_inv`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.GuardInv

open _root_.ReductionDsl (Sig Ops Comp Iface Ty Env)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred ansGuard guardRun
  wireEvalA)
open OracleComp OracleSpec

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
  (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))) (A : AnsPred I)
  (Inv : σ → Prop)

/-- From every `Inv` state, coin queries preserve `Inv`, and wire queries answer inside `A` and
preserve `Inv`. -/
@[expose] def AnswersInSInv : Prop :=
  (∀ (u : unifSpec.Domain) (s : σ), Inv s → ∀ p ∈ support ((impl (.inl u)).run s), Inv p.2) ∧
  (∀ (g : I.Tag) (x : (I.dom g).denote) (s : σ), Inv s →
    ∀ p ∈ support ((impl (.inr ⟨g, x⟩)).run s), A g x p.1 ∧ Inv p.2)

/-- **The guard is invisible** to a stateful implementation answering inside `A` on `Inv`. -/
theorem simulateQ_ansGuard_run_inv (hA : AnswersInSInv impl A Inv) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) (s : σ) (hs : Inv s) :
    (simulateQ impl (simulateQ (ansGuard I A) oa).run).run s =
      (fun p => (some p.1, p.2)) <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
      refine bind_congr_of_forall_mem_support _ fun p hp => ?_
      simp [ih _ _ (hA.1 u s hs p hp)]
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
      refine bind_congr_of_forall_mem_support _ fun p hp => ?_
      have h := hA.2 g x s hs p hp
      simp [h.1, ih _ _ h.2]

/-- A guarded run of an `Option`-valued computation simulates, from every `Inv` state, to the
computation itself. -/
theorem simulateQ_guardRun_inv (hA : AnswersInSInv impl A Inv) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) (s : σ) (hs : Inv s) :
    (simulateQ impl (guardRun I A oa)).run s = (simulateQ impl oa).run s := by
  simp [guardRun, simulateQ_ansGuard_run_inv impl A Inv hA _ s hs]

/-- Guarded wire semantics simulates, from every `Inv` state, to `some <$>` the wire semantics. -/
theorem simulateQ_wireEvalA_inv (hA : AnswersInSInv impl A Inv) {O : Ops S}
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) (s : σ) (hs : Inv s) :
    (simulateQ impl (wireEvalA I A cm ρ)).run s =
      (fun p => (some p.1, p.2)) <$> (simulateQ impl (wireEval cm ρ)).run s :=
  simulateQ_ansGuard_run_inv impl A Inv hA _ s hs

end Computational.Proofs.WordRAM.Compile.GuardInv
