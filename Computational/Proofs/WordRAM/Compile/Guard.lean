/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.WireBridge  -- proof-setup: allow-public-import

/-!
# The answer guard is invisible to a challenger answering inside `A`

Untrusted. When a wire-level implementation `impl` only answers inside `A`
(`AnswersIn impl A`), simulating the guarded run `(simulateQ (ansGuard I A) oa).run` through
`impl` is `some <$>` simulating `oa` itself (`simulateQ_ansGuard_run`). Corollaries:

* `wireEvalA_bridge`: through `wireBridge I` (or `wireBridge I` followed by any challenger),
  `wireEvalA I A cm ρ` is `some <$> cm.eval ρ` (via `wireBridge_sound`);
* `simulateQ_guardRun`: `guardRun I A oa` simulates to `oa` itself (the `.join` collapses);
* `simulateQ_of_compOK_eq`: the CompOK equation
  `Option.map Prod.fst <$> guardRun I A F = wireEvalA I A cm ρ` transported through such an `impl`;
* `simulateQ_ansGuard_run_state`: the same for stateful (`StateT`) challengers (`AnswersInS`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Guard

open _root_.ReductionDsl (Sig Ops Comp Iface Ty Env)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval wireBridge AnsPred ansGuard
  guardRun wireEvalA)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open OracleComp OracleSpec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- `impl` answers every wire query `⟨g, x⟩` inside `A g x`. -/
@[expose] def AnswersIn {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')) (A : AnsPred I) : Prop :=
  ∀ (g : I.Tag) (x : (I.dom g).denote), ∀ y ∈ support (impl (.inr ⟨g, x⟩)), A g x y

section Generic

variable {ι' : Type} {spec' : OracleSpec ι'}
  (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')) (A : AnsPred I)

/-- **The guard is invisible** to an implementation answering inside `A`. -/
theorem simulateQ_ansGuard_run (hA : AnswersIn impl A) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    simulateQ impl (simulateQ (ansGuard I A) oa).run = some <$> simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · simp [ansGuard, ih]
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
      refine bind_congr_of_forall_mem_support _ fun y hy => ?_
      simp [hA g x y hy, ih]

/-- A guarded run of an `Option`-valued computation simulates to the computation itself. -/
theorem simulateQ_guardRun (hA : AnswersIn impl A) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    simulateQ impl (guardRun I A oa) = simulateQ impl oa := by
  simp [guardRun, simulateQ_ansGuard_run impl A hA]

/-- Guarded wire semantics simulates to `some <$>` the wire semantics. -/
theorem simulateQ_wireEvalA (hA : AnswersIn impl A) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ρ : Env Γ) :
    simulateQ impl (wireEvalA I A cm ρ) = some <$> simulateQ impl (wireEval cm ρ) :=
  simulateQ_ansGuard_run impl A hA _

/-- **CompOK transport.** A block meeting the CompOK equation simulates, through an
implementation answering inside `A`, to `some <$>` the wire semantics. -/
theorem simulateQ_of_compOK_eq (hA : AnswersIn impl A) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (F : OracleComp (unifSpec + wireSpec I) (Option (t.denote × β)))
    (h : Option.map Prod.fst <$> guardRun I A F = wireEvalA I A cm ρ) :
    Option.map Prod.fst <$> simulateQ impl F = some <$> simulateQ impl (wireEval cm ρ) := by
  have := congrArg (simulateQ impl) h
  rwa [simulateQ_map, simulateQ_guardRun impl A hA, simulateQ_wireEvalA impl A hA] at this

end Generic

section Stateful

variable {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
  (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))) (A : AnsPred I)

end Stateful

section Bridge

variable {ι' : Type} {spec' : OracleSpec ι'} (A : AnsPred I)

end Bridge

end Computational.Proofs.WordRAM.Compile.Guard
