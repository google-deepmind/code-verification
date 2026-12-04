/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.StateFaithfulMoves

/-!
# Prefix-Free State-Faithfulness Extension (Compatibility Re-Exports)

Thin compatibility re-exports of `not_isCurrentSnapshot_of_stateLoad_true_ok` and
`stepsStateFaithful_snoc_of_isCurrentSnapshot_gen` from `Symbolic.Proofs.Swarm.CREF.StateFaithfulMoves`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.StepsStateFaithful

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal.TripleRatchet (isCurrentSnapshot)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup Step Move runTrace)

/-- Once `mi` loads snapshot `k` with `stateLoad? = some (p, k, true)` and succeeds on `tr₀`,
snapshot `k` is not current on any trace extending `mi.next tr₀`. -/
theorem not_isCurrentSnapshot_of_stateLoad_true_ok {mi : Move} {p : Participant}
    {k : Nat} {tr₀ tr₁ : ExecTrace}
    (hmi : mi.stateLoad? = some (p, k, true))
    (hok : (mi.act.run tr₀).1.isSome = true)
    (hle : mi.next tr₀ ≤ tr₁) :
    isCurrentSnapshot tr₁ k = false :=
  Symbolic.Swarm.CREF.not_isCurrentSnapshot_of_stateLoad_true_ok hmi hok hle

/-- Appending a step `s` whose loaded snapshot is current on `runTrace r ss` preserves
`StepsStateFaithful` for any step prefix `ss`. -/
theorem stepsStateFaithful_snoc_of_isCurrentSnapshot_gen {r : ProtocolSetup} {ss : List Step} {s : Step}
    (hsf : DY.Libsignal.Composed.Refinement.StepsStateFaithful r ss)
    (hcur : ∀ p k b, s.stateLoad? = some (p, k, b) →
      isCurrentSnapshot (runTrace r ss) k = true) :
    DY.Libsignal.Composed.Refinement.StepsStateFaithful r (ss ++ [s]) :=
  Symbolic.Swarm.CREF.stepsStateFaithful_snoc_of_isCurrentSnapshot_gen hsf hcur

end Symbolic.Proofs.Swarm.UA.BI.G.StepsStateFaithful
