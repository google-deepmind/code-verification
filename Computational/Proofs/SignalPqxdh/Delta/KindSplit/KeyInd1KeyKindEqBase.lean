/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase
import Computational.Proofs.ReductionDsl.SoundnessTwoClass

/-!
# Shared Query-Bound Helper for One-Key `KeyInd` Kind-Split Equality Bridges

Factors out `boundedAdv_isQueryBoundP_keyInd` without cross-reduction `Eq → Eq` dependencies.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindEqBase

public section

set_option autoImplicit false

open OracleComp OracleSpec
open _root_.SignalPqxdh (Setup QueryBudget BoundedAdv KeyIndAdversary KeyIndQuery keyIndSpec)
open Computational.Proofs.ReductionDsl.StepSim (isGamePred instDecidablePredIsGamePred
  isQueryBoundP_min)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase
  (keyIndSimPred keyIndSimBounds instDecidablePredKeyIndSimPred)

/-- Converts `BoundedAdv (KeyIndAdversary S) b` into the 3-slot `IsQueryBoundP` hypotheses for
`keyIndSimPred`. -/
theorem boundedAdv_isQueryBoundP_keyInd (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    ∀ (_ : Unit) (j : Fin 3),
      A.1.run.IsQueryBoundP
        (isGamePred (G := keyIndSpec S) (keyIndSimPred S j))
        (keyIndSimBounds b j) := by
  intro _ j
  obtain ⟨hRo, _, _, hTot, hOn⟩ := A.2
  have hTotSub : ∀ (p : KeyIndQuery S → Prop) [DecidablePred p],
      A.1.run.IsQueryBoundP (isGamePred (G := keyIndSpec S) p) b.q_total := by
    intro p _
    refine _root_.ReductionDsl.isQueryBoundP_of_imp (fun q hq => ?_) hTot
    cases q with
    | inl _ => exact False.elim hq
    | inr _ => rfl
  match j with
  | ⟨0, _⟩ =>
    refine isQueryBoundP_min ?_ (hTotSub _)
    refine _root_.ReductionDsl.isQueryBoundP_of_imp (fun q hq => ?_) hOn
    cases q with
    | inl _ => exact False.elim hq
    | inr _ => exact hq
  | ⟨1, _⟩ =>
    refine isQueryBoundP_min ?_ (hTotSub _)
    refine _root_.ReductionDsl.isQueryBoundP_of_imp (fun q hq => ?_) hRo
    cases q with
    | inl _ => exact False.elim hq
    | inr _ => exact hq
  | ⟨2, _⟩ => exact hTotSub _

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindEqBase
