/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.RefinementPreservation
import Symbolic.Proofs.Keygen.Preservation
import Symbolic.Proofs.Swarm.CREF.Cli.TopEvents

/-!
# CLI Whole-Protocol Refinement Preservation

Exports `comp_refinement_preservation_cli_proof` and `model_security_proof` for
`Symbolic/Theorems/RefinementPreservation.lean` and `RealPrims.lean`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli

open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement.Cli (CompRefinementPreservationCli)
open CryptoVerification.SignalSession (Inputs Outcome)

/-- Refinement preservation for a fixed CLI run relation `R` (directory-opaque `keygen`). -/
theorem comp_refinement_preservation_cli (R : Inputs → Option Outcome → Prop) :
    CompRefinementPreservationCli R :=
  Symbolic.Proofs.Keygen.Preservation.comp_refinement_preservation_cli_keygen R

/-- Refinement preservation quantified over CLI run relations. -/
theorem comp_refinement_preservation_cli_proof :
    ∀ R : Inputs → Option Outcome → Prop, CompRefinementPreservationCli R :=
  comp_refinement_preservation_cli

/-- Conjunction of the ten composed model security theorems. -/
theorem model_security_proof : Security.AllModelSecurityQueriesHold :=
  DY.Libsignal.Composed.Refinement.Cli.all_model_security_queries_hold

/--
info: 'Symbolic.Proofs.TopLevelHelpers.Composed.Cli.comp_refinement_preservation_cli_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms comp_refinement_preservation_cli_proof

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli
