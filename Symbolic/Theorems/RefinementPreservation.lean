/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.RefinementPreservation
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RefinementPreservation

/-!
# Security Preservation Across CLI Trace Refinement

**Trusted: the statement.** Marks `comp_refinement_preservation_cli` as a standalone result; this
module is outside the trusted base of `Proven.Security.signal_session_secure`, which states its
binary guarantee directly.

Proves that any CLI run relation `R` refining the composed symbolic model inherits all ten protocol
security properties from `Symbolic/Specifications/Security/Model.lean`. Because each property uses
attacker knowledge only as a hypothesis excused by model compromise events, reducing attacker
knowledge cannot invalidate any property. Instantiating `R` with the binary relation combines
`Symbolic/Theorems/ModelSecurity.lean` and `Symbolic/Theorems/Refinement.lean` to prove
`Symbolic/Theorems/Security.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace Proven.RefinementPreservation

open CryptoVerification.SignalSession (Inputs Outcome)
open DY.Libsignal.Composed.Refinement.Cli (CompRefinesCliFor)
open DY.Libsignal.Composed.Security (AllModelSecurityQueriesHold SignalSessionSecureFor)

/-- Model security and trace refinement for any CLI run relation `R` imply binary security over `R`. -/
theorem comp_refinement_preservation_cli (R : Inputs → Option Outcome → Prop) :
    AllModelSecurityQueriesHold → CompRefinesCliFor R → SignalSessionSecureFor R :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Cli.comp_refinement_preservation_cli_proof R

end Proven.RefinementPreservation
