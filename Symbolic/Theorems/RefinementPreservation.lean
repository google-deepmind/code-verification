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

**Trusted: the statement.** Marks the statement of `comp_refinement_preservation_cli` when read as
a standalone result; this module is outside the trusted computing base of the binary headline
`Proven.Security.signal_session_secure`.

Proves `comp_refinement_preservation_cli` (`CompRefinementPreservationCli R`): for any CLI run
relation `R`, `AllModelSecurityQueriesHold` and `CompRefinesCliFor R` imply
`SignalSessionSecureFor R`. Instantiating `R` with `elfRel elf` combines
`Symbolic/Theorems/ModelSecurity.lean` and `comp_refines_cli` (`Symbolic/Theorems/Refinement.lean`)
to prove `signal_session_secure` (`Symbolic/Theorems/Security.lean`).

1. **Outside the headline TCB.**
   - `Proven.Security.signal_session_secure` (`Symbolic/Theorems/Security.lean`) states
     `SignalSessionSecure` (`Symbolic/Specifications/Security/Binary.lean`) directly on the
     compiled ELF binary.
   - `Symbolic/Specifications/Refinement/RefinementPreservation.lean` imports `Binary.lean` and
     `Security.lean` does not import this module, so both lie outside `signal_session_secure`'s
     statement closure (`scripts/TrustedClosure.lean`).
   - Preservation is an intermediate step in the headline proof (`RealPrims.lean`), checked by
     Lean: a reader who trusts `signal_session_secure` need not inspect this file.

2. **Why it stays in `Specifications/` and `Theorems/`.**
   - Quantifying over every run relation `R` means any implementation whose runs refine the model
     (`CompRefinesCliFor R`) inherits all ten model security queries, so a new build of
     `libsignal-cli` needs only a new refinement proof.
   - Each query in `Symbolic/Specifications/Security/Model.lean` either ignores attacker knowledge
     or uses it only as a hypothesis whose compromise excuse is a model trace event, so an attacker
     that knows less cannot break a query.

**RULE (do not demote):** Keep `CompRefinementPreservationCli` and
`comp_refinement_preservation_cli` in `Symbolic/Specifications/Refinement/RefinementPreservation.lean`
and `Symbolic/Theorems/RefinementPreservation.lean`; do not move, inline, or delete them as outside
`signal_session_secure`'s TCB.
-/

@[expose] public section

set_option autoImplicit false

namespace Proven.RefinementPreservation

open CryptoVerification.SignalSession (Inputs Outcome)
open DY.Libsignal.Composed.Refinement.Cli (CompRefinementPreservationCli)

/-- `CompRefinementPreservationCli R`: model security and trace refinement for `R` imply
`SignalSessionSecureFor R`. -/
theorem comp_refinement_preservation_cli (R : Inputs → Option Outcome → Prop) :
    CompRefinementPreservationCli R :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Cli.comp_refinement_preservation_cli_proof R

end Proven.RefinementPreservation
