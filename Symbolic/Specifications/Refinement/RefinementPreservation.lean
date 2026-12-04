/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Binary

/-!
# Refinement Preservation over `libsignal-cli` Runs

**Trusted: definitions used by the statement.** Applies only when reading
`comp_refinement_preservation_cli` (`Symbolic/Theorems/RefinementPreservation.lean`) as a
standalone theorem; this file is outside the trusted computing base of the binary headline
`Proven.Security.signal_session_secure`.

Defines `CompRefinementPreservationCli R`: given `Security.AllModelSecurityQueriesHold` and
`CompRefinesCliFor R`, concludes `SignalSessionSecureFor R`.

1. **Outside the headline TCB.**
   - `Proven.Security.signal_session_secure` (`Symbolic/Theorems/Security.lean`) states
     `SignalSessionSecure` (`Symbolic/Specifications/Security/Binary.lean`) directly on the
     compiled ELF binary.
   - Because this file imports `Binary.lean` and not the reverse, `CompRefinementPreservationCli`
     is outside `signal_session_secure`'s statement closure (`scripts/TrustedClosure.lean`).
   - Preservation is an intermediate step in the headline proof (`RealPrims.lean`), checked by
     Lean: a reader who trusts `signal_session_secure` need not inspect this file.

2. **Why it stays in `Specifications/` and `Theorems/`.**
   - `CompRefinementPreservationCli` is quantified over every run relation `R`: any implementation
     whose runs refine the model (`CompRefinesCliFor R`) inherits all ten model security queries,
     so a new build of `libsignal-cli` needs only a new refinement proof.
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

namespace DY.Libsignal.Composed.Refinement.Cli

open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security (SignalSessionSecureFor)
open CryptoVerification.SignalSession (Inputs Outcome)

/-- Security preservation across trace refinement for CLI run relation `R`. -/
def CompRefinementPreservationCli (R : Inputs → Option Outcome → Prop) : Prop :=
  Security.AllModelSecurityQueriesHold → CompRefinesCliFor R → SignalSessionSecureFor R

end DY.Libsignal.Composed.Refinement.Cli
