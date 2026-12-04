/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.RefinementPreservation

/-!
# Parametric Bridge to `SignalSessionSecure` (`RP-SEC`)

Proves `signalSessionSecure_of_refines` from `AllModelSecurityQueriesHold`,
`CompRefinementPreservationCli`, and `CompRefinesCliBinary bytes`, without importing `CliElf`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsSecBridge

open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement.Cli (CompRefinementPreservationCli CompRefinesCliBinary)
open DY.Libsignal.Composed.Security (SignalSessionSecure)

/-- Derives `SignalSessionSecure bytes` from model security, refinement preservation, and
`CompRefinesCliBinary bytes`. -/
theorem signalSessionSecure_of_refines {bytes : List (BitVec 8)}
    (hmodel : Security.AllModelSecurityQueriesHold)
    (hpres : ∀ R, CompRefinementPreservationCli R)
    (href : CompRefinesCliBinary bytes) :
    SignalSessionSecure bytes := by
  obtain ⟨hadm, elf, hparse, hprog, hcli⟩ := href
  exact ⟨hadm, elf, hparse, hprog, hpres _ hmodel hcli⟩

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsSecBridge
