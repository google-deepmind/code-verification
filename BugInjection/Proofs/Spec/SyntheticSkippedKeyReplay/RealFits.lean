/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf

/-!
# Real-Primitive Pinned Setup Compatibility (`CliSetupMatchesRealPinned`)

Re-exports `CliSetupMatchesRealPinned` from `RealPrimsImplHalf` for `SyntheticSkippedKeyReplay`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY.Libsignal.Composed.Refinement (ProtocolSetup)
open DY.Libsignal.Composed.Refinement.Cli (realCliHooks)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)

/-- Real-primitive witness compatibility predicate with unrecorded setup pins (`secretBytes r 3..5`
and party names `"alice"` / `"bob"`). -/
abbrev CliSetupMatchesRealPinned :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.CliSetupMatchesRealPinned

theorem cliSetupMatchesRealPinned_of_plausible {interp : ExternInterpretation}
    (w : PQXDHSpqrSetup) (h : w.Plausible) (_hf : w.fresh = fillFresh)
    (_hopk : w.withOpk = false)
    (hc : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interp)
    (hReal : DY.Libsignal.Composed.Refinement.Cli.RealPrimsMatch interp) :
    CliSetupMatchesRealPinned w (interp, realCliHooks) (compRecordsReal interp w) :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_of_plausible
    w h hc hReal

theorem cliSetupMatchesRealPinned_satisfiable (w : PQXDHSpqrSetup)
    (h : w.Plausible) (_hf : w.fresh = fillFresh) (_hopk : w.withOpk = false) :
    ∃ iw r, CliSetupMatchesRealPinned w iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable w h

end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
