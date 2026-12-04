/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs
public import Symbolic.Proofs.Swarm.UA.BI.RAB.Defs
public import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Swarm.UA.Leak

/-!
# Key-Leak Environment Steps

Instantiates `leak_old` and `leak_ua_of_xlate : XlateInvSpecB -> UALeakSpecB` from
`Symbolic.Proofs.Swarm.UA.Leak` at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.RAB.Leak

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (CliEvent)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics)
open _root_.DY.Libsignal.Composed.Refinement.Cli (CliTurn LeaksFrom)
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3 (PqTurnSim1A)
open CryptoVerification.E2E (PEParams)
open Symbolic.Swarm.Coinsplit.Lift (CliLiveAtCli)
open Symbolic.Proofs.Swarm.UA.Defs (flatEvents)
open Symbolic.Proofs.Swarm.UA.BI.RAB.Defs (UALeakSpecB XlateInvSpecB)

theorem leak_old {interp' : ExternInterpretation} {P : PEParams} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    {t t_clean : CliTurn} {accepted : List HwBytes} {evs leaks : List CliEvent}
    (hr : ProtocolSetupWF r) (hsim : PqTurnSim1A interp' P r t t_clean accepted)
    (hleaks : LeaksFrom r t leaks)
    (hlive : CliLiveAtCli interp' r S who ok t_clean accepted (flatEvents evs)) :
    CliLiveAtCli interp' r S who ok t_clean accepted (flatEvents (evs ++ leaks)) :=
  Symbolic.Proofs.Swarm.UA.Leak.leak_old hr hsim hleaks hlive

/-- Assuming `XlateInvSpecB`, guarded key-leak events (`LeaksFrom`) preserve `UAInvB`. -/
theorem leak_ua_of_xlate (hXlate : XlateInvSpecB) : UALeakSpecB :=
  Symbolic.Proofs.Swarm.UA.Leak.leak_ua_of_xlateM (m := .full) hXlate

end Symbolic.Proofs.Swarm.UA.BI.RAB.Leak
