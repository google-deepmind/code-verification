/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.BI.RAB.Defs
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendWhisperSlot
import Symbolic.Proofs.Swarm.UA.SendCore

/-!
# Send Slot Refinement under Break and Invert Events

Instantiates `Symbolic.Proofs.Swarm.UA.SendCore` at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.SendCore

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (CliEvent)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF)
open _root_.DY.Libsignal.Composed.Refinement.Cli
  (CliCall CliTurn DirectorySnapshot PqModelRel peerOf BobCallAllowed FilesBounded
   InputsFor ModelAgree ExternContractsHoldCli)
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3 (PqTurnSim1A)
open CryptoVerification.E2E (PEParams)
open CryptoVerification.SignalSession (Inputs)
open Symbolic.Proofs.Swarm.UA.BI.RAB.Defs (UASlotSendSpecB UASlotPostB XlateInvSpecB)
open Symbolic.Swarm.CREF.Cli (interpOfParams)
open Symbolic.Swarm.CREF.CliPure.SndPure (PureRecPending)

/-- Contract for the non-pending whisper `send` branch. -/
def SendWBranchSpec : Prop :=
  ∀ (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup),
    ExternContractsHoldCli interp → ModelAgree interp P → ProtocolSetupWF r →
    ∀ {t t_clean : CliTurn} {c : CliCall} {i : Inputs}
      {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
      {accepted : List HwBytes} {evs_pre : List CliEvent},
      PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted →
      (c.party = r.alice ∨ c.party = r.bob) →
      c.cmd = .send (peerOf r c.party) →
      c.bundle = [] →
      c.coins.length = 64 →
      c.stdin.length < 2 ^ 32 →
      FilesBounded (t.dirs c.party) →
      BobCallAllowed r t c →
      t.sent.length < 2 ^ 32 - 1 →
      t.records r c.party ≠ none →
      InputsFor c (t.dirs c.party) i →
      PqModelRel interp P i (some (.exited code out files)) →
      code = 0 →
      (∀ rec_, t_clean.leakRecords r c.party = some rec_ → ¬ PureRecPending rec_) →
      UASlotPostB interp P r t t_clean c code out files accepted evs_pre

/-- Proves `UASlotSendSpecB` from `XlateInvSpecB` and `SendWBranchSpec`. -/
theorem slot_send_of_xlate_and_w
    (hXInv : XlateInvSpecB)
    (hSendW : SendWBranchSpec) :
    UASlotSendSpecB :=
  Symbolic.Proofs.Swarm.UA.SendCore.slot_send_of_xlate_and_wM (mode := .full) hXInv hSendW

/-- Proves `UASlotSendSpecB` from `XlateInvSpecB`. -/
theorem slot_send_of_xlate (hXInv : XlateInvSpecB) : UASlotSendSpecB :=
  Symbolic.Proofs.Swarm.UA.SendCore.slot_send_of_xlateM (mode := .full) hXInv

end Symbolic.Proofs.Swarm.UA.BI.G.SendCore
