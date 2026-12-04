/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuardCore -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Calls 4 and 5 `RealHooksAgreeOnInput evictedHooks0` Proofs

Discharges `RealHooksAgreeOnInput evictedHooks0` on Bob's Call 4 (`send`) and
Alice's Call 5 (`recv` whisper `body4Bytes`), and exports single-step transitions
`stepBob_ev2` (`stB1Lit → stB2Lit`) and `stepAlice_ev4` (`stA3Lit → stA4Lit`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard4_5

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (Inputs pqRecvInputs pqSendInputs)
open DY.Libsignal.Composed.Refinement.Cli (RealHooksAgreeOnInput)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (InputsEquiv)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (modelAgreesOnInput_of_pqSendInputsAt)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedHooks0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach (evP0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvReachInvariants (
  checkNotRawDir
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuardCore (
  ReachAliceReal ReachBobReal checkAliceLen64 checkBobLen checkPartyWF_mkEvAlice
  checkPartyWF_mkEvBob checkSendEqAndStep checkWhisperStepAt dirsAgreeOnInput_of_pqRecvWhisper_pending_ev
  dirsAgreeOnInput_of_pqSendInputs_responder_ev evAlice3 evBob1 evCoins4Vec
  evRc5 evRealP0Hybrid modelAgreesOnInput_of_pqRecvWhisperStep
  sendMap_eq_of_checkSendEqAndStep stepAlice_of_recvWhisper_ev stepBob_of_send_ev
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits0 (
  stA3Lit stA4Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits2 (
  stB1Lit stB2Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body4Bytes pt4Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev4_len : checkBobLen stB1Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev4_not_dir0 : checkNotRawDir .a2b stB1Lit.pqRatchetState = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev4_send :
    checkSendEqAndStep evP0 evRealP0Hybrid .B stB1Lit pt4Bytes evCoins4Vec stB2Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev5_len : checkAliceLen64 stA3Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev5_dec_ev :
    checkWhisperStepAt evP0 .A stA3Lit body4Bytes evRc5 pt4Bytes stA4Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev5_dec_real :
    checkWhisperStepAt evRealP0Hybrid .A stA3Lit body4Bytes evRc5 pt4Bytes stA4Lit = true := by
  rfl_kernel

theorem stepBob_ev2 (hB : ReachBobReal stB1Lit) : ReachBobReal stB2Lit :=
  stepBob_of_send_ev check_ev4_len hB check_ev4_send

theorem stepAlice_ev4 (hA : ReachAliceReal stA3Lit) : ReachAliceReal stA4Lit :=
  stepAlice_of_recvWhisper_ev check_ev5_len hA check_ev5_dec_real

theorem realHooksAgreeOnInput_ev4 (hB : ReachBobReal stB1Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqSendInputs evP0 evBob1 pt4Bytes evCoins4Vec)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_responder_ev check_ev4_len check_ev4_not_dir0 hB heq₀,
   modelAgreesOnInput_of_pqSendInputsAt (checkPartyWF_mkEvBob check_ev4_len) rfl heq₀
     (sendMap_eq_of_checkSendEqAndStep rfl check_ev4_send)⟩

theorem realHooksAgreeOnInput_ev5 (hA : ReachAliceReal stA3Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 evAlice3 (wireWhisper :: body4Bytes) evRc5)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvWhisper_pending_ev check_ev5_len rfl hA heq₀,
   modelAgreesOnInput_of_pqRecvWhisperStep (checkPartyWF_mkEvAlice check_ev5_len) rfl heq₀
     check_ev5_dec_ev check_ev5_dec_real⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard4_5
