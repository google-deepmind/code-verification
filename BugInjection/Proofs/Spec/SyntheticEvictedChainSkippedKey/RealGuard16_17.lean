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
# Calls 16 and 17 `RealHooksAgreeOnInput evictedHooks0` Proofs

Discharges `RealHooksAgreeOnInput evictedHooks0` on Bob's Call 16 (`send`) and
Alice's Call 17 (`recv` whisper `body16Bytes`), and exports single-step transitions
`stepBob_ev8` (`stB7Lit → stB8Lit`) and `stepAlice_ev10` (`stA9Lit → stA10Lit`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard16_17

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (Inputs pqRecvInputs pqSendInputs)
open DY.Libsignal.Composed.Refinement.Cli (RealHooksAgreeOnInput)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (InputsEquiv)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (modelAgreesOnInput_of_pqSendInputsAt)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedHooks0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach (evP0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvReachInvariants (
  checkNotRawDir checkNotTag4Key
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuardCore (
  ReachAliceReal ReachBobReal checkAliceLen64 checkBobLen checkPartyWF_mkEvAlice
  checkPartyWF_mkEvBob checkSendEqAndStep checkWhisperStepAt dirsAgreeOnInput_of_pqRecvWhisper_initiator_ev
  dirsAgreeOnInput_of_pqSendInputs_responder_ev evAlice9 evBob7 evCoins16Vec
  evRc17 evRealP0Hybrid modelAgreesOnInput_of_pqRecvWhisperStep
  sendMap_eq_of_checkSendEqAndStep stepAlice_of_recvWhisper_ev stepBob_of_send_ev
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits1 (
  stA9Lit stA10Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits3 (
  stB7Lit stB8Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body16Bytes pt16Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev16_len : checkBobLen stB7Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev16_not_dir0 : checkNotRawDir .a2b stB7Lit.pqRatchetState = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev16_send :
    checkSendEqAndStep evP0 evRealP0Hybrid .B stB7Lit pt16Bytes evCoins16Vec stB8Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev17_len : checkAliceLen64 stA9Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev17_not_dir1 : checkNotRawDir .b2a stA9Lit.pqRatchetState = true := by
  rfl_kernel

private theorem check_ev17_not_tag4 : checkNotTag4Key stA9Lit.rootKey = true := by
  decide

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev17_dec_ev :
    checkWhisperStepAt evP0 .A stA9Lit body16Bytes evRc17 pt16Bytes stA10Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev17_dec_real :
    checkWhisperStepAt evRealP0Hybrid .A stA9Lit body16Bytes evRc17 pt16Bytes stA10Lit = true := by
  rfl_kernel

theorem stepBob_ev8 (hB : ReachBobReal stB7Lit) : ReachBobReal stB8Lit :=
  stepBob_of_send_ev check_ev16_len hB check_ev16_send

theorem stepAlice_ev10 (hA : ReachAliceReal stA9Lit) : ReachAliceReal stA10Lit :=
  stepAlice_of_recvWhisper_ev check_ev17_len hA check_ev17_dec_real

theorem realHooksAgreeOnInput_ev16 (hB : ReachBobReal stB7Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqSendInputs evP0 evBob7 pt16Bytes evCoins16Vec)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_responder_ev check_ev16_len check_ev16_not_dir0 hB heq₀,
   modelAgreesOnInput_of_pqSendInputsAt (checkPartyWF_mkEvBob check_ev16_len) rfl heq₀
     (sendMap_eq_of_checkSendEqAndStep rfl check_ev16_send)⟩

theorem realHooksAgreeOnInput_ev17 (hA : ReachAliceReal stA9Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 evAlice9 (wireWhisper :: body16Bytes) evRc17)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvWhisper_initiator_ev check_ev17_len
     check_ev17_not_dir1 check_ev17_not_tag4 hA heq₀,
   modelAgreesOnInput_of_pqRecvWhisperStep (checkPartyWF_mkEvAlice check_ev17_len) rfl heq₀
     check_ev17_dec_ev check_ev17_dec_real⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard16_17
