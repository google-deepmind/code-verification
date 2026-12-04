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
# Calls 8 and 9 `RealHooksAgreeOnInput evictedHooks0` Proofs

Discharges `RealHooksAgreeOnInput evictedHooks0` on Bob's Call 8 (`send`) and
Alice's Call 9 (`recv` whisper `body8Bytes`), and exports single-step transitions
`stepBob_ev4` (`stB3Lit → stB4Lit`) and `stepAlice_ev6` (`stA5Lit → stA6Lit`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard8_9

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
  dirsAgreeOnInput_of_pqSendInputs_responder_ev evAlice5 evBob3 evCoins8Vec
  evRc9 evRealP0Hybrid modelAgreesOnInput_of_pqRecvWhisperStep
  sendMap_eq_of_checkSendEqAndStep stepAlice_of_recvWhisper_ev stepBob_of_send_ev
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits0 (
  stA5Lit stA6Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits2 (
  stB3Lit stB4Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body8Bytes pt8Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev8_len : checkBobLen stB3Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev8_not_dir0 : checkNotRawDir .a2b stB3Lit.pqRatchetState = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev8_send :
    checkSendEqAndStep evP0 evRealP0Hybrid .B stB3Lit pt8Bytes evCoins8Vec stB4Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev9_len : checkAliceLen64 stA5Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev9_not_dir1 : checkNotRawDir .b2a stA5Lit.pqRatchetState = true := by
  rfl_kernel

private theorem check_ev9_not_tag4 : checkNotTag4Key stA5Lit.rootKey = true := by
  decide

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev9_dec_ev :
    checkWhisperStepAt evP0 .A stA5Lit body8Bytes evRc9 pt8Bytes stA6Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev9_dec_real :
    checkWhisperStepAt evRealP0Hybrid .A stA5Lit body8Bytes evRc9 pt8Bytes stA6Lit = true := by
  rfl_kernel

theorem stepBob_ev4 (hB : ReachBobReal stB3Lit) : ReachBobReal stB4Lit :=
  stepBob_of_send_ev check_ev8_len hB check_ev8_send

theorem stepAlice_ev6 (hA : ReachAliceReal stA5Lit) : ReachAliceReal stA6Lit :=
  stepAlice_of_recvWhisper_ev check_ev9_len hA check_ev9_dec_real

theorem realHooksAgreeOnInput_ev8 (hB : ReachBobReal stB3Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqSendInputs evP0 evBob3 pt8Bytes evCoins8Vec)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_responder_ev check_ev8_len check_ev8_not_dir0 hB heq₀,
   modelAgreesOnInput_of_pqSendInputsAt (checkPartyWF_mkEvBob check_ev8_len) rfl heq₀
     (sendMap_eq_of_checkSendEqAndStep rfl check_ev8_send)⟩

theorem realHooksAgreeOnInput_ev9 (hA : ReachAliceReal stA5Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 evAlice5 (wireWhisper :: body8Bytes) evRc9)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvWhisper_initiator_ev check_ev9_len
     check_ev9_not_dir1 check_ev9_not_tag4 hA heq₀,
   modelAgreesOnInput_of_pqRecvWhisperStep (checkPartyWF_mkEvAlice check_ev9_len) rfl heq₀
     check_ev9_dec_ev check_ev9_dec_real⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard8_9
