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
# Calls 12 and 13 `RealHooksAgreeOnInput evictedHooks0` Proofs

Discharges `RealHooksAgreeOnInput evictedHooks0` on Bob's Call 12 (`send`, invoking ML-KEM-768 `encaps1` via `RealMlkemEnc1`) and
Alice's Call 13 (`recv` whisper `body12Bytes`), and exports single-step transitions
`stepBob_ev6` (`stB5Lit → stB6Lit`) and `stepAlice_ev8` (`stA7Lit → stA8Lit`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard12_13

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
  dirsAgreeOnInput_of_pqSendInputs_responder_ev evAlice7 evBob5 evCoins12Vec
  evRc13 evRealP0Hybrid modelAgreesOnInput_of_pqRecvWhisperStep
  sendMap_eq_of_checkSendEqAndStep stepAlice_of_recvWhisper_ev stepBob_of_send_ev
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits1 (
  stA7Lit stA8Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits2 (
  stB5Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits3 (
  stB6Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body12Bytes pt12Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev12_len : checkBobLen stB5Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev12_not_dir0 : checkNotRawDir .a2b stB5Lit.pqRatchetState = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev12_send :
    checkSendEqAndStep evP0 evRealP0Hybrid .B stB5Lit pt12Bytes evCoins12Vec stB6Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev13_len : checkAliceLen64 stA7Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev13_not_dir1 : checkNotRawDir .b2a stA7Lit.pqRatchetState = true := by
  rfl_kernel

private theorem check_ev13_not_tag4 : checkNotTag4Key stA7Lit.rootKey = true := by
  decide

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev13_dec_ev :
    checkWhisperStepAt evP0 .A stA7Lit body12Bytes evRc13 pt12Bytes stA8Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev13_dec_real :
    checkWhisperStepAt evRealP0Hybrid .A stA7Lit body12Bytes evRc13 pt12Bytes stA8Lit = true := by
  rfl_kernel

theorem stepBob_ev6 (hB : ReachBobReal stB5Lit) : ReachBobReal stB6Lit :=
  stepBob_of_send_ev check_ev12_len hB check_ev12_send

theorem stepAlice_ev8 (hA : ReachAliceReal stA7Lit) : ReachAliceReal stA8Lit :=
  stepAlice_of_recvWhisper_ev check_ev13_len hA check_ev13_dec_real

theorem realHooksAgreeOnInput_ev12 (hB : ReachBobReal stB5Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqSendInputs evP0 evBob5 pt12Bytes evCoins12Vec)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_responder_ev check_ev12_len check_ev12_not_dir0 hB heq₀,
   modelAgreesOnInput_of_pqSendInputsAt (checkPartyWF_mkEvBob check_ev12_len) rfl heq₀
     (sendMap_eq_of_checkSendEqAndStep rfl check_ev12_send)⟩

theorem realHooksAgreeOnInput_ev13 (hA : ReachAliceReal stA7Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 evAlice7 (wireWhisper :: body12Bytes) evRc13)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvWhisper_initiator_ev check_ev13_len
     check_ev13_not_dir1 check_ev13_not_tag4 hA heq₀,
   modelAgreesOnInput_of_pqRecvWhisperStep (checkPartyWF_mkEvAlice check_ev13_len) rfl heq₀
     check_ev13_dec_ev check_ev13_dec_real⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard12_13
