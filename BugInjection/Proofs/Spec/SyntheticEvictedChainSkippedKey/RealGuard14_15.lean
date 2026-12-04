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
# Calls 14 and 15 `RealHooksAgreeOnInput evictedHooks0` Proofs

Discharges `RealHooksAgreeOnInput evictedHooks0` on Alice's Call 14 (`send`, `pendingPreKey = false`)
and Bob's Call 15 (`recv` whisper `body14Bytes`), and exports single-step transitions
`stepAlice_ev9` (`stA8Lit → stA9Lit`) and `stepBob_ev7` (`stB6Lit → stB7Lit`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard14_15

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
  checkPartyWF_mkEvBob checkSendEqAndStep checkWhisperStepAt
  dirsAgreeOnInput_of_pqRecvWhisper_responder_ev dirsAgreeOnInput_of_pqSendInputs_initiator_ev
  evAlice8 evBob6 evCoins14Vec evRc15 evRealP0Hybrid
  modelAgreesOnInput_of_pqRecvWhisperStep sendMap_eq_of_checkSendEqAndStep
  stepAlice_of_send_ev stepBob_of_recvWhisper_ev
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits1 (
  stA8Lit stA9Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits3 (
  stB6Lit stB7Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body14Bytes pt14Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev14_len : checkAliceLen64 stA8Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev14_not_dir1 : checkNotRawDir .b2a stA8Lit.pqRatchetState = true := by
  rfl_kernel

private theorem check_ev14_not_tag4 : checkNotTag4Key stA8Lit.rootKey = true := by
  decide

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev14_send :
    checkSendEqAndStep evP0 evRealP0Hybrid .A stA8Lit pt14Bytes evCoins14Vec stA9Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev15_len : checkBobLen stB6Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev15_not_dir0 : checkNotRawDir .a2b stB6Lit.pqRatchetState = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev15_dec_ev :
    checkWhisperStepAt evP0 .B stB6Lit body14Bytes evRc15 pt14Bytes stB7Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev15_dec_real :
    checkWhisperStepAt evRealP0Hybrid .B stB6Lit body14Bytes evRc15 pt14Bytes stB7Lit = true := by
  rfl_kernel

theorem stepAlice_ev9 (hA : ReachAliceReal stA8Lit) : ReachAliceReal stA9Lit :=
  stepAlice_of_send_ev check_ev14_len hA check_ev14_send

theorem stepBob_ev7 (hB : ReachBobReal stB6Lit) : ReachBobReal stB7Lit :=
  stepBob_of_recvWhisper_ev check_ev15_len hB check_ev15_dec_real

theorem realHooksAgreeOnInput_ev14 (hA : ReachAliceReal stA8Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqSendInputs evP0 evAlice8 pt14Bytes evCoins14Vec)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_initiator_ev check_ev14_len check_ev14_not_dir1
     check_ev14_not_tag4 hA heq₀,
   modelAgreesOnInput_of_pqSendInputsAt (checkPartyWF_mkEvAlice check_ev14_len) rfl heq₀
     (sendMap_eq_of_checkSendEqAndStep rfl check_ev14_send)⟩

theorem realHooksAgreeOnInput_ev15 (hB : ReachBobReal stB6Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 evBob6 (wireWhisper :: body14Bytes) evRc15)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvWhisper_responder_ev check_ev15_len check_ev15_not_dir0 hB heq₀,
   modelAgreesOnInput_of_pqRecvWhisperStep (checkPartyWF_mkEvBob check_ev15_len) rfl heq₀
     check_ev15_dec_ev check_ev15_dec_real⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard14_15
