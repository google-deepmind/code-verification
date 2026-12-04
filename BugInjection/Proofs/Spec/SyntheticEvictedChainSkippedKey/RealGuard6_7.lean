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
# Calls 6 and 7 `RealHooksAgreeOnInput evictedHooks0` Proofs

Discharges `RealHooksAgreeOnInput evictedHooks0` on Alice's Call 6 (`send`, `pendingPreKey = false`)
and Bob's Call 7 (`recv` whisper `body6Bytes`), and exports single-step transitions
`stepAlice_ev5` (`stA4Lit → stA5Lit`) and `stepBob_ev3` (`stB2Lit → stB3Lit`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard6_7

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
  evAlice4 evBob2 evCoins6Vec evRc7 evRealP0Hybrid
  modelAgreesOnInput_of_pqRecvWhisperStep sendMap_eq_of_checkSendEqAndStep
  stepAlice_of_send_ev stepBob_of_recvWhisper_ev
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits0 (
  stA4Lit stA5Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits2 (
  stB2Lit stB3Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body6Bytes pt6Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev6_len : checkAliceLen64 stA4Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev6_not_dir1 : checkNotRawDir .b2a stA4Lit.pqRatchetState = true := by
  rfl_kernel

private theorem check_ev6_not_tag4 : checkNotTag4Key stA4Lit.rootKey = true := by
  decide

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev6_send :
    checkSendEqAndStep evP0 evRealP0Hybrid .A stA4Lit pt6Bytes evCoins6Vec stA5Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev7_len : checkBobLen stB2Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev7_not_dir0 : checkNotRawDir .a2b stB2Lit.pqRatchetState = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev7_dec_ev :
    checkWhisperStepAt evP0 .B stB2Lit body6Bytes evRc7 pt6Bytes stB3Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev7_dec_real :
    checkWhisperStepAt evRealP0Hybrid .B stB2Lit body6Bytes evRc7 pt6Bytes stB3Lit = true := by
  rfl_kernel

theorem stepAlice_ev5 (hA : ReachAliceReal stA4Lit) : ReachAliceReal stA5Lit :=
  stepAlice_of_send_ev check_ev6_len hA check_ev6_send

theorem stepBob_ev3 (hB : ReachBobReal stB2Lit) : ReachBobReal stB3Lit :=
  stepBob_of_recvWhisper_ev check_ev7_len hB check_ev7_dec_real

theorem realHooksAgreeOnInput_ev6 (hA : ReachAliceReal stA4Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqSendInputs evP0 evAlice4 pt6Bytes evCoins6Vec)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_initiator_ev check_ev6_len check_ev6_not_dir1
     check_ev6_not_tag4 hA heq₀,
   modelAgreesOnInput_of_pqSendInputsAt (checkPartyWF_mkEvAlice check_ev6_len) rfl heq₀
     (sendMap_eq_of_checkSendEqAndStep rfl check_ev6_send)⟩

theorem realHooksAgreeOnInput_ev7 (hB : ReachBobReal stB2Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 evBob2 (wireWhisper :: body6Bytes) evRc7)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvWhisper_responder_ev check_ev7_len check_ev7_not_dir0 hB heq₀,
   modelAgreesOnInput_of_pqRecvWhisperStep (checkPartyWF_mkEvBob check_ev7_len) rfl heq₀
     check_ev7_dec_ev check_ev7_dec_real⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard6_7
