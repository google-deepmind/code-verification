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
# Calls 10 and 11 `RealHooksAgreeOnInput evictedHooks0` Proofs

Discharges `RealHooksAgreeOnInput evictedHooks0` on Alice's Call 10 (`send`, `pendingPreKey = false`)
and Bob's Call 11 (`recv` whisper `body10Bytes`), and exports single-step transitions
`stepAlice_ev7` (`stA6Lit → stA7Lit`) and `stepBob_ev5` (`stB4Lit → stB5Lit`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard10_11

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
  evAlice6 evBob4 evCoins10Vec evRc11 evRealP0Hybrid
  modelAgreesOnInput_of_pqRecvWhisperStep sendMap_eq_of_checkSendEqAndStep
  stepAlice_of_send_ev stepBob_of_recvWhisper_ev
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits0 (
  stA6Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits1 (
  stA7Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits2 (
  stB4Lit stB5Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body10Bytes pt10Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev10_len : checkAliceLen64 stA6Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev10_not_dir1 : checkNotRawDir .b2a stA6Lit.pqRatchetState = true := by
  rfl_kernel

private theorem check_ev10_not_tag4 : checkNotTag4Key stA6Lit.rootKey = true := by
  decide

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev10_send :
    checkSendEqAndStep evP0 evRealP0Hybrid .A stA6Lit pt10Bytes evCoins10Vec stA7Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev11_len : checkBobLen stB4Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev11_not_dir0 : checkNotRawDir .a2b stB4Lit.pqRatchetState = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev11_dec_ev :
    checkWhisperStepAt evP0 .B stB4Lit body10Bytes evRc11 pt10Bytes stB5Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev11_dec_real :
    checkWhisperStepAt evRealP0Hybrid .B stB4Lit body10Bytes evRc11 pt10Bytes stB5Lit = true := by
  rfl_kernel

theorem stepAlice_ev7 (hA : ReachAliceReal stA6Lit) : ReachAliceReal stA7Lit :=
  stepAlice_of_send_ev check_ev10_len hA check_ev10_send

theorem stepBob_ev5 (hB : ReachBobReal stB4Lit) : ReachBobReal stB5Lit :=
  stepBob_of_recvWhisper_ev check_ev11_len hB check_ev11_dec_real

theorem realHooksAgreeOnInput_ev10 (hA : ReachAliceReal stA6Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqSendInputs evP0 evAlice6 pt10Bytes evCoins10Vec)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_initiator_ev check_ev10_len check_ev10_not_dir1
     check_ev10_not_tag4 hA heq₀,
   modelAgreesOnInput_of_pqSendInputsAt (checkPartyWF_mkEvAlice check_ev10_len) rfl heq₀
     (sendMap_eq_of_checkSendEqAndStep rfl check_ev10_send)⟩

theorem realHooksAgreeOnInput_ev11 (hB : ReachBobReal stB4Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 evBob4 (wireWhisper :: body10Bytes) evRc11)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvWhisper_responder_ev check_ev11_len check_ev11_not_dir0 hB heq₀,
   modelAgreesOnInput_of_pqRecvWhisperStep (checkPartyWF_mkEvBob check_ev11_len) rfl heq₀
     check_ev11_dec_ev check_ev11_dec_real⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard10_11
