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
# Calls 18 and 19 `RealHooksAgreeOnInput evictedHooks0` Proofs

Discharges `RealHooksAgreeOnInput evictedHooks0` on Alice's Call 18 (`send`, `pendingPreKey = false`)
and Bob's Call 19 (`recv` whisper `body18Bytes`), and exports single-step transitions
`stepAlice_ev11` (`stA10Lit → stA11Lit`) and `stepBob_ev9` (`stB8Lit → stB9Lit`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard18_19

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
  evAlice10 evBob8 evCoins18Vec evRc19 evRealP0Hybrid
  modelAgreesOnInput_of_pqRecvWhisperStep sendMap_eq_of_checkSendEqAndStep
  stepAlice_of_send_ev stepBob_of_recvWhisper_ev
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits1 (
  stA10Lit stA11Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits3 (
  stB8Lit stB9Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body18Bytes pt18Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev18_len : checkAliceLen64 stA10Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev18_not_dir1 : checkNotRawDir .b2a stA10Lit.pqRatchetState = true := by
  rfl_kernel

private theorem check_ev18_not_tag4 : checkNotTag4Key stA10Lit.rootKey = true := by
  decide

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev18_send :
    checkSendEqAndStep evP0 evRealP0Hybrid .A stA10Lit pt18Bytes evCoins18Vec stA11Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev19_len : checkBobLen stB8Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev19_not_dir0 : checkNotRawDir .a2b stB8Lit.pqRatchetState = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev19_dec_ev :
    checkWhisperStepAt evP0 .B stB8Lit body18Bytes evRc19 pt18Bytes stB9Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev19_dec_real :
    checkWhisperStepAt evRealP0Hybrid .B stB8Lit body18Bytes evRc19 pt18Bytes stB9Lit = true := by
  rfl_kernel

theorem stepAlice_ev11 (hA : ReachAliceReal stA10Lit) : ReachAliceReal stA11Lit :=
  stepAlice_of_send_ev check_ev18_len hA check_ev18_send

theorem stepBob_ev9 (hB : ReachBobReal stB8Lit) : ReachBobReal stB9Lit :=
  stepBob_of_recvWhisper_ev check_ev19_len hB check_ev19_dec_real

theorem realHooksAgreeOnInput_ev18 (hA : ReachAliceReal stA10Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqSendInputs evP0 evAlice10 pt18Bytes evCoins18Vec)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_initiator_ev check_ev18_len check_ev18_not_dir1
     check_ev18_not_tag4 hA heq₀,
   modelAgreesOnInput_of_pqSendInputsAt (checkPartyWF_mkEvAlice check_ev18_len) rfl heq₀
     (sendMap_eq_of_checkSendEqAndStep rfl check_ev18_send)⟩

theorem realHooksAgreeOnInput_ev19 (hB : ReachBobReal stB8Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 evBob8 (wireWhisper :: body18Bytes) evRc19)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvWhisper_responder_ev check_ev19_len check_ev19_not_dir0 hB heq₀,
   modelAgreesOnInput_of_pqRecvWhisperStep (checkPartyWF_mkEvBob check_ev19_len) rfl heq₀
     check_ev19_dec_ev check_ev19_dec_real⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard18_19
