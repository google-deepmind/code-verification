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
# Calls 20 and 21 `RealHooksAgreeOnInput evictedHooks0` Proofs

Discharges `RealHooksAgreeOnInput evictedHooks0` on Bob's Call 20 (`send "b4"`, exporting
`stepBob_ev10 : ReachBobReal stB9Lit → ReachBobReal stB10Lit`) and Alice's Call 21 (`recv` whisper
`body20Bytes` on honest 5-chain state `evAlice11`). No `stepAlice_ev12` is needed because the
mutant binary's post-Call-21 state retains 6 receiver chains, making Call 22 vacuous via
`EvChainUnreach`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard20_21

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
  checkPartyWF_mkEvBob checkSendEqAndStep checkWhisperDecEq
  dirsAgreeOnInput_of_pqRecvWhisper_initiator_ev dirsAgreeOnInput_of_pqSendInputs_responder_ev
  evAlice11 evBob9 evCoins20Vec evRc21 evRealP0Hybrid modelAgreesOnInput_of_pqRecvWhisperAt
  realP0_eq_evHybrid sendMap_eq_of_checkSendEqAndStep stepBob_of_send_ev
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits1 (stA11Lit)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits3 (stB9Lit stB10Lit)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body20Bytes pt20Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev20_len : checkBobLen stB9Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev20_not_dir0 : checkNotRawDir .a2b stB9Lit.pqRatchetState = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev20_send :
    checkSendEqAndStep evP0 evRealP0Hybrid .B stB9Lit pt20Bytes evCoins20Vec stB10Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev21_len : checkAliceLen64 stA11Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev21_not_dir1 : checkNotRawDir .b2a stA11Lit.pqRatchetState = true := by
  rfl_kernel

private theorem check_ev21_not_tag4 : checkNotTag4Key stA11Lit.rootKey = true := by
  decide

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev21_dec_eq :
    checkWhisperDecEq evP0 evRealP0Hybrid ⟨.A, stA11Lit, 0, [0]⟩ body20Bytes evRc21 = true := by
  rfl_kernel

theorem stepBob_ev10 (hB : ReachBobReal stB9Lit) : ReachBobReal stB10Lit :=
  stepBob_of_send_ev check_ev20_len hB check_ev20_send

theorem realHooksAgreeOnInput_ev20 (hB : ReachBobReal stB9Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqSendInputs evP0 evBob9 pt20Bytes evCoins20Vec)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_responder_ev check_ev20_len check_ev20_not_dir0 hB heq₀,
   modelAgreesOnInput_of_pqSendInputsAt (checkPartyWF_mkEvBob check_ev20_len) rfl heq₀
     (sendMap_eq_of_checkSendEqAndStep rfl check_ev20_send)⟩

theorem realHooksAgreeOnInput_ev21 (hA : ReachAliceReal stA11Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 evAlice11 (wireWhisper :: body20Bytes) evRc21)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvWhisper_initiator_ev check_ev21_len check_ev21_not_dir1
     check_ev21_not_tag4 hA heq₀,
   modelAgreesOnInput_of_pqRecvWhisperAt realP0_eq_evHybrid
     (checkPartyWF_mkEvAlice check_ev21_len) rfl heq₀ check_ev21_dec_eq⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard20_21
