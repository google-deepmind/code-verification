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
# Calls 0, 1, and 2 `RealHooksAgreeOnInput evictedHooks0` Proofs

Discharges `RealHooksAgreeOnInput evictedHooks0` on Alice's Call 0 (`init`), Call 1 (`send "skip-0"`,
invoking ML-KEM-768 `keyPair` via `CompHooks0RealMlkem`), and Call 2 (`send "init-1"`), and exports
the base `ReachAliceReal` certificates `reachAlice_ev1`, `reachAlice_ev2`, and `reachAlice_ev3`
from checkpointed ground literals `stA1Lit`, `stA2Lit`, `stA3Lit`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard0_2

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.SignalSession (Inputs pqInitInputs pqSendInputs)
open DY.Libsignal.Composed.Refinement.Cli (RealHooksAgreeOnInput)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (InputsEquiv)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (
  modelAgreesOnInput_of_pqInitInputsAt modelAgreesOnInput_of_pqSendInputsAt
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedHooks0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach (evP0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuardCore (
  ReachAliceReal checkAliceLen64 checkInitStateEq checkPartyWF_mkEvAlice checkSendEqAndStep
  check_evAlice0_keys check_evAlice0_wf dirsAgreeOnInput_of_pqInitInputs_ev
  dirsAgreeOnInput_of_pqSendInputs_pending_ev evAlice0 evAlice1 evAlice2 evAliceX0 evBundleFields
  evCoins1Vec evCoins2Vec evRealP0Hybrid evTape0 initiateState_eq_of_checkInitStateEq
  reachAlice_of_checkInitStateEq realP0_eq_evHybrid sendMap_eq_of_checkSendEqAndStep
  stepAlice_of_send_ev
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits0 (
  stA1Lit stA2Lit stA3Lit
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  pt1Bytes pt2Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev0_init_ev :
    checkInitStateEq evP0 .A evAlice0.me evBundleFields evTape0 evAliceX0 ⟨.A, stA1Lit, 0, [0]⟩ = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev0_init_real :
    checkInitStateEq evRealP0Hybrid .A evAlice0.me evBundleFields evTape0 evAliceX0 ⟨.A, stA1Lit, 0, [0]⟩ = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev1_len : checkAliceLen64 stA1Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev1_send :
    checkSendEqAndStep evP0 evRealP0Hybrid .A stA1Lit pt1Bytes evCoins1Vec stA2Lit = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev2_len : checkAliceLen64 stA2Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev2_send :
    checkSendEqAndStep evP0 evRealP0Hybrid .A stA2Lit pt2Bytes evCoins2Vec stA3Lit = true := by
  rfl_kernel

theorem reachAlice_ev1 : ReachAliceReal stA1Lit :=
  reachAlice_of_checkInitStateEq check_ev0_init_real

theorem reachAlice_ev2 : ReachAliceReal stA2Lit :=
  stepAlice_of_send_ev check_ev1_len reachAlice_ev1 check_ev1_send

theorem reachAlice_ev3 : ReachAliceReal stA3Lit :=
  stepAlice_of_send_ev check_ev2_len reachAlice_ev2 check_ev2_send

theorem realHooksAgreeOnInput_ev0 {i : Inputs}
    (heq₀ : InputsEquiv i (pqInitInputs evP0 evAlice0 evBundleFields evTape0)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqInitInputs_ev check_evAlice0_wf rfl check_evAlice0_keys heq₀,
   modelAgreesOnInput_of_pqInitInputsAt check_evAlice0_wf heq₀
     ((initiateState_eq_of_checkInitStateEq rfl check_ev0_init_ev).trans
       (initiateState_eq_of_checkInitStateEq realP0_eq_evHybrid check_ev0_init_real).symm)⟩

theorem realHooksAgreeOnInput_ev1 {i : Inputs}
    (heq₀ : InputsEquiv i (pqSendInputs evP0 evAlice1 pt1Bytes evCoins1Vec)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_pending_ev check_ev1_len rfl reachAlice_ev1 heq₀,
   modelAgreesOnInput_of_pqSendInputsAt (checkPartyWF_mkEvAlice check_ev1_len) rfl heq₀
     (sendMap_eq_of_checkSendEqAndStep rfl check_ev1_send)⟩

theorem realHooksAgreeOnInput_ev2 {i : Inputs}
    (heq₀ : InputsEquiv i (pqSendInputs evP0 evAlice2 pt2Bytes evCoins2Vec)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqSendInputs_pending_ev check_ev2_len rfl reachAlice_ev2 heq₀,
   modelAgreesOnInput_of_pqSendInputsAt (checkPartyWF_mkEvAlice check_ev2_len) rfl heq₀
     (sendMap_eq_of_checkSendEqAndStep rfl check_ev2_send)⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard0_2
