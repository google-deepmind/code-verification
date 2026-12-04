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
# Call 3 `RealHooksAgreeOnInput evictedHooks0` Proof (Bob Pre-Key Receive)

Discharges `RealHooksAgreeOnInput evictedHooks0` on Bob's Call 3 (`recv` prekey `body2Bytes`,
`"init-1"`, caching skipped key counter 0) and exports `reachBob_ev1 : ReachBobReal stB1Lit`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard3

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.E2E (wirePrekey)
open CryptoVerification.SignalSession (Inputs pqRecvInputs)
open DY.Libsignal.Composed.Refinement.Cli (RealHooksAgreeOnInput)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (InputsEquiv preKeyOfBody?)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (modelAgreesOnInput_of_pqRecvPrekey_noneAt)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedHooks0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach (evP0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuardCore (
  ReachBobReal checkRecvPrekeyAt check_evBob0_keys check_evBob0_wf
  dirsAgreeOnInput_of_pqRecvPrekey_none_ev evBob0 evMsg2 evRc3 evRealP0Hybrid
  reachBob_of_checkRecvPrekeyAt recvMap_eq_of_checkRecvPrekeyAt_pair
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits2 (stB1Lit)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (body2Bytes pt2Bytes)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev3_prekey_parse : preKeyOfBody? body2Bytes = some evMsg2 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev3_recv_ev :
    checkRecvPrekeyAt evP0 evBob0 evMsg2 evRc3 pt2Bytes stB1Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev3_recv_real :
    checkRecvPrekeyAt evRealP0Hybrid evBob0 evMsg2 evRc3 pt2Bytes stB1Lit = true := by rfl_kernel

theorem reachBob_ev1 : ReachBobReal stB1Lit :=
  reachBob_of_checkRecvPrekeyAt check_ev3_recv_real

theorem realHooksAgreeOnInput_ev3 {i : Inputs}
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 evBob0 (wirePrekey :: body2Bytes) evRc3)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvPrekey_none_ev check_evBob0_wf rfl check_evBob0_keys heq₀,
   modelAgreesOnInput_of_pqRecvPrekey_noneAt check_evBob0_wf rfl heq₀ check_ev3_prekey_parse
     (recvMap_eq_of_checkRecvPrekeyAt_pair check_ev3_recv_ev check_ev3_recv_real)⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard3
