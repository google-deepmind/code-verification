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
# Call 23 `RealHooksAgreeOnInput evictedHooks0` Proof

Discharges `RealHooksAgreeOnInput evictedHooks0` on Bob's Call 23 (`recv` whisper `body22Bytes` on
honest 5-chain input state `evBob10`; both `evP0` and `realP0` agree on the honest eviction).
Call 22 (`alice send "a5"`) has a 6-chain mutant input (`evFiles21`) and is discharged vacuously by
`EvChainUnreach` in `ImplTrace.lean`, as is Call 24 (`evFiles23`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard22_23

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (Inputs pqRecvInputs)
open DY.Libsignal.Composed.Refinement.Cli (RealHooksAgreeOnInput)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (InputsEquiv)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedHooks0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach (evP0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvReachInvariants (checkNotRawDir)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuardCore (
  ReachBobReal checkBobLen checkPartyWF_mkEvBob checkWhisperDecEq
  dirsAgreeOnInput_of_pqRecvWhisper_responder_ev evBob10 evRc23 evRealP0Hybrid
  modelAgreesOnInput_of_pqRecvWhisperAt realP0_eq_evHybrid
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.StateLits3 (stB10Lit)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (body22Bytes)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev23_len : checkBobLen stB10Lit = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev23_not_dir0 : checkNotRawDir .a2b stB10Lit.pqRatchetState = true := by
  rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
private theorem check_ev23_dec_eq :
    checkWhisperDecEq evP0 evRealP0Hybrid ⟨.B, stB10Lit, 1, [1]⟩ body22Bytes evRc23 = true := by
  rfl_kernel

theorem realHooksAgreeOnInput_ev23 (hB : ReachBobReal stB10Lit) {i : Inputs}
    (heq₀ : InputsEquiv i (pqRecvInputs evP0 evBob10 (wireWhisper :: body22Bytes) evRc23)) :
    RealHooksAgreeOnInput evictedHooks0 i :=
  ⟨dirsAgreeOnInput_of_pqRecvWhisper_responder_ev check_ev23_len check_ev23_not_dir0 hB heq₀,
   modelAgreesOnInput_of_pqRecvWhisperAt realP0_eq_evHybrid
     (checkPartyWF_mkEvBob check_ev23_len) rfl heq₀ check_ev23_dec_eq⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard22_23
