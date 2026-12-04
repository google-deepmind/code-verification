/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalSpqr1 -- proof-setup: allow-public-import

/-!
# SPQR V1 Call 3 Encapsulation Evaluations (`SignalMsgCanonicalMacCli`)

Isolates Call 3 SPQR V1 `mlkem768Encaps1` evaluation (`< 5 GiB` RSS).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr3

open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (
  spqrSendFast spqrSendFuelOk spqrSendKeyFast spqrSendMsgFast spqrSendStateFast
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (pqMsg3Bytes salt3Bytes)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval (leBytes_eq_leBytesFast)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr1 (
  spqrStB1Bytes spqrStB2Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

attribute [local semireducible] CryptoVerification.LibsignalSpqrV1.MlKem.fromSeed

local macro "fast_spqr_bool" : tactic =>
  `(tactic| (
    dsimp -failIfUnchanged only [pqMsg3Bytes, salt3Bytes]
    simp -failIfUnchanged only [leBytes_eq_leBytesFast]
    decide +kernel))

local macro "fast_spqr_eq" : tactic =>
  `(tactic| exact beq_iff_eq.mp (by fast_spqr_bool))

private theorem spqr_c3_fuel :
    spqrSendFuelOk defaultKyberFuel spqrStB1Bytes [] = true := by
  unfold spqrStB1Bytes; fast_spqr_bool
private theorem spqr_c3_send :
    spqrSendFast defaultKyberFuel spqrStB1Bytes [] =
      some (spqrStB2Bytes, salt3Bytes, pqMsg3Bytes) := by
  unfold spqrStB1Bytes spqrStB2Bytes; fast_spqr_eq

theorem spqr_call3_facts :
    spqrSendFuelOk defaultKyberFuel spqrStB1Bytes [] = true ∧
    spqrSendFast defaultKyberFuel spqrStB1Bytes [] =
      some (spqrStB2Bytes, salt3Bytes, pqMsg3Bytes) ∧
    spqrSendStateFast defaultKyberFuel spqrStB1Bytes [] = spqrStB2Bytes ∧
    spqrSendKeyFast defaultKyberFuel spqrStB1Bytes [] = salt3Bytes ∧
    spqrSendMsgFast defaultKyberFuel spqrStB1Bytes [] = pqMsg3Bytes := by
  refine ⟨spqr_c3_fuel, spqr_c3_send, ?_, ?_, ?_⟩
  · unfold spqrSendStateFast; rw [spqr_c3_send]
  · unfold spqrSendKeyFast; rw [spqr_c3_send]
  · unfold spqrSendMsgFast; rw [spqr_c3_send]

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr3
