/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalSpqr1 -- proof-setup: allow-public-import

/-!
# SPQR V1 Call 4 Decapsulation & `ownKeys` Evaluations (`SignalMsgCanonicalMacCli`)

Isolates Call 4 SPQR V1 `mlkem768Decaps` and `ownKeys` evaluations (`< 6 GiB` RSS).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr4

open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (
  spqrRecvFast spqrRecvFuelOk spqrRecvKeyFast spqrRecvStateFast
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (pqMsg3Bytes salt3Bytes)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval (leBytes_eq_leBytesFast)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr1 (
  ownKeyA0Bytes ownKeyB1Bytes ownKeyB2Bytes spqrStA0Bytes spqrStA1Bytes spqrStA2Bytes
  spqrStB1Bytes spqrStB2Bytes
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

local macro "fast_spqr_bool" : tactic =>
  `(tactic| (
    dsimp -failIfUnchanged only [ownKeyA0Bytes, ownKeyB1Bytes, ownKeyB2Bytes, pqMsg3Bytes, salt3Bytes]
    simp -failIfUnchanged only [leBytes_eq_leBytesFast]
    decide +kernel))

local macro "fast_spqr_eq" : tactic =>
  `(tactic| exact beq_iff_eq.mp (by fast_spqr_bool))

private theorem spqr_c4_fuel :
    spqrRecvFuelOk defaultKyberFuel spqrStA1Bytes pqMsg3Bytes = true := by
  unfold spqrStA1Bytes; fast_spqr_bool
private theorem spqr_c4_recv :
    spqrRecvFast defaultKyberFuel spqrStA1Bytes pqMsg3Bytes =
      some (spqrStA2Bytes, some salt3Bytes) := by
  unfold spqrStA1Bytes spqrStA2Bytes; fast_spqr_eq

theorem spqr_call4_facts :
    spqrRecvFuelOk defaultKyberFuel spqrStA1Bytes pqMsg3Bytes = true ∧
    spqrRecvFast defaultKyberFuel spqrStA1Bytes pqMsg3Bytes =
      some (spqrStA2Bytes, some salt3Bytes) ∧
    spqrRecvStateFast defaultKyberFuel spqrStA1Bytes pqMsg3Bytes = spqrStA2Bytes ∧
    spqrRecvKeyFast defaultKyberFuel spqrStA1Bytes pqMsg3Bytes = salt3Bytes := by
  refine ⟨spqr_c4_fuel, spqr_c4_recv, ?_, ?_⟩
  · unfold spqrRecvStateFast; rw [spqr_c4_recv]
  · unfold spqrRecvKeyFast; rw [spqr_c4_recv]

private theorem ok_f_a0 : spqrRecvFuelOk defaultKyberFuel spqrStA0Bytes pqMsg3Bytes = true := by
  unfold spqrStA0Bytes; fast_spqr_bool
private theorem ok_f_b1 : spqrRecvFuelOk defaultKyberFuel spqrStB1Bytes pqMsg3Bytes = true := by
  unfold spqrStB1Bytes; fast_spqr_bool
private theorem ok_f_b2 : spqrRecvFuelOk defaultKyberFuel spqrStB2Bytes pqMsg3Bytes = true := by
  unfold spqrStB2Bytes; fast_spqr_bool
private theorem ok_k_a0 : spqrRecvKeyFast defaultKyberFuel spqrStA0Bytes pqMsg3Bytes = ownKeyA0Bytes := by
  unfold spqrStA0Bytes; fast_spqr_eq
private theorem ok_k_b1 : spqrRecvKeyFast defaultKyberFuel spqrStB1Bytes pqMsg3Bytes = ownKeyB1Bytes := by
  unfold spqrStB1Bytes; fast_spqr_eq
private theorem ok_k_b2 : spqrRecvKeyFast defaultKyberFuel spqrStB2Bytes pqMsg3Bytes = ownKeyB2Bytes := by
  unfold spqrStB2Bytes; fast_spqr_eq

theorem call4_ownKeys_facts :
    spqrRecvFuelOk defaultKyberFuel spqrStA0Bytes pqMsg3Bytes = true ∧
    spqrRecvFuelOk defaultKyberFuel spqrStA1Bytes pqMsg3Bytes = true ∧
    spqrRecvFuelOk defaultKyberFuel spqrStB1Bytes pqMsg3Bytes = true ∧
    spqrRecvFuelOk defaultKyberFuel spqrStB2Bytes pqMsg3Bytes = true ∧
    spqrRecvKeyFast defaultKyberFuel spqrStA0Bytes pqMsg3Bytes = ownKeyA0Bytes ∧
    spqrRecvKeyFast defaultKyberFuel spqrStA1Bytes pqMsg3Bytes = salt3Bytes ∧
    spqrRecvKeyFast defaultKyberFuel spqrStB1Bytes pqMsg3Bytes = ownKeyB1Bytes ∧
    spqrRecvKeyFast defaultKyberFuel spqrStB2Bytes pqMsg3Bytes = ownKeyB2Bytes :=
  ⟨ok_f_a0, spqr_c4_fuel, ok_f_b1, ok_f_b2, ok_k_a0, spqr_call4_facts.2.2.2, ok_k_b1, ok_k_b2⟩

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr4
