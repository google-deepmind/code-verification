/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertData

/-!
# Kernel Certificates C2: SPQR V1 Init, ChainKey, Second Send, and Receive Transitions
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open Symbolic.BugInjection
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (spqrInitFast spqrChainKeyFast spqrSendFuelOk spqrSendFast
   spqrRecvFuelOk spqrRecvFast spqrRecvStateFast spqrRecvKeyFast)

theorem cert_spqr_init_a0 : spqrInitFast lit_keysPqr spqrA2BBytes = lit_spqrA0 := by decide +kernel
theorem cert_spqr_init_b0 : spqrInitFast lit_keysPqr spqrB2ABytes = lit_spqrB0 := by decide +kernel
theorem cert_spqr_ck1 :
    spqrKeyBytes (spqrChainKeyFast lit_keysPqr spqrA2BBytes spqrIdx1Bytes) = dagBytes 21 := by decide +kernel
theorem cert_spqr_ck2 :
    spqrKeyBytes (spqrChainKeyFast lit_keysPqr spqrA2BBytes spqrIdx2Bytes) = dagBytes 23 := by decide +kernel
theorem cert_spqr_send2_fuel :
    spqrSendFuelOk defaultKyberFuel lit_spqrA1 (ev2.coins.take 64) = true := by decide +kernel
theorem cert_spqr_send2_eval :
    spqrSendFast defaultKyberFuel lit_spqrA1 (ev2.coins.take 64) =
      some (lit_spqrA2, lit_spqrK2, dagBytes 24) := by decide +kernel
theorem cert_spqr_k2_eq : spqrKeyBytes lit_spqrK2 = dagBytes 23 := by decide +kernel
theorem cert_spqr_recv_b0_fuel :
    spqrRecvFuelOk defaultKyberFuel lit_spqrB0 (dagBytes 24) = true := by decide +kernel
theorem cert_spqr_recv_b0_state :
    spqrRecvStateFast defaultKyberFuel lit_spqrB0 (dagBytes 24) = lit_spqrB3 := by decide +kernel
theorem cert_spqr_recv_b3_fuel :
    spqrRecvFuelOk defaultKyberFuel lit_spqrB3 (dagBytes 22) = true := by decide +kernel
theorem cert_spqr_recv_b3_eval :
    spqrRecvFast defaultKyberFuel lit_spqrB3 (dagBytes 22) =
      some (lit_spqrB4, some lit_spqrKb4) := by decide +kernel
theorem cert_spqr_kb4_eq : spqrKeyBytes lit_spqrKb4 = dagBytes 21 := by decide +kernel
theorem cert_spqr_recv_a0_fuel :
    spqrRecvFuelOk defaultKyberFuel lit_spqrA0 (dagBytes 22) = true := by decide +kernel
theorem cert_spqr_recv_a0_key :
    spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel lit_spqrA0 (dagBytes 22)) = lit_saltB2A1 := by decide +kernel
theorem cert_spqr_recv_a1_fuel :
    spqrRecvFuelOk defaultKyberFuel lit_spqrA1 (dagBytes 22) = true := by decide +kernel
theorem cert_spqr_recv_a1_key :
    spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel lit_spqrA1 (dagBytes 22)) = lit_saltB2A1 := by decide +kernel
theorem cert_spqr_recv_a2_fuel :
    spqrRecvFuelOk defaultKyberFuel lit_spqrA2 (dagBytes 22) = true := by decide +kernel
theorem cert_spqr_recv_a2_key :
    spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel lit_spqrA2 (dagBytes 22)) = lit_saltB2A1 := by decide +kernel
theorem cert_spqr_recv_b4_fuel :
    spqrRecvFuelOk defaultKyberFuel lit_spqrB4 (dagBytes 22) = true := by decide +kernel
theorem cert_spqr_recv_b4_key :
    spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel lit_spqrB4 (dagBytes 22)) =
      List.replicate 32 0x00#8 := by decide +kernel

end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
