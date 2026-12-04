/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach -- proof-setup: allow-public-import

/-!
# Short-Answer (`.short`) 10-Online-Arm Certificates for `Auth.int` (`PqCanonAuthIntReachShort`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Splits `hmArms_raw_short_ok` and `hmArms_short_ok` out of `PqCanonAuthIntReach` so both certificate
modules compile well within the per-module budget (`~265s` + `~250s`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachShort

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (B_byte0 Lin10 shiftU0Shp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_ad_short B_resp_on_worst
  checkArmB checkArmB_canon hmArm1 hmArm11 hmArm12 hmArm2 hmArm3 hmArm4 hmArm5 hmArm6 hmArm7 hmArm8
  hmArms_queriesInTightB intFpSt nat32Shp qRecvArgShp qSendArgShp)

theorem hmArms_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp intFpSt
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst nat32Shp (hmArm1 S F) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst nat32Shp (hmArm2 S F) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst (.prod nat32Shp nat32Shp) (hmArm3 S F) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst (.prod nat32Shp (.prod nat32Shp nat32Shp)) (hmArm4 S F) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst qSendArgShp (hmArm5 S F) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst qSendArgShp (hmArm6 S F) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst qRecvArgShp (hmArm7 S F) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst qRecvArgShp (hmArm8 S F) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst .fixed (hmArm11 S) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst (.bytes (Lin10.wireW 1)) (hmArm12 S) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

theorem hmArms_short_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp intFpSt
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst nat32Shp (canonPrfHmacC tightWidths (hmArm1 S F)) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst nat32Shp (canonPrfHmacC tightWidths (hmArm2 S F)) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst (.prod nat32Shp nat32Shp) (canonPrfHmacC tightWidths (hmArm3 S F)) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst (.prod nat32Shp (.prod nat32Shp nat32Shp)) (canonPrfHmacC tightWidths (hmArm4 S F)) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst qSendArgShp (canonPrfHmacC tightWidths (hmArm5 S F)) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst qSendArgShp (canonPrfHmacC tightWidths (hmArm6 S F)) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst qRecvArgShp (canonPrfHmacC tightWidths (hmArm7 S F)) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst qRecvArgShp (canonPrfHmacC tightWidths (hmArm8 S F)) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst .fixed (canonPrfHmacC tightWidths (hmArm11 S)) = true ∧
    checkArmB .short B_byte0 B_ad_short intFpSt s1 B_resp_on_worst (.bytes (Lin10.wireW 1)) (canonPrfHmacC tightWidths (hmArm12 S)) = true := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, _, _, q11, q12⟩ := hmArms_queriesInTightB S F
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r11, r12⟩ := hmArms_raw_short_ok S F
  exact ⟨checkArmB_canon (Or.inr rfl) q1 r1, checkArmB_canon (Or.inr rfl) q2 r2,
    checkArmB_canon (Or.inr rfl) q3 r3, checkArmB_canon (Or.inr rfl) q4 r4,
    checkArmB_canon (Or.inr rfl) q5 r5, checkArmB_canon (Or.inr rfl) q6 r6,
    checkArmB_canon (Or.inr rfl) q7 r7, checkArmB_canon (Or.inr rfl) q8 r8,
    checkArmB_canon (Or.inr rfl) q11 r11, checkArmB_canon (Or.inr rfl) q12 r12⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachShort
