/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach -- proof-setup: allow-public-import

/-!
# Short-Answer (`.short`) 10-Online-Arm Certificates for Audit-M5 `Auth.int` (`AuthM5WIntReachShort`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Splits `.short`-mode certificates out of `AuthM5WIntReach` so both certificate modules compile
well within the per-module wall-time budget.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReachShort

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach (checkArmShortM5B
  checkArmShortM5B_canon intM5FpSt m5IntArm1 m5IntArm11 m5IntArm12 m5IntArm2 m5IntArm3 m5IntArm4
  m5IntArm5 m5IntArm6 m5IntArm7 m5IntArm8 m5IntArms_queriesInTightB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (Lin10 shiftU0Shp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_resp_on_worst nat32Shp
  qRecvArgShp qSendArgShp)

private theorem m5IntArms_light_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp intM5FpSt
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst nat32Shp (m5IntArm1 S F) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst nat32Shp (m5IntArm2 S F) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst (.prod nat32Shp nat32Shp) (m5IntArm3 S F) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst (.prod nat32Shp (.prod nat32Shp nat32Shp)) (m5IntArm4 S F) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst .fixed (m5IntArm11 S) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst (.bytes (Lin10.wireW 1)) (m5IntArm12 S) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

private theorem m5IntArm5_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    checkArmShortM5B intM5FpSt (shiftU0Shp intM5FpSt) B_resp_on_worst qSendArgShp (m5IntArm5 S F) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5IntArm6_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    checkArmShortM5B intM5FpSt (shiftU0Shp intM5FpSt) B_resp_on_worst qSendArgShp (m5IntArm6 S F) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5IntArm7_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    checkArmShortM5B intM5FpSt (shiftU0Shp intM5FpSt) B_resp_on_worst qRecvArgShp (m5IntArm7 S F) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5IntArm8_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    checkArmShortM5B intM5FpSt (shiftU0Shp intM5FpSt) B_resp_on_worst qRecvArgShp (m5IntArm8 S F) = true := by
  as_aux_lemma => kernel_rfl

theorem m5IntArms_short_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp intM5FpSt
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst nat32Shp (canonPrfHmacC tightWidths (m5IntArm1 S F)) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst nat32Shp (canonPrfHmacC tightWidths (m5IntArm2 S F)) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst (.prod nat32Shp nat32Shp) (canonPrfHmacC tightWidths (m5IntArm3 S F)) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst (.prod nat32Shp (.prod nat32Shp nat32Shp)) (canonPrfHmacC tightWidths (m5IntArm4 S F)) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst qSendArgShp (canonPrfHmacC tightWidths (m5IntArm5 S F)) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst qSendArgShp (canonPrfHmacC tightWidths (m5IntArm6 S F)) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst qRecvArgShp (canonPrfHmacC tightWidths (m5IntArm7 S F)) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst qRecvArgShp (canonPrfHmacC tightWidths (m5IntArm8 S F)) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst .fixed (canonPrfHmacC tightWidths (m5IntArm11 S)) = true ∧
    checkArmShortM5B intM5FpSt s1 B_resp_on_worst (.bytes (Lin10.wireW 1)) (canonPrfHmacC tightWidths (m5IntArm12 S)) = true := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, _, _, q11, q12⟩ := m5IntArms_queriesInTightB S F
  obtain ⟨r1, r2, r3, r4, r11, r12⟩ := m5IntArms_light_raw_short_ok S F
  exact ⟨checkArmShortM5B_canon q1 r1, checkArmShortM5B_canon q2 r2,
    checkArmShortM5B_canon q3 r3, checkArmShortM5B_canon q4 r4,
    checkArmShortM5B_canon q5 (m5IntArm5_raw_short_ok S F),
    checkArmShortM5B_canon q6 (m5IntArm6_raw_short_ok S F),
    checkArmShortM5B_canon q7 (m5IntArm7_raw_short_ok S F),
    checkArmShortM5B_canon q8 (m5IntArm8_raw_short_ok S F),
    checkArmShortM5B_canon q11 r11, checkArmShortM5B_canon q12 r12⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReachShort
