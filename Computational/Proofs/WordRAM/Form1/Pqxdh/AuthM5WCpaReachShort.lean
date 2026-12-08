/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach -- proof-setup: allow-public-import

/-!
# Short-Answer (`.short`) & Init Certificates for Audit-M5 `Auth.cpa` (`AuthM5WCpaReachShort`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Splits `.short`-mode certificates (plus `init` `.worst`/`.short` certificates) out of
`AuthM5WCpaReach` so both certificate modules compile well within the per-module wall-time budget.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReachShort

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (cpaM5KindChDoneHC
  cpaM5KindFinishHC cpaM5KindInitHC cpaM5KindResumeHC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach (checkCpaArmShortB
  checkCpaArmShortB_canon checkCpaChDoneB checkCpaChDoneB_canon checkCpaFinB checkCpaFinB_canon
  checkCpaInitB checkCpaInitB_canon checkCpaResumeShortB checkCpaResumeShortB_canon
  checkCpaSendPreShortB checkCpaSendPreShortB_canon cpaChOutS cpaM5Arm1 cpaM5Arm11 cpaM5Arm12
  cpaM5Arm2 cpaM5Arm3 cpaM5Arm4 cpaM5Arm5Post cpaM5Arm5Pre cpaM5Arm6Post cpaM5Arm6Pre cpaM5Arm7
  cpaM5Arm8 cpaM5FpS cpaM5PayS cpaYInS liftPrimToHmC m5CpaArms_queriesInTightB
  m5CpaNonStep_queriesInTightB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (B_byte0 Lin10 shiftU0Shp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_pend_arg B_pend_expr
  B_resp_on_worst nat32Shp qRecvArgShp qSendArgShp)

private theorem m5CpaInit_raw_worst_ok (S : Setup) (b : QueryBudget) :
    checkCpaInitB .worst B_byte0 cpaM5FpS (liftPrimToHmC (cpaM5KindInitHC S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaInit_raw_short_ok (S : Setup) (b : QueryBudget) :
    checkCpaInitB .short B_byte0 cpaM5FpS (liftPrimToHmC (cpaM5KindInitHC S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaChDone_raw_short_ok :
    checkCpaChDoneB .short cpaM5FpS cpaChOutS (liftPrimToHmC cpaM5KindChDoneHC) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaResume_raw_short_ok (S : Setup) :
    checkCpaResumeShortB cpaM5FpS cpaM5PayS cpaYInS (shiftU0Shp cpaM5FpS)
      B_resp_on_worst (liftPrimToHmC (cpaM5KindResumeHC S)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaFinish_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaFinB .short B_pend_expr B_pend_arg cpaM5FpS cpaYInS
      (liftPrimToHmC (cpaM5KindFinishHC S F)) = true := by
  as_aux_lemma => kernel_rfl

theorem m5CpaNonStep_init_and_short_ok (S : Setup) (b : QueryBudget) (F : AuthKindFuels) :
    checkCpaInitB .worst B_byte0 cpaM5FpS
      (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindInitHC S b))) = true ∧
    checkCpaInitB .short B_byte0 cpaM5FpS
      (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindInitHC S b))) = true ∧
    checkCpaChDoneB .short cpaM5FpS cpaChOutS
      (canonPrfHmacC tightWidths (liftPrimToHmC cpaM5KindChDoneHC)) = true ∧
    checkCpaResumeShortB cpaM5FpS cpaM5PayS cpaYInS (shiftU0Shp cpaM5FpS)
      B_resp_on_worst (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindResumeHC S))) = true ∧
    checkCpaFinB .short B_pend_expr B_pend_arg cpaM5FpS cpaYInS
      (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindFinishHC S F))) = true := by
  obtain ⟨qInit, qCD, qRes, qFin⟩ := m5CpaNonStep_queriesInTightB S b F
  exact ⟨checkCpaInitB_canon (Or.inl rfl) qInit (m5CpaInit_raw_worst_ok S b),
    checkCpaInitB_canon (Or.inr rfl) qInit (m5CpaInit_raw_short_ok S b),
    checkCpaChDoneB_canon (Or.inr rfl) qCD m5CpaChDone_raw_short_ok,
    checkCpaResumeShortB_canon qRes (m5CpaResume_raw_short_ok S),
    checkCpaFinB_canon (Or.inr rfl) qFin (m5CpaFinish_raw_short_ok S F)⟩

private theorem m5CpaArms_light_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp cpaM5FpS
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst nat32Shp (liftPrimToHmC (cpaM5Arm1 S F)) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst nat32Shp (liftPrimToHmC (cpaM5Arm2 S F)) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst (.prod nat32Shp nat32Shp) (liftPrimToHmC (cpaM5Arm3 S F)) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst (.prod nat32Shp (.prod nat32Shp nat32Shp)) (liftPrimToHmC (cpaM5Arm4 S F)) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst .fixed (liftPrimToHmC (cpaM5Arm11 S)) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst (.bytes (Lin10.wireW 1)) (liftPrimToHmC (cpaM5Arm12 S)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

private theorem m5CpaArm5Pre_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaSendPreShortB cpaM5FpS (shiftU0Shp cpaM5FpS) cpaChOutS cpaM5PayS cpaM5FpS
      B_resp_on_worst (liftPrimToHmC (cpaM5Arm5Pre S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaArm6Pre_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaSendPreShortB cpaM5FpS (shiftU0Shp cpaM5FpS) cpaChOutS cpaM5PayS cpaM5FpS
      B_resp_on_worst (liftPrimToHmC (cpaM5Arm6Pre S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaArm5Post_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaArmShortB cpaM5FpS (shiftU0Shp cpaM5FpS) B_resp_on_worst
      qSendArgShp (liftPrimToHmC (cpaM5Arm5Post S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaArm6Post_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaArmShortB cpaM5FpS (shiftU0Shp cpaM5FpS) B_resp_on_worst
      qSendArgShp (liftPrimToHmC (cpaM5Arm6Post S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaArm7_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaArmShortB cpaM5FpS (shiftU0Shp cpaM5FpS) B_resp_on_worst
      qRecvArgShp (liftPrimToHmC (cpaM5Arm7 S F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem m5CpaArm8_raw_short_ok (S : Setup) (F : AuthKindFuels) :
    checkCpaArmShortB cpaM5FpS (shiftU0Shp cpaM5FpS) B_resp_on_worst
      qRecvArgShp (liftPrimToHmC (cpaM5Arm8 S F)) = true := by
  as_aux_lemma => kernel_rfl

theorem m5CpaArms_short_ok (S : Setup) (F : AuthKindFuels) :
    let s1 := shiftU0Shp cpaM5FpS
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst nat32Shp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm1 S F))) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst nat32Shp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm2 S F))) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst (.prod nat32Shp nat32Shp) (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm3 S F))) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst (.prod nat32Shp (.prod nat32Shp nat32Shp)) (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm4 S F))) = true ∧
    checkCpaSendPreShortB cpaM5FpS s1 cpaChOutS cpaM5PayS cpaM5FpS B_resp_on_worst (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm5Pre S F))) = true ∧
    checkCpaSendPreShortB cpaM5FpS s1 cpaChOutS cpaM5PayS cpaM5FpS B_resp_on_worst (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm6Pre S F))) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst qSendArgShp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm5Post S F))) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst qSendArgShp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm6Post S F))) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst qRecvArgShp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm7 S F))) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst qRecvArgShp (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm8 S F))) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst .fixed (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm11 S))) = true ∧
    checkCpaArmShortB cpaM5FpS s1 B_resp_on_worst (.bytes (Lin10.wireW 1)) (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm12 S))) = true := by
  obtain ⟨q1, q2, q3, q4, q5p, q6p, q5q, q6q, q7, q8, _, _, q11, q12⟩ := m5CpaArms_queriesInTightB S F
  obtain ⟨r1, r2, r3, r4, r11, r12⟩ := m5CpaArms_light_raw_short_ok S F
  exact ⟨checkCpaArmShortB_canon q1 r1, checkCpaArmShortB_canon q2 r2,
    checkCpaArmShortB_canon q3 r3, checkCpaArmShortB_canon q4 r4,
    checkCpaSendPreShortB_canon q5p (m5CpaArm5Pre_raw_short_ok S F),
    checkCpaSendPreShortB_canon q6p (m5CpaArm6Pre_raw_short_ok S F),
    checkCpaArmShortB_canon q5q (m5CpaArm5Post_raw_short_ok S F),
    checkCpaArmShortB_canon q6q (m5CpaArm6Post_raw_short_ok S F),
    checkCpaArmShortB_canon q7 (m5CpaArm7_raw_short_ok S F),
    checkCpaArmShortB_canon q8 (m5CpaArm8_raw_short_ok S F),
    checkCpaArmShortB_canon q11 r11, checkCpaArmShortB_canon q12 r12⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReachShort
