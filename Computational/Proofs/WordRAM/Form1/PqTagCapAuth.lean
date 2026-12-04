/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.PqTagCapSig  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost

/-!
# Total cost bounds for hoisted single-stage Auth reductions (`PqTagCapAuth`)

Untrusted, proofs only. Provides `ckH_totalCost_le_RAM`, `mkH_totalCost_le_RAM`,
`hmH_totalCost_le_RAM`, `a1s2H_totalCost_le_RAM`, and `a1g2H_totalCost_le_RAM`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCapAuth

open _root_.ReductionDsl (CostedReduction bits)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetRAM)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfCk1KeyKindProgH prfCkKindHandleC prfMsgKeys1KeyKindProgH prfMkKindHandleC
   prfHmac1KeyKindProgH prfHmacKindHandleC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
  (ofBudget_bits_K_cap_le prfCkKindInitC_cost_le prfCkKindHandleC_cost_le prfCkKindFinishC_cost_le
   prfMkKindInitC_cost_le prfMkKindHandleC_cost_le prfMkKindFinishC_cost_le
   prfHmacKindInitC_cost_le prfHmacKindHandleC_cost_le prfHmacKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowInitC_cost shadowFstC_cost)

private theorem stepCostBudget_ge (S : Setup) (b : QueryBudget) :
    587776 * b.q_total ^ 2 + 1175552 * b.q_total + 587776 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        32768 * (b.q_total * min b.q_total S.N_sess_tot) +
        1024 * Nat.log 2 S.N_sess_tot +
        2048 * (min b.q_total S.N_dh) ^ 2 ≤
      stepCostBudget S b := by
  have hLead : 587776 ≤ _root_.SignalPqxdh.Security.stepCostLead := by decide
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le hLead S b)
  have hEq :
      587776 * (b.q_total + 1) * (b.q_total + 1) +
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
        2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 11 * min b.q_total S.N_dh ^ 2 +
        2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot =
      (587776 * b.q_total ^ 2 + 1175552 * b.q_total + 587776 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        32768 * (b.q_total * min b.q_total S.N_sess_tot) +
        1024 * Nat.log 2 S.N_sess_tot +
        2048 * (min b.q_total S.N_dh) ^ 2) +
      (32768 * min b.q_total S.N_sess_tot +
        1024 * (b.q_total * Nat.log 2 S.N_dh) + 1024 * Nat.log 2 S.N_dh +
        1024 * (b.q_total * Nat.log 2 S.N_sess_tot) +
        256 * (min b.q_total S.N_dh * min b.q_total S.N_sess_tot)) := by ring
  rw [hEq]
  exact Nat.le_add_right _ _

/-- The hoisted `ck` reduction's total cost is within the stepwise cost budget. -/
theorem prfCk1KeyKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  dsimp only [prfCk1KeyKindProgH, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfCkKindInitC_cost_le S b
  have hHandle0 := prfCkKindHandleC_cost_le S F
  have hFinish0 := prfCkKindFinishC_cost_le S F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  simp only [shadowInitC_cost, shadowFstC_cost, _root_.ReductionDsl.Expr.cost]
  have hStep : (prfCkKindHandleC S F).cost + 32 ≤
      152694 + 38829 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
  have hMul : b.q_total * ((prfCkKindHandleC S F).cost + 32) ≤
      152694 * b.q_total + 38829 * b.q_total ^ 2 +
        32768 * (b.q_total * min b.q_total S.N_dh) := by
    calc b.q_total * ((prfCkKindHandleC S F).cost + 32)
      _ ≤ b.q_total * (152694 + 38829 * b.q_total + 32768 * min b.q_total S.N_dh) :=
        Nat.mul_le_mul_left b.q_total hStep
      _ = 152694 * b.q_total + 38829 * b.q_total ^ 2 +
            32768 * (b.q_total * min b.q_total S.N_dh) := by ring
  have hKdhSq : (min F.K_on S.N_dh) ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 := Nat.pow_le_pow_left hKdh 2
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  clear hHandle0 hStep hKro hMdQ hCap hCodec
  refine le_trans ?_ (stepCostBudget_ge S b)
  omega

/-- The hoisted `mk` reduction's total cost is within the stepwise cost budget. -/
theorem prfMsgKeys1KeyKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  dsimp only [prfMsgKeys1KeyKindProgH, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfMkKindInitC_cost_le S b
  have hHandle0 := prfMkKindHandleC_cost_le S F
  have hFinish0 := prfMkKindFinishC_cost_le S F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  simp only [shadowInitC_cost, shadowFstC_cost, _root_.ReductionDsl.Expr.cost]
  have hStep : (prfMkKindHandleC S F).cost + 32 ≤
      237407 + 70329 * b.q_total + 32768 * min b.q_total S.N_dh := by omega
  have hMul : b.q_total * ((prfMkKindHandleC S F).cost + 32) ≤
      237407 * b.q_total + 70329 * b.q_total ^ 2 +
        32768 * (b.q_total * min b.q_total S.N_dh) := by
    calc b.q_total * ((prfMkKindHandleC S F).cost + 32)
      _ ≤ b.q_total * (237407 + 70329 * b.q_total + 32768 * min b.q_total S.N_dh) :=
        Nat.mul_le_mul_left b.q_total hStep
      _ = 237407 * b.q_total + 70329 * b.q_total ^ 2 +
            32768 * (b.q_total * min b.q_total S.N_dh) := by ring
  have hKdhSq : (min F.K_on S.N_dh) ^ 2 ≤ (min b.q_total S.N_dh) ^ 2 := Nat.pow_le_pow_left hKdh 2
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  clear hHandle0 hStep hKro hMdQ hCap hCodec
  refine le_trans ?_ (stepCostBudget_ge S b)
  omega

/-- The hoisted `int` (HMAC) reduction's total cost is within the stepwise cost budget. -/
theorem prfHmac1KeyKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfHmac1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  dsimp only [prfHmac1KeyKindProgH, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfHmacKindInitC_cost_le S b
  have hHandle0 := prfHmacKindHandleC_cost_le S F
  have hFinish0 := prfHmacKindFinishC_cost_le F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hKsess : min F.K_on S.N_sess_tot ≤ min b.q_total S.N_sess_tot := by omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  simp only [shadowInitC_cost, shadowFstC_cost, _root_.ReductionDsl.Expr.cost]
  have hStep : (prfHmacKindHandleC S F).cost + 32 ≤
      1051612 + 171611 * b.q_total + 3300 * min b.q_total S.N_dh +
        15500 * min b.q_total S.N_sess_tot := by omega
  have hMul : b.q_total * ((prfHmacKindHandleC S F).cost + 32) ≤
      1051612 * b.q_total + 171611 * b.q_total ^ 2 +
        3300 * (b.q_total * min b.q_total S.N_dh) +
        15500 * (b.q_total * min b.q_total S.N_sess_tot) := by
    calc b.q_total * ((prfHmacKindHandleC S F).cost + 32)
      _ ≤ b.q_total * (1051612 + 171611 * b.q_total + 3300 * min b.q_total S.N_dh +
            15500 * min b.q_total S.N_sess_tot) :=
        Nat.mul_le_mul_left b.q_total hStep
      _ = 1051612 * b.q_total + 171611 * b.q_total ^ 2 +
            3300 * (b.q_total * min b.q_total S.N_dh) +
            15500 * (b.q_total * min b.q_total S.N_sess_tot) := by ring
  have hKonSq : F.K_on ^ 2 ≤ b.q_total ^ 2 := Nat.pow_le_pow_left hKon 2
  clear hHandle0 hStep hKro hKdh hKsess hCap hCodec
  refine le_trans ?_ (stepCostBudget_ge S b)
  omega

theorem ckH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    prfCk1KeyKindProgH_totalCost_le_stepCostBudget S b

theorem mkH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    prfMsgKeys1KeyKindProgH_totalCost_le_stepCostBudget S b

theorem hmH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfHmac1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    prfHmac1KeyKindProgH_totalCost_le_stepCostBudget S b

theorem a1s2H_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (a1s2KindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost.a1s2KindProgH_totalCost_le_stepCostBudget
      S b

theorem a1g2H_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (a1g2KindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost.a1g2KindProgH_totalCost_le_stepCostBudget
      S b

end Computational.Proofs.WordRAM.Form1.PqTagCapAuth
