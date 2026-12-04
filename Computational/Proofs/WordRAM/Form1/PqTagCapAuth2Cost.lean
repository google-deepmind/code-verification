/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqT1TightHalts  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost

/-!
# Total cost of the hoisted two-stage Auth programs (`PqTagCapAuth2Cost`)

Untrusted, proofs only. These are the `totalCost ≤ stepCostBudget` bounds for the two hoisted
("H") two-stage Auth reductions `aeadCpa1KeyKindProgH` and `shcrAuth1KeyKindProgH`. The proofs
follow the non-H proofs (`Auth1KeyKindCpaBounds` / `Auth1KeyKindShcrBounds`) but use the H
per-arm bounds:

* `cpa`: handle tail 2430 instead of 2080, resume 2100, plus the `shadowInitC` / `shadowFstC`
  wrappers (`+ 8`, `+ 4`).
* `shcr`: pre / post constants 45600 instead of 45000.

The trusted `stepCostBudget` has enough slack for both.

* `aeadCpa1KeyKindProgH_totalCost_le_stepCostBudget`, `shcrAuth1KeyKindProgH_totalCost_le_stepCostBudget`
* `cpaH_totalCost_le_RAM`, `shcrH_totalCost_le_RAM`: the same bounds against `stepCostBudgetRAM`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCapAuth2Cost

open _root_.ReductionDsl (TwoStageCostedReduction bits)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetRAM)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
  (ofBudget_bits_K_cap_le ofBudget_K_on_le ofBudget_K_on1_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowInitC_cost shadowFstC_cost)

/-- The hoisted `cpa` reduction's total cost is within the stepwise cost budget. -/
theorem aeadCpa1KeyKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (aeadCpa1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  have hInit : (aeadCpa1KeyKindProgH S b).init.cost ≤ 1100 + 2 * Nat.log 2 S.N_sess_tot := by
    have h :=
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH.cpaKindInitC_cost_le
        S b
    simp only [aeadCpa1KeyKindProgH, shadowInitC_cost, _root_.ReductionDsl.Expr.cost]
    omega
  have hPre : (aeadCpa1KeyKindProgH S b).handlePre.cost ≤
      137100 + 6100 * (AuthKindFuels.ofBudget S b).K_on +
        2400 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        11300 * min (AuthKindFuels.ofBudget S b).K_on S.N_sess_tot +
        797 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2430) :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH.cpaKindHandlePreC_cost_le
      S (AuthKindFuels.ofBudget S b)
  have hPost : (aeadCpa1KeyKindProgH S b).handlePost.cost ≤
      137100 + 6100 * (AuthKindFuels.ofBudget S b).K_on +
        2400 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        11300 * min (AuthKindFuels.ofBudget S b).K_on S.N_sess_tot +
        797 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2430) :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH.cpaKindHandlePostC_cost_le
      S (AuthKindFuels.ofBudget S b)
  have hDone : (aeadCpa1KeyKindProgH S b).chDone.cost ≤ 25004 := by
    have h :=
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH.cpaKindChDoneC_cost_le
    simp only [aeadCpa1KeyKindProgH, shadowFstC_cost]
    omega
  have hRes : (aeadCpa1KeyKindProgH S b).resume.cost ≤ 38800 :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH.cpaKindResumeC_cost_le
      S
  have hFin : (aeadCpa1KeyKindProgH S b).finish.cost ≤
      204 + 620 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        1632 * (min (AuthKindFuels.ofBudget S b).K_on S.N_dh) ^ 2 +
        150 * (AuthKindFuels.ofBudget S b).K_on +
        14267 * (AuthKindFuels.ofBudget S b).K_on ^ 2 := by
    have h :=
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH.cpaKindFinishC_cost_le
        S (AuthKindFuels.ofBudget S b)
    simp only [aeadCpa1KeyKindProgH, shadowFstC_cost]
    omega
  have hBits := ofBudget_bits_K_cap_le S b
  have hKon : (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total := ofBudget_K_on_le S b
  have hKro : (AuthKindFuels.ofBudget S b).K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hMdh : min (AuthKindFuels.ofBudget S b).K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMsess : min (AuthKindFuels.ofBudget S b).K_on S.N_sess_tot ≤
      min b.q_total S.N_sess_tot := by omega
  have hMdhSq : (min (AuthKindFuels.ofBudget S b).K_on S.N_dh) ^ 2 ≤
      (min b.q_total S.N_dh) ^ 2 := Nat.pow_le_pow_left hMdh 2
  have hKonSq : (AuthKindFuels.ofBudget S b).K_on ^ 2 ≤ b.q_total ^ 2 :=
    Nat.pow_le_pow_left hKon 2
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)
  change (aeadCpa1KeyKindProgH S b).init.cost +
      b.q_total * max 1 (max (aeadCpa1KeyKindProgH S b).handlePre.cost
        (aeadCpa1KeyKindProgH S b).handlePost.cost + 32) +
      max (aeadCpa1KeyKindProgH S b).chDone.cost (aeadCpa1KeyKindProgH S b).resume.cost +
      (aeadCpa1KeyKindProgH S b).finish.cost ≤
    498016 * (b.q_total + 1) * (b.q_total + 1) +
      2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
      2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 11 * (min b.q_total S.N_dh) ^ 2 +
      2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot
  generalize (aeadCpa1KeyKindProgH S b).init.cost = cInit at hInit ⊢
  generalize (aeadCpa1KeyKindProgH S b).handlePre.cost = cPre at hPre ⊢
  generalize (aeadCpa1KeyKindProgH S b).handlePost.cost = cPost at hPost ⊢
  generalize (aeadCpa1KeyKindProgH S b).chDone.cost = cDone at hDone ⊢
  generalize (aeadCpa1KeyKindProgH S b).resume.cost = cRes at hRes ⊢
  generalize (aeadCpa1KeyKindProgH S b).finish.cost = cFin at hFin ⊢
  generalize bits (AuthKindFuels.ofBudget S b).K_cap = bCap at hBits hPre hPost
  generalize min (AuthKindFuels.ofBudget S b).K_on S.N_dh = kMdh at hMdh hMdhSq hPre hPost hFin
  generalize min (AuthKindFuels.ofBudget S b).K_on S.N_sess_tot = kMsess at hMsess hPre hPost
  generalize (AuthKindFuels.ofBudget S b).K_on = kOn at hKon hKonSq hPre hPost hFin
  generalize (AuthKindFuels.ofBudget S b).K_ro = kRo at hKro hPre hPost
  generalize min b.q_total S.N_dh = mDh at hMdh hMdhSq ⊢
  generalize min b.q_total S.N_sess_tot = mSess at hMsess ⊢
  generalize Nat.log 2 S.N_dh = lDh
  generalize Nat.log 2 S.N_sess_tot = lSess at hInit ⊢
  have hMax1 : max 1 (max cPre cPost + 32) ≤
      165062 + 15397 * b.q_total + 2400 * mDh + 11300 * mSess := by omega
  have hMulH := Nat.mul_le_mul_left b.q_total hMax1
  have hMaxDR : max cDone cRes ≤ 38800 := by omega
  generalize max 1 (max cPre cPost + 32) = mArm at hMulH ⊢
  generalize max cDone cRes = mDR at hMaxDR ⊢
  have hLog : 2 * lSess ≤ 2 ^ 10 * (b.q_total + 1) * (lDh + lSess) := by nlinarith
  have hSessNonneg : 0 ≤ 2 ^ 8 * mDh * mSess := Nat.zero_le _
  nlinarith

/-- The hoisted `shcr` reduction's total cost is within the stepwise cost budget. -/
theorem shcrAuth1KeyKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  have hInit : (shcrAuth1KeyKindProgH S b).init.cost ≤
      1200 + 8 * Nat.log 2 S.N_dh + 8 * Nat.log 2 S.N_sess_tot :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH.shcrKindInitC_cost_le
      S b
  have hPre : (shcrAuth1KeyKindProgH S b).handlePre.cost ≤
      164522 + 6000 * (AuthKindFuels.ofBudget S b).K_on +
        3200 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        797 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2080) :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH.shcrKindHandlePreC_cost_le
      S (AuthKindFuels.ofBudget S b)
  have hPost : (shcrAuth1KeyKindProgH S b).handlePost.cost ≤
      162800 + 6000 * (AuthKindFuels.ofBudget S b).K_on +
        3200 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        797 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2080) :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH.shcrKindHandlePostC_cost_le
      S (AuthKindFuels.ofBudget S b)
  have hDone : (shcrAuth1KeyKindProgH S b).chDone.cost ≤ 100 :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH.shcrKindChDoneC_cost_le
      S (AuthKindFuels.ofBudget S b)
  have hRes : (shcrAuth1KeyKindProgH S b).resume.cost ≤
      121500 + 6000 * (AuthKindFuels.ofBudget S b).K_on1 + 797 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100) :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH.shcrKindResumeC_cost_le
      S (AuthKindFuels.ofBudget S b)
  have hFin : (shcrAuth1KeyKindProgH S b).finish.cost ≤
      200 + 18000 * (AuthKindFuels.ofBudget S b).K_on :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH.shcrKindFinishC_cost_le
      S (AuthKindFuels.ofBudget S b)
  have hBits := ofBudget_bits_K_cap_le S b
  have hKon : (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total := ofBudget_K_on_le S b
  have hKon1 : (AuthKindFuels.ofBudget S b).K_on1 ≤ b.q_total := ofBudget_K_on1_le S b
  have hKro : (AuthKindFuels.ofBudget S b).K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hMdh : min (AuthKindFuels.ofBudget S b).K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)
  change (shcrAuth1KeyKindProgH S b).init.cost +
      b.q_total * max 1 (max (shcrAuth1KeyKindProgH S b).handlePre.cost
        (shcrAuth1KeyKindProgH S b).handlePost.cost + 32) +
      max (shcrAuth1KeyKindProgH S b).chDone.cost (shcrAuth1KeyKindProgH S b).resume.cost +
      (shcrAuth1KeyKindProgH S b).finish.cost ≤
    498016 * (b.q_total + 1) * (b.q_total + 1) +
      2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
      2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 11 * (min b.q_total S.N_dh) ^ 2 +
      2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot
  generalize (shcrAuth1KeyKindProgH S b).init.cost = cInit at hInit ⊢
  generalize (shcrAuth1KeyKindProgH S b).handlePre.cost = cPre at hPre ⊢
  generalize (shcrAuth1KeyKindProgH S b).handlePost.cost = cPost at hPost ⊢
  generalize (shcrAuth1KeyKindProgH S b).chDone.cost = cDone at hDone ⊢
  generalize (shcrAuth1KeyKindProgH S b).resume.cost = cRes at hRes ⊢
  generalize (shcrAuth1KeyKindProgH S b).finish.cost = cFin at hFin ⊢
  generalize bits (AuthKindFuels.ofBudget S b).K_cap = bCap at hBits hPre hPost hRes
  generalize min (AuthKindFuels.ofBudget S b).K_on S.N_dh = kMdh at hMdh hPre hPost
  generalize (AuthKindFuels.ofBudget S b).K_on = kOn at hKon hPre hPost hFin
  generalize (AuthKindFuels.ofBudget S b).K_on1 = kOn1 at hKon1 hRes
  generalize (AuthKindFuels.ofBudget S b).K_ro = kRo at hKro hPre hPost hRes
  generalize min b.q_total S.N_dh = mDh at hMdh ⊢
  generalize min b.q_total S.N_sess_tot = mSess
  generalize Nat.log 2 S.N_dh = lDh at hInit ⊢
  generalize Nat.log 2 S.N_sess_tot = lSess at hInit ⊢
  have hMax1 : max 1 (max cPre cPost + 32) ≤
      192134 + 15297 * b.q_total + 3200 * mDh := by omega
  have hMulH := Nat.mul_le_mul_left b.q_total hMax1
  have hMaxDR : max cDone cRes ≤ 149100 + 15297 * b.q_total := by omega
  have hLog : 8 * lDh + 8 * lSess ≤ 2 ^ 10 * (b.q_total + 1) * (lDh + lSess) := by nlinarith
  have hSessNonneg : 0 ≤ 2 ^ 8 * mDh * mSess := Nat.zero_le _
  nlinarith

theorem cpaH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (aeadCpa1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    aeadCpa1KeyKindProgH_totalCost_le_stepCostBudget S b

theorem shcrH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    shcrAuth1KeyKindProgH_totalCost_le_stepCostBudget S b

end Computational.Proofs.WordRAM.Form1.PqTagCapAuth2Cost
