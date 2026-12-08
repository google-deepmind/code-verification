/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFix
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.PqxdhIoFacts

/-!
# Cost, Query, Block, and Per-Kind Bounds for One-Key Auth `ck`, `mk`, and `int`
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfBounds

public section

open Computational.Proofs.SignalPqxdh.PqxdhIoFacts (
  ioHonest_auth_hmacPrf ioHonest_auth_msgKeyPrf ioHonest_auth_prim)

set_option autoImplicit false

open _root_.ReductionDsl (CostedReduction bits pqAtomicSamplers_sizeHonest)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded authQueryKind authKindCounts
  authPrimIfacePrimQueryWeight authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  gredBlockBounded_atomic_of_totalCost_le one_le_pqAtomicSamplers_sCost
  one_le_pqAuthPrimIface_qCost one_le_pqAuthChalIface_qCost
  one_le_msgKeyPrfOracle_qCost one_le_hmacPrfOracle_qCost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (
  prfCkKindInitC prfCkKindHandleC prfCkKindFinishC prfCk1KeyKindProg
  prfMkKindInitC prfMkKindHandleC prfMkKindFinishC prfMsgKeys1KeyKindProg
  prfHmacKindInitC prfHmacKindHandleC prfHmacKindFinishC prfHmac1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost (
  ofBudget_bits_K_cap_le ofBudget_M_dh_le_M_on
  prfCkKindInitC_cost_le prfCkKindHandleC_cost_le prfCkKindFinishC_cost_le
  prfCkKindHandleC_costAt_kind0_le prfCkKindHandleC_costAt_kind1_le
  prfCkKindInitC_queries_prim_le prfCkKindHandleC_queries_prim_le prfCkKindFinishC_queries_prim_le
  prfCk1KeyKindProg_size_le
  prfMkKindInitC_cost_le prfMkKindHandleC_cost_le prfMkKindFinishC_cost_le
  prfMkKindHandleC_costAt_kind0_le prfMkKindHandleC_costAt_kind1_le
  prfMkKindInitC_queries_prim_le prfMkKindHandleC_queries_prim_le prfMkKindFinishC_queries_prim_le
  prfMsgKeys1KeyKindProg_size_le
  prfHmacKindInitC_cost_le prfHmacKindHandleC_cost_le prfHmacKindFinishC_cost_le
  prfHmacKindHandleC_costAt_kind0_le prfHmacKindHandleC_costAt_kind1_le
  prfHmacKindInitC_queries_prim_le prfHmacKindHandleC_queries_prim_le
  prfHmacKindFinishC_queries_prim_le prfHmac1KeyKindProg_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  avl_split_budget_le)

private theorem stepCostBudget_ge_of_lead {L : Nat}
    (hL : L ≤ _root_.SignalPqxdh.Security.stepCostLead) (S : Setup) (b : QueryBudget) :
    L * b.q_total ^ 2 + 2 * L * b.q_total + L +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        32768 * (b.q_total * min b.q_total S.N_sess_tot) +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2 ≤
      stepCostBudget S b := by
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le hL S b)
  have hEq : L * (b.q_total + 1) * (b.q_total + 1) +
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
        2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 11 * min b.q_total S.N_dh ^ 2 + 2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot =
      (L * b.q_total ^ 2 + 2 * L * b.q_total + L +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        32768 * (b.q_total * min b.q_total S.N_sess_tot) +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2) +
      (32768 * min b.q_total S.N_sess_tot + 1024 * (b.q_total * Nat.log 2 S.N_dh) + 1024 * Nat.log 2 S.N_dh +
        1024 * (b.q_total * Nat.log 2 S.N_sess_tot) + 256 * (min b.q_total S.N_dh * min b.q_total S.N_sess_tot)) :=
            by ring
  rw [hEq]
  exact Nat.le_add_right _ _

private theorem authPrf_totalCost_le (S : Setup) (b : QueryBudget)
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface _root_.ReductionDsl.pqAtomicSig T}
    {rIn out : _root_.ReductionDsl.Ty _root_.ReductionDsl.pqAtomicSig}
    (R : CostedReduction _root_.ReductionDsl.pqAtomicOps I (SignalPqxdh.authSpec S) (authCodec S) rIn .unit .bool
        out)
    (hU : I.uCost ≤ 1) (c0 c1 cDh cSe : Nat)
    (hStep : R.handle.cost + 32 ≤ c0 + c1 * b.q_total + cDh * min b.q_total S.N_dh + cSe *
        min b.q_total S.N_sess_tot)
    (hRem : R.init.cost + (c0 * b.q_total + c1 * b.q_total ^ 2 +
        cDh * (b.q_total * min b.q_total S.N_dh) + cSe * (b.q_total * min b.q_total S.N_sess_tot)) +
            R.finish.cost ≤
      498016 * b.q_total ^ 2 + 2 * 498016 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        32768 * (b.q_total * min b.q_total S.N_sess_tot) +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2) :
    R.totalCost b.q_total ≤ stepCostBudget S b := by
  dsimp only [CostedReduction.totalCost]
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  have hMul : b.q_total * (R.handle.cost + 32) ≤
      c0 * b.q_total + c1 * b.q_total ^ 2 +
        cDh * (b.q_total * min b.q_total S.N_dh) + cSe * (b.q_total * min b.q_total S.N_sess_tot) :=
    (Nat.mul_le_mul_left b.q_total hStep).trans_eq (by ring)
  exact le_trans (by omega) (stepCostBudget_ge_of_lead _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)

theorem prfCk1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let F := AuthKindFuels.ofBudget S b
  have hI := prfCkKindInitC_cost_le S b
  have hH := prfCkKindHandleC_cost_le S F
  have hF := prfCkKindFinishC_cost_le S F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hKdhSq := Nat.pow_le_pow_left hKdh 2
  have hKonSq := Nat.pow_le_pow_left hKon 2
  exact authPrf_totalCost_le S b (prfCk1KeyKindProg S b) le_rfl 151112 38829 32768 0
    (by dsimp only [prfCk1KeyKindProg]; dsimp only [F] at hH hKon hKro hKdh hMdQ hCap; omega)
    (by dsimp only [prfCk1KeyKindProg]; dsimp only [F] at hI hF hKon hKdh hKdhSq hKonSq; omega)

theorem prfMsgKeys1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let F := AuthKindFuels.ofBudget S b
  have hI := prfMkKindInitC_cost_le S b
  have hH := prfMkKindHandleC_cost_le S F
  have hF := prfMkKindFinishC_cost_le S F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hKdhSq := Nat.pow_le_pow_left hKdh 2
  have hKonSq := Nat.pow_le_pow_left hKon 2
  exact authPrf_totalCost_le S b (prfMsgKeys1KeyKindProg S b) le_rfl 235112 70329 32768 0
    (by dsimp only [prfMsgKeys1KeyKindProg]; dsimp only [F] at hH hKon hKro hKdh hMdQ hCap; omega)
    (by dsimp only [prfMsgKeys1KeyKindProg]; dsimp only [F] at hI hF hKon hKdh hKdhSq hKonSq; omega)

theorem prfHmac1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfHmac1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let F := AuthKindFuels.ofBudget S b
  have hI := prfHmacKindInitC_cost_le S b
  have hH := prfHmacKindHandleC_cost_le S F
  have hF := prfHmacKindFinishC_cost_le F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hKsess : min F.K_on S.N_sess_tot ≤ min b.q_total S.N_sess_tot := by omega
  have hMdQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hMsQ : min b.q_total S.N_sess_tot ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hKonSq := Nat.pow_le_pow_left hKon 2
  have hqq : b.q_total ≤ b.q_total ^ 2 := Nat.le_self_pow (by decide) _
  exact authPrf_totalCost_le S b (prfHmac1KeyKindProg S b) le_rfl 1051612 171611 3300 15500
    (by dsimp only [prfHmac1KeyKindProg]; dsimp only [F] at hH hKon hKro hKdh hKsess hMdQ hMsQ hCap; omega)
    (by dsimp only [prfHmac1KeyKindProg]; dsimp only [F] at hI hF hKon hKdh hKonSq hqq; omega)

theorem prfCk1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProg S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
        primQueryBudget S b := by
  let F := AuthKindFuels.ofBudget S b
  have hI := prfCkKindInitC_queries_prim_le S b
  have hH := prfCkKindHandleC_queries_prim_le S F
  have hF := prfCkKindFinishC_queries_prim_le S F
  dsimp only [prfCk1KeyKindProg, CostedReduction.totalQueries]
  unfold primQueryBudget
  nlinarith

theorem prfMsgKeys1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
        primQueryBudget S b := by
  let F := AuthKindFuels.ofBudget S b
  have hI := prfMkKindInitC_queries_prim_le S b
  have hH := prfMkKindHandleC_queries_prim_le S F
  have hF := prfMkKindFinishC_queries_prim_le S F
  dsimp only [prfMsgKeys1KeyKindProg, CostedReduction.totalQueries]
  unfold primQueryBudget
  nlinarith

theorem prfHmac1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfHmac1KeyKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
        primQueryBudget S b := by
  let F := AuthKindFuels.ofBudget S b
  have hI := prfHmacKindInitC_queries_prim_le S b
  have hH := prfHmacKindHandleC_queries_prim_le S F
  have hF := prfHmacKindFinishC_queries_prim_le F
  dsimp only [prfHmac1KeyKindProg, CostedReduction.totalQueries]
  unfold primQueryBudget
  nlinarith

theorem prfCk1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfCk1KeyKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    one_le_pqAuthPrimIface_qCost one_le_pqAtomicSamplers_sCost S b ℓ (prfCk1KeyKindProg S b)
    (prfCk1KeyKindProg_totalCost_le_stepCostBudget S b) (prfCk1KeyKindProg_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_prim S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
        (Auth1KeyKindPrfFixCk.prfCk1KeyKindProg_fix S b)

theorem prfMsgKeys1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfMsgKeys1KeyKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    (one_le_pqAuthChalIface_qCost one_le_msgKeyPrfOracle_qCost) one_le_pqAtomicSamplers_sCost S b ℓ
        (prfMsgKeys1KeyKindProg S b)
    (prfMsgKeys1KeyKindProg_totalCost_le_stepCostBudget S b) (prfMsgKeys1KeyKindProg_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_msgKeyPrf S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
        (Auth1KeyKindPrfFixMk.prfMsgKeys1KeyKindProg_fix S b)

theorem prfHmac1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfHmac1KeyKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    (one_le_pqAuthChalIface_qCost one_le_hmacPrfOracle_qCost) one_le_pqAtomicSamplers_sCost S b ℓ
        (prfHmac1KeyKindProg S b)
    (prfHmac1KeyKindProg_totalCost_le_stepCostBudget S b) (prfHmac1KeyKindProg_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_hmacPrf S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
        (Auth1KeyKindPrfFixHm.prfHmac1KeyKindProg_fix S b)

private theorem authPrf_costByKind_of (S : Setup) (b : QueryBudget)
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface _root_.ReductionDsl.pqAtomicSig T}
    {rIn out : _root_.ReductionDsl.Ty _root_.ReductionDsl.pqAtomicSig}
    (R : CostedReduction _root_.ReductionDsl.pqAtomicOps I (SignalPqxdh.authSpec S) (authCodec S) rIn .unit .bool
        out)
    (hU : I.uCost ≤ 1) {B0 : Nat}
    (h0 : ∀ s q, authQueryKind q = 0 → R.handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B0)
    (h1 : ∀ s q, authQueryKind q = 1 →
      R.handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4420 *
          bits (AuthKindFuels.ofBudget S b).K_cap + 1650)
    (hB0 : let F := AuthKindFuels.ofBudget S b
      R.init.cost + F.M_on * (B0 + 32) + F.M_off * (4420 * bits F.K_cap + 1750) + R.finish.cost ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) + 2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on + 2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess) :
    R.CostBoundedByKind authQueryKind (authKindCounts b) (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  refine costBoundedByKind_fin2_of_armCosts R authQueryKind (authKindCounts b) h0 h1 ?_
  set F := AuthKindFuels.ofBudget S b
  have hQ0 : authKindCounts b 0 = F.M_on := rfl
  have hQ1 : authKindCounts b 1 = F.M_off := rfl
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hQ0, hQ1, hCodec, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
  have hOff : F.M_off * (4420 * bits F.K_cap + 1650 + 32) ≤ F.M_off * (4420 * bits F.K_cap + 1750) :=
    Nat.mul_le_mul_left F.M_off (by omega)
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left hOff _) _) hB0

theorem prfCk1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  let F := AuthKindFuels.ofBudget S b
  refine authPrf_costByKind_of S b (prfCk1KeyKindProg S b) le_rfl (prfCkKindHandleC_costAt_kind0_le S F)
    (fun s q hk => (prfCkKindHandleC_costAt_kind1_le S F s q hk).trans (by dsimp only [F]; omega)) ?_
  dsimp only [prfCk1KeyKindProg]
  have hI := prfCkKindInitC_cost_le S b
  have hFin := prfCkKindFinishC_cost_le S F
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
  have hAvl := avl_split_budget_le F.M_on F.M_off
  have hCapEq : F.K_cap = F.M_off + 2 * F.M_on + 1 := rfl
  rw [← hCapEq] at hAvl
  rw [hKdh, hKon] at hFin ⊢
  have hOn : F.M_on *
      (123500 + 20300 * F.M_on + 42000 * F.M_dh + 797 * F.K_ro + (8500 * bits F.K_cap + 2080) + 32) ≤
      F.M_on * (123512 + 30329 * F.M_on + 32768 * F.M_dh + 797 * F.M_off + (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by omega)
  nlinarith

theorem prfMsgKeys1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  let F := AuthKindFuels.ofBudget S b
  refine authPrf_costByKind_of S b (prfMsgKeys1KeyKindProg S b) le_rfl (prfMkKindHandleC_costAt_kind0_le S F)
    (fun s q hk => (prfMkKindHandleC_costAt_kind1_le S F s q hk).trans (by dsimp only [F]; omega)) ?_
  dsimp only [prfMsgKeys1KeyKindProg]
  have hI := prfMkKindInitC_cost_le S b
  have hFin := prfMkKindFinishC_cost_le S F
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
  have hAvl := avl_split_budget_le F.M_on F.M_off
  have hCapEq : F.K_cap = F.M_off + 2 * F.M_on + 1 := rfl
  rw [← hCapEq] at hAvl
  rw [hKdh, hKon] at hFin ⊢
  have hOn : F.M_on *
      (207500 + 20300 * F.M_on + 73500 * F.M_dh + 797 * F.K_ro + (8500 * bits F.K_cap + 2080) + 32) ≤
      F.M_on * (207512 + 61829 * F.M_on + 32768 * F.M_dh + 797 * F.M_off + (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by omega)
  nlinarith

theorem prfHmac1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfHmac1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  let F := AuthKindFuels.ofBudget S b
  refine authPrf_costByKind_of S b (prfHmac1KeyKindProg S b) le_rfl (prfHmacKindHandleC_costAt_kind0_le S F)
    (fun s q hk => (prfHmacKindHandleC_costAt_kind1_le S F s q hk).trans (by dsimp only [F]; omega)) ?_
  dsimp only [prfHmac1KeyKindProg]
  have hI := prfHmacKindInitC_cost_le S b
  have hFin := prfHmacKindFinishC_cost_le F
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hKsess : min F.K_on S.N_sess_tot = F.M_sess := by
    rw [hKon]
    rfl
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  have hAvl := avl_split_budget_le F.M_on F.M_off
  have hCapEq : F.K_cap = F.M_off + 2 * F.M_on + 1 := rfl
  rw [← hCapEq] at hAvl
  rw [hKon] at hFin
  rw [hKdh, hKsess, hKon]
  have hOn : F.M_on *
      (1024000 + 162000 * F.M_on + 3300 * F.M_dh + 15500 * F.M_sess + 1111 * F.K_ro + (8500 * bits F.K_cap + 2080) +
          32) ≤
      F.M_on * (1024012 + 163111 * F.M_on + 3300 * F.M_dh + 15500 * F.M_sess + 1111 * F.M_off +
          (8500 * bits F.K_cap + 2100)) :=
    Nat.mul_le_mul_left F.M_on (by omega)
  have hMM : F.M_on ≤ F.M_on ^ 2 := Nat.le_self_pow (by decide) _
  nlinarith

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (
  prfCkSend1KeyKindProg prfMkSend1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  prfCkRecv1KeyKindProg prfMkRecv1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (prfHmacM5_1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost (
  prfCkSend1KeyKindProg_totalCost_le_stepCostBudget prfCkSend1KeyKindProg_q_prim prfCkSend1KeyKindProg_blocks
      prfCkSend1KeyKindProg_costByKind
  prfMkSend1KeyKindProg_totalCost_le_stepCostBudget prfMkSend1KeyKindProg_q_prim prfMkSend1KeyKindProg_blocks
      prfMkSend1KeyKindProg_costByKind)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost (
  prfCkRecv1KeyKindProg_totalCost_le_stepCostBudget prfCkRecv1KeyKindProg_q_prim prfCkRecv1KeyKindProg_blocks
      prfCkRecv1KeyKindProg_costByKind
  prfMkRecv1KeyKindProg_totalCost_le_stepCostBudget prfMkRecv1KeyKindProg_q_prim prfMkRecv1KeyKindProg_blocks
      prfMkRecv1KeyKindProg_costByKind)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntCost (
  prfHmacM5_1KeyKindProg_totalCost_le_stepCostBudget prfHmacM5_1KeyKindProg_q_prim prfHmacM5_1KeyKindProg_blocks
      prfHmacM5_1KeyKindProg_costByKind)

theorem auth1KeyKindCkSend_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
        prfCkSend1KeyKindProg_totalCost_le_stepCostBudget S b
theorem auth1KeyKindCkSend_q_prim (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
        primQueryBudget S b := prfCkSend1KeyKindProg_q_prim S b
theorem auth1KeyKindCkSend_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfCkSend1KeyKindProg S b) := prfCkSend1KeyKindProg_blocks S b ℓ
theorem auth1KeyKindCkSend_costByKind (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b) (stepCostBudgetSplit S b (b.q_ro +
        b.q_roRoot)) := prfCkSend1KeyKindProg_costByKind S b

theorem auth1KeyKindCkRecv_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
        prfCkRecv1KeyKindProg_totalCost_le_stepCostBudget S b
theorem auth1KeyKindCkRecv_q_prim (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
        primQueryBudget S b := prfCkRecv1KeyKindProg_q_prim S b
theorem auth1KeyKindCkRecv_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfCkRecv1KeyKindProg S b) := prfCkRecv1KeyKindProg_blocks S b ℓ
theorem auth1KeyKindCkRecv_costByKind (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b) (stepCostBudgetSplit S b (b.q_ro +
        b.q_roRoot)) := prfCkRecv1KeyKindProg_costByKind S b

theorem auth1KeyKindMkSend_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
        prfMkSend1KeyKindProg_totalCost_le_stepCostBudget S b
theorem auth1KeyKindMkSend_q_prim (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
        primQueryBudget S b := prfMkSend1KeyKindProg_q_prim S b
theorem auth1KeyKindMkSend_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfMkSend1KeyKindProg S b) := prfMkSend1KeyKindProg_blocks S b ℓ
theorem auth1KeyKindMkSend_costByKind (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b) (stepCostBudgetSplit S b (b.q_ro +
        b.q_roRoot)) := prfMkSend1KeyKindProg_costByKind S b

theorem auth1KeyKindMkRecv_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
        prfMkRecv1KeyKindProg_totalCost_le_stepCostBudget S b
theorem auth1KeyKindMkRecv_q_prim (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
        primQueryBudget S b := prfMkRecv1KeyKindProg_q_prim S b
theorem auth1KeyKindMkRecv_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfMkRecv1KeyKindProg S b) := prfMkRecv1KeyKindProg_blocks S b ℓ
theorem auth1KeyKindMkRecv_costByKind (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b) (stepCostBudgetSplit S b (b.q_ro +
        b.q_roRoot)) := prfMkRecv1KeyKindProg_costByKind S b

theorem auth1KeyKindInt_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
        prfHmacM5_1KeyKindProg_totalCost_le_stepCostBudget S b
theorem auth1KeyKindInt_q_prim (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
        primQueryBudget S b := prfHmacM5_1KeyKindProg_q_prim S b
theorem auth1KeyKindInt_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfHmacM5_1KeyKindProg S b) := prfHmacM5_1KeyKindProg_blocks S b ℓ
theorem auth1KeyKindInt_costByKind (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b) (stepCostBudgetSplit S b
        (b.q_ro + b.q_roRoot)) := prfHmacM5_1KeyKindProg_costByKind S b

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfBounds
