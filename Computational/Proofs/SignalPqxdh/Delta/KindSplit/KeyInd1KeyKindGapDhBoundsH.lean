/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import

/-!
# Gate 3 (gdh): total step-cost bound for the hoisted `fgKeyInd1KeyGapDhKindAtomicProgH`

Mirrors `KeyInd1KeyKindGapDhBounds(Arms)`: the four hoisted session arms and the hoisted finisher
meet exactly the unhoisted per-arm budgets, so `totalCost ≤ stepCostBudget` carries over.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsH

public section

set_option autoImplicit false

open _root_.ReductionDsl (Expr Comp pqAtomicOps pqSigAndDdhIface pqKeyIndCodec PB bits atomicPureOps)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget)
open _root_.SignalPqxdh.LegacyCosted (sigAndDdhOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  smUpd smMk stPrin stSpks stUpd stMk peIkAPk peSecIKAsign sbMk buMk
  pa2Mk paU paV paUp paSpkIdx paOpkMode wrapBase2 wrapSim2
  corruptB testB revealB registerGdhB revealSpkB nat2Eq natEq eLet2 bits_0 bits_1)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  letV_costUB bindV_costUB caseOptV_costUB eLet_costUB eCaseOpt_costUB eAny_costUB eFind_costUB
  litB_costUB takeKB_costUB u32OfNat_costUB sBytes32_costUB sRandom64_costUB
  qX25519Base_costUB qSigSign_costUB qKemKeyGen_costUB gPrim_costUB v_costUB encEC_costUB encKEM_costUB
  rNone_costUB rBundle_costUB smBase_costUB smFgL_costUB smRaw_costUB smLog_costUB smPows_costUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp_costUB sigChalQ_dsl_costUB)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (optNatMatchesE gdh1KeyActiveStateTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  mapComp tlSigDdhKeyInd embedTy exprRename_cost compRename_cost finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  finPairToNatE finTripleToNatE initPayToNatE accPayToNatE atomicRNoneE runAt2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget fgShadowAtomicTy gdhLift1Key liftGdhAtomic)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  gdhKindInitPrinLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg gdh1KeyActiveKindStateTy
  liftSigDdhNoFgArm liftSigDdhSessArm gdhKindRoArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  genSpkGdhActiveBH genSpk1KeyActiveGdhBH gdhKindGenSpkLegH
  gdhKindInitiateSessLegH gdhKindAcceptOpkSessLegH gdhKindAcceptNoOpkSessLegH
  gdh1KeyKindHandleCH gdh1KeyKindFinishCH fgKeyInd1KeyGapDhKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost (
  initiateGdhActiveShadowInnerBH_atomic_cost_le acceptOpkGdh2ShadowBH_atomic_cost_le
  acceptNoOpkGdhShadowBH_atomic_cost_le gdhFinishKH_atomic_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms (
  gdhOnlineArmBudget gdhKindRoArm_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon (
  keyIndPayExprs_cost_le dispatchKeyIndQ_cost_le bits_le_succ_self)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon (
  mapComp_sigDdh_cost_le_eleven_costUB mapComp_liftGdhComp_cost_le_three_costUB
  letV_sigDdh_cost_le bindV_sigDdh_cost_le ite_sigDdh_cost_le ret_sigDdh_cost_le caseOptV_sigDdh_cost_le
  liftSigDdhNoFgArm_cost_le liftSigDdhSessArm_cost_le
  gdhNoFgLegs_common_cost_le gdhProg_totalCost_le_of_bounds)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

set_option linter.unusedSimpArgs false in
private theorem gdhSessLegsH_atomic_cost_le (S : Setup) (f : KeyIndKFuels) :
    (∀ hasOpk, (mapComp tlSigDdhKeyInd (gdhKindInitiateSessLegH S f hasOpk)).cost ≤
      1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh +
        23000 * min f.kOn S.N_sess_tot + 55300) ∧
    (mapComp tlSigDdhKeyInd (gdhKindAcceptOpkSessLegH S f)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35400 ∧
    (mapComp tlSigDdhKeyInd (gdhKindAcceptNoOpkSessLegH S f)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35400 := by
  refine ⟨fun hasOpk => ?_, ?_, ?_⟩
  · apply Nat.le_trans
    · dsimp only [gdhKindInitiateSessLegH]
      iterate 7 apply letV_sigDdh_cost_le
      apply bindV_sigDdh_cost_le
      · simpa only [liftGdhAtomic, gdhLift1Key] using
          initiateGdhActiveShadowInnerBH_atomic_cost_le gdhLift1Key S f
            .zero .zero .zero .zero .zero hasOpk (.succ .zero)
      · exact ret_sigDdh_cost_le _
    · simp only [smBase_costUB, v_costUB, Expr.costUB]
      linarith
  · apply Nat.le_trans
    · dsimp only [gdhKindAcceptOpkSessLegH]
      iterate 7 apply letV_sigDdh_cost_le
      exact bindV_sigDdh_cost_le _ _ (by simpa only [liftGdhAtomic, gdhLift1Key] using
        acceptOpkGdh2ShadowBH_atomic_cost_le gdhLift1Key S f .zero .zero .zero .zero (.succ .zero))
        (ret_sigDdh_cost_le _)
    · simp only [pa2Mk, paU, paV, paUp, paOpkMode, smBase_costUB, v_costUB, Expr.costUB, bits_1]
      linarith
  · apply Nat.le_trans
    · dsimp only [gdhKindAcceptNoOpkSessLegH]
      iterate 6 apply letV_sigDdh_cost_le
      exact bindV_sigDdh_cost_le _ _ (by simpa only [liftGdhAtomic, gdhLift1Key] using
        acceptNoOpkGdhShadowBH_atomic_cost_le gdhLift1Key S f .zero .zero .zero (.succ .zero))
        (ret_sigDdh_cost_le _)
    · simp only [smBase_costUB, v_costUB, Expr.costUB]
      linarith

set_option linter.unusedSimpArgs false in
private theorem gdhKindGenSpkLegH_atomic_cost_le (K : Nat) :
    (mapComp tlSigDdhKeyInd (gdhKindGenSpkLegH K)).cost ≤ 12000 * K + 101500 := by
  apply Nat.le_trans
  · dsimp only [gdhKindGenSpkLegH, genSpk1KeyActiveGdhBH]
    iterate 5 apply letV_sigDdh_cost_le
    apply ite_sigDdh_cost_le
    · apply ite_sigDdh_cost_le
      · exact ret_sigDdh_cost_le _
      apply caseOptV_sigDdh_cost_le
      · exact ret_sigDdh_cost_le _
      apply ite_sigDdh_cost_le
      · exact ret_sigDdh_cost_le _
      apply letV_sigDdh_cost_le
      apply bindV_sigDdh_cost_le
      · exact mapComp_liftGdhComp_cost_le_three_costUB _
      apply bindV_sigDdh_cost_le
      · exact mapComp_liftGdhComp_cost_le_three_costUB _
      apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le
      apply bindV_sigDdh_cost_le
      · exact mapComp_sigDdh_cost_le_eleven_costUB _
      apply bindV_sigDdh_cost_le
      · exact mapComp_liftGdhComp_cost_le_three_costUB _
      apply bindV_sigDdh_cost_le
      · exact mapComp_liftGdhComp_cost_le_three_costUB _
      apply bindV_sigDdh_cost_le
      · exact mapComp_sigDdh_cost_le_eleven_costUB _
      exact ret_sigDdh_cost_le _
    · exact bindV_sigDdh_cost_le _ _ (mapComp_liftGdhComp_cost_le_three_costUB _) (ret_sigDdh_cost_le _)
  · have hb32 : bits 32 = 6 := by decide
    have hb1568 : bits 1568 = 11 := by decide
    simp only [genSpkGdhActiveBH, optNatMatchesE, eLet2, paSpkIdx, paV, smUpd, smMk,
      smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      stPrin, stSpks, stUpd, stMk, peIkAPk, peSecIKAsign, sbMk, buMk,
      rNone_costUB, rBundle_costUB, nat2Eq, natEq,
      letV_costUB, bindV_costUB, caseOptV_costUB, liftGdhComp_costUB, gPrim_costUB,
      sigChalQ_dsl_costUB, sBytes32_costUB, sRandom64_costUB,
      qX25519Base_costUB, qKemKeyGen_costUB, qSigSign_costUB,
      encEC_costUB, encKEM_costUB, takeKB_costUB, eLet_costUB, eCaseOpt_costUB, eAny_costUB, eFind_costUB,
      u32OfNat_costUB, litB_costUB, v_costUB, Comp.costUB, Expr.costUB,
      List.length_nil, PNat.val_ofNat, bits_0, bits_1, hb32, hb1568]
    omega

private theorem gdh1KeyKindHandleCH_cost_le (S : Setup) (b : QueryBudget) {B : Nat}
    (hOn : gdhOnlineArmBudget S (keyIndKFuelsOfBudget S b) ≤ B)
    (hRo : (gdhKindRoArm S (keyIndKFuelsOfBudget S b)).cost ≤ B) :
    (gdh1KeyKindHandleCH S b).cost ≤ B + 27 := by
  let f := keyIndKFuelsOfBudget S b
  obtain ⟨hN1, hN4, hN2, hN9, hN12, hN13, hN14⟩ := gdhNoFgLegs_common_cost_le f.kOn
  have hN3 := gdhKindGenSpkLegH_atomic_cost_le f.kOn
  obtain ⟨hSi, hSaO, hSaN⟩ := gdhSessLegsH_atomic_cost_le S f
  have hS5 := hSi true
  have hS6 := hSi false
  obtain ⟨hP1, hPP, hPT, hPS, hP5b, hP7b, hPV0⟩ :=
    keyIndPayExprs_cost_le S (A := gdh1KeyActiveKindStateTy) S.N_send_opk S.N_opk
  obtain ⟨_, _, _, _, hP6b, hP8b, _⟩ :=
    keyIndPayExprs_cost_le S (A := gdh1KeyActiveKindStateTy) S.N_send_no_opk S.N_no_opk
  have hOn' : 1336 * f.kFg + 12500 * f.kOn + 25500 * min f.kOn S.N_dh +
      23500 * min f.kOn S.N_sess_tot + 102000 ≤ B := hOn
  have hv1 : (.v1 : Expr pqAtomicOps [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _).cost = 1 := rfl
  have hH : (gdh1KeyKindHandleCH S b).cost ≤ (.v1 : Expr pqAtomicOps [gdh1KeyActiveKindStateTy,
      (pqKeyIndCodec S).Q] _).cost + B + 26 := by
    unfold gdh1KeyKindHandleCH
    dsimp only
    apply dispatchKeyIndQ_cost_le (B := B)
    · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
    · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
    · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
    · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
    · exact (liftSigDdhSessArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
    · exact (liftSigDdhSessArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
    · exact (liftSigDdhSessArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
    · exact (liftSigDdhSessArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
    · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
    · exact hRo
    · simp only [atomicRNoneE, Comp.cost, Expr.cost, Expr.v1, pqAtomicOps, atomicPureOps]
      omega
    · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
    · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
    · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by dsimp only [f] at *; omega)
  omega

theorem fgKeyInd1KeyGapDhKindAtomicProgH_totalCost_le (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let q := b.q_total
  let f := keyIndKFuelsOfBudget S b
  let B := 15000 * q + 25500 * min q S.N_dh + 23500 * min q S.N_sess_tot + 102000
  have hkOn : f.kOn ≤ q := Nat.min_le_right _ _
  have hkFg : f.kFg ≤ q := Nat.min_le_left _ _
  have hmDh : min f.kOn S.N_dh ≤ min q S.N_dh := le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hmSess : min f.kOn S.N_sess_tot ≤ min q S.N_sess_tot :=
      le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hbAvl : bits f.kAvl ≤ 3 * q + 2 := (bits_le_succ_self f.kAvl).trans (by
    dsimp only [f, keyIndKFuelsOfBudget]
    linarith [Nat.min_le_right b.q_ro q, Nat.min_le_right b.q_on q])
  have hHdl : (gdh1KeyKindHandleCH S b).cost ≤ B + 27 :=
    gdh1KeyKindHandleCH_cost_le S b (by unfold gdhOnlineArmBudget; dsimp only [f, B] at *; omega)
      ((gdhKindRoArm_cost_le S f).trans (by dsimp only [f, B] at *; omega))
  have hFin : (gdh1KeyKindFinishCH S b).cost ≤
      207 * (min f.kOn S.N_dh) ^ 2 + 207 * f.kOn * min f.kOn S.N_dh +
        198 * min f.kOn S.N_dh * min f.kOn S.N_sess_tot +
        1269 * min f.kOn S.N_dh + 789 * min f.kOn S.N_sess_tot + 6396 * f.kOff + 1255 := by
    have hF := gdhFinishKH_atomic_cost_le gdhLift1Key S f
    dsimp only [f] at hF ⊢
    unfold gdh1KeyKindFinishCH runAt2
    simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1]
    omega
  exact gdhProg_totalCost_le_of_bounds S b hHdl hFin

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsH
