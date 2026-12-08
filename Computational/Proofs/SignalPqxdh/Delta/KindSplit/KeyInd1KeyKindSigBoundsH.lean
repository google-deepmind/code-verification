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
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoistCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import

/-!
# Step-Cost Bound for the Hoisted `sigKeyInd1KeyKindAtomicProgH` (E8 lane A1)

`sigKeyInd1KeyKindAtomicProgH S b` meets the same `stepCostBudget S b` as the unhoisted
`sigKeyInd1KeyKindAtomicProg`. Only the four session arms differ; their hoisted legs satisfy the
unhoisted per-arm bounds (`KeyIndGapDhKHCost`), so the per-arm budget `sigOnlineArmBudget` and the
final arithmetic are reused verbatim.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsH

public section

set_option autoImplicit false

open _root_.ReductionDsl (Expr Comp Var CostedReduction pqAtomicOps pqSigAndDdhIface pqKeyIndCodec bits)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget)
open _root_.SignalPqxdh.LegacyCosted (sigAndDdhOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT isSomeE s1Forgery s1Fg s1Pk s1Upd s1Mk s1Base s1Target s1Budget
  smBase smMk smUpd stPrin stSpks stUpd stMk peIkAPk peSecIKAsign sbMk buMk sbSpkPk sbPqspkPk
  buIkB buSpkB buSpkSig buPqspkB buPqspkSig
  pa2Mk pa2SpkTarget pa2V wrapSim2 preKeyBundleTy nat2Eq natEq eLet2
  bits_0 bits_1 bits_32 bits_eq_log2_succ s1Prim_costUB widenEC_costUB qSigDdhSign_costUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  letV_costUB bindV_costUB caseOptV_costUB eLet_costUB eCaseOpt_costUB eAny_costUB eFind_costUB
  litB_costUB lenB_costUB takeKB_costUB eqB_costUB u32OfNat_costUB
  sBytes32_costUB sRandom64_costUB qX25519Base_costUB qPow8_costUB
  qSigSign_costUB qSigVerify_costUB qKemKeyGen_costUB honestPeerHC_costUB
  encEC_costUB encKEM_costUB rNone_costUB rBundle_costUB v_costUB
  smBase_costUB smFgL_costUB smRaw_costUB smLog_costUB smPows_costUB gPrim_costUB)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  optNatMatchesE sig1KeyActiveStTy saTP saInner)
open Computational.Proofs.SignalPqxdh.AtomicLift (mapComp tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  sig1KeyKindInitC sig1KeyKindFinishC sigKindRoArm
  liftSigDdhNoFgArm liftSigDdhSessArm sig1KeyActiveKindStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  finPairToNatE initPayToNatE accPayToNatE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget gdhLift1Key)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost (
  sigOnlineArmBudget sigOnlineArms_all_cost_le sigKindRoArm_cost_le dispatchKeyIndQ_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  sig1KeyTargetGenSpkBH genSpkGdh2BH sigKindGenSpkLegH
  extract1KeyActiveHC sigKindInitiateSessLegH sigKindAcceptOpkSessLegH sigKindAcceptNoOpkSessLegH
  sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost (
  initiateGdh2ShadowBH_atomic_cost_le acceptOpkGdh2ShadowBH_atomic_cost_le
  acceptNoOpkGdhShadowBH_atomic_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon (
  keyIndPayExprs_cost_le total_budget_arith)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon (
  mapComp_liftGdhToSigDdh_eq mapComp_liftGdhToSigDdh_cost_le_three s1Prim_sigDdh_cost_le
  letV_sigDdh_cost_le bindV_sigDdh_cost_le bindV_sigDdh_ub ite_sigDdh_cost_le
  ret_sigDdh_cost_le caseOptV_sigDdh_cost_le
  liftSigDdhNoFgArm_cost_le liftSigDdhSessArm_cost_le
  sig1KeyKindInitC_cost_le_split sig1KeyKindFinishC_cost_le
  max_uCost_codecCost_le)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

private theorem extract1KeyActiveHC_atomic_cost_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ sig1KeyActiveStTy) (bu : Var Γ₂ preKeyBundleTy) :
    (mapComp tlSigDdhKeyInd (extract1KeyActiveHC S K (Δ := Δ) st bu)).cost ≤ 8100 * K + 45400 := by
  apply Nat.le_trans
  · dsimp only [extract1KeyActiveHC]
    apply letV_sigDdh_cost_le
    apply ite_sigDdh_cost_le
    · apply bindV_sigDdh_cost_le
      · exact s1Prim_sigDdh_cost_le _
      apply bindV_sigDdh_cost_le
      · exact s1Prim_sigDdh_cost_le _
      apply bindV_sigDdh_cost_le
      · exact s1Prim_sigDdh_cost_le _
      exact ret_sigDdh_cost_le _
    · exact ret_sigDdh_cost_le _
  · have hb64 : bits 64 = 7 := by decide
    have hb1568 : bits 1568 = 11 := by decide
    have hmin := Nat.min_le_left K S.N_dh
    simp only [saTP, optNatMatchesE, eLet2, s1Forgery, s1Base, s1Fg, smBase, s1Pk,
      stSpks, sbSpkPk, sbPqspkPk, buIkB, buSpkB, buSpkSig, buPqspkB, buPqspkSig, natEq,
      letV_costUB, bindV_costUB, qPow8_costUB, honestPeerHC_costUB, qSigVerify_costUB,
      eLet_costUB, eCaseOpt_costUB, eAny_costUB, eqB_costUB, lenB_costUB, takeKB_costUB,
      encEC_costUB, encKEM_costUB, widenEC_costUB, v_costUB, Expr.costUB, PNat.val_ofNat, bits_32, hb64, hb1568]
    omega

set_option linter.unusedSimpArgs false in
private theorem sigSessLegsH_atomic_cost_le (S : Setup) (f : KeyIndKFuels) :
    (∀ hasOpk, (mapComp tlSigDdhKeyInd (sigKindInitiateSessLegH S f hasOpk)).cost ≤
      1336 * f.kFg + 21100 * f.kOn + 7000 * min f.kOn S.N_dh +
        23000 * min f.kOn S.N_sess_tot + 102000) ∧
    (mapComp tlSigDdhKeyInd (sigKindAcceptOpkSessLegH S f)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35600 ∧
    (mapComp tlSigDdhKeyInd (sigKindAcceptNoOpkSessLegH S f)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35600 := by
  refine ⟨fun hasOpk => ?_, ?_, ?_⟩
  · apply Nat.le_trans
    · dsimp only [sigKindInitiateSessLegH]
      apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le
      apply ite_sigDdh_cost_le
      · exact ret_sigDdh_cost_le _
      apply letV_sigDdh_cost_le
      apply bindV_sigDdh_cost_le
      · exact extract1KeyActiveHC_atomic_cost_le S f.kOn _ _
      apply ite_sigDdh_cost_le
      · exact ret_sigDdh_cost_le _
      iterate 4 apply letV_sigDdh_cost_le
      exact bindV_sigDdh_cost_le _ _
        ((congrArg Comp.cost (mapComp_liftGdhToSigDdh_eq _)).le.trans
          (initiateGdh2ShadowBH_atomic_cost_le gdhLift1Key S f _ _ _ _ hasOpk _))
        (ret_sigDdh_cost_le _)
    · simp only [saTP, saInner, isSomeE, s1Forgery, s1Pk, s1Fg, s1Upd, s1Mk,
        s1Target, s1Budget, smBase_costUB, pa2Mk, rNone_costUB, eCaseOpt_costUB,
        litB_costUB, v_costUB, Expr.costUB, List.length_nil, PNat.val_ofNat, bits_1]; omega
  · apply Nat.le_trans
    · dsimp only [sigKindAcceptOpkSessLegH]
      apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le
      apply ite_sigDdh_cost_le
      · exact ret_sigDdh_cost_le _
      iterate 4 apply letV_sigDdh_cost_le
      exact bindV_sigDdh_cost_le _ _
        ((congrArg Comp.cost (mapComp_liftGdhToSigDdh_eq _)).le.trans
          (acceptOpkGdh2ShadowBH_atomic_cost_le gdhLift1Key S f _ _ _ _ _))
        (ret_sigDdh_cost_le _)
    · simp only [saTP, saInner, isSomeE, s1Forgery, s1Pk, s1Fg, s1Upd, s1Mk,
        s1Target, s1Budget, smBase_costUB, pa2Mk, rNone_costUB, eCaseOpt_costUB,
        litB_costUB, v_costUB, Expr.costUB, List.length_nil, PNat.val_ofNat, bits_1]; omega
  · apply Nat.le_trans
    · dsimp only [sigKindAcceptNoOpkSessLegH]
      apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le
      apply ite_sigDdh_cost_le
      · exact ret_sigDdh_cost_le _
      iterate 3 apply letV_sigDdh_cost_le
      exact bindV_sigDdh_cost_le _ _
        ((congrArg Comp.cost (mapComp_liftGdhToSigDdh_eq _)).le.trans
          (acceptNoOpkGdhShadowBH_atomic_cost_le gdhLift1Key S f _ _ _ _))
        (ret_sigDdh_cost_le _)
    · simp only [saTP, saInner, isSomeE, s1Forgery, s1Fg, s1Upd, s1Mk,
        s1Pk, s1Target, s1Budget, smBase_costUB, rNone_costUB, eCaseOpt_costUB, v_costUB, Expr.costUB]; omega

/-- The four hoisted session arms fit `sigOnlineArmBudget`. -/
theorem sigSessArmsH_cost_le (S : Setup) (f : KeyIndKFuels) :
    let B := sigOnlineArmBudget S f
    (liftSigDdhSessArm S (initPayToNatE S.N_send_opk S .v0) (sigKindInitiateSessLegH S f true)).cost ≤ B ∧
    (liftSigDdhSessArm S (initPayToNatE S.N_send_no_opk S .v0) (sigKindInitiateSessLegH S f false)).cost ≤ B ∧
    (liftSigDdhSessArm S (accPayToNatE S.N_opk S .v0) (sigKindAcceptOpkSessLegH S f)).cost ≤ B ∧
    (liftSigDdhSessArm S (accPayToNatE S.N_no_opk S .v0) (sigKindAcceptNoOpkSessLegH S f)).cost ≤ B := by
  dsimp only [sigOnlineArmBudget]
  obtain ⟨hSInit, hS7, hS8⟩ := sigSessLegsH_atomic_cost_le S f
  have hS5 := hSInit true
  have hS6 := hSInit false
  obtain ⟨_, _, _, _, hP5b, hP7b, _⟩ := keyIndPayExprs_cost_le S (A := sig1KeyActiveKindStTy) S.N_send_opk S.N_opk
  obtain ⟨_, _, _, _, hP6b, hP8b, _⟩ :=
      keyIndPayExprs_cost_le S (A := sig1KeyActiveKindStTy) S.N_send_no_opk S.N_no_opk
  exact ⟨(liftSigDdhSessArm_cost_le S _ _).trans (by omega),
    (liftSigDdhSessArm_cost_le S _ _).trans (by omega),
    (liftSigDdhSessArm_cost_le S _ _).trans (by omega),
    (liftSigDdhSessArm_cost_le S _ _).trans (by omega)⟩

set_option linter.unusedSimpArgs false in
private theorem sigKindGenSpkLegH_arm_cost_le (S : Setup) (f : KeyIndKFuels) :
    (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)))
      (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn)).cost ≤ 15000 * f.kOn + 102180 := by
  have hPay := (keyIndPayExprs_cost_le S (A := sig1KeyActiveKindStTy) S.N_send_opk S.N_opk).2.1
  have hWrap := liftSigDdhNoFgArm_cost_le S (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn)
  have hLeg : (mapComp tlSigDdhKeyInd (sigKindGenSpkLegH f.kOn)).cost ≤ 15000 * f.kOn + 102100 := by
    apply Nat.le_trans
    · dsimp only [sigKindGenSpkLegH]
      apply ite_sigDdh_cost_le
      · exact ret_sigDdh_cost_le _
      apply ite_sigDdh_cost_le
      · apply letV_sigDdh_cost_le
        apply bindV_sigDdh_cost_le
        · dsimp only [sig1KeyTargetGenSpkBH]
          apply ite_sigDdh_cost_le
          · exact ret_sigDdh_cost_le _
          apply caseOptV_sigDdh_cost_le
          · exact ret_sigDdh_cost_le _
          apply ite_sigDdh_cost_le
          · exact ret_sigDdh_cost_le _
          apply bindV_sigDdh_cost_le
          · exact s1Prim_sigDdh_cost_le _
          apply bindV_sigDdh_cost_le
          · exact s1Prim_sigDdh_cost_le _
          apply bindV_sigDdh_ub
          apply bindV_sigDdh_cost_le
          · exact s1Prim_sigDdh_cost_le _
          apply bindV_sigDdh_cost_le
          · exact s1Prim_sigDdh_cost_le _
          apply bindV_sigDdh_ub
          exact ret_sigDdh_cost_le _
        · exact ret_sigDdh_cost_le _
      · iterate 4 apply letV_sigDdh_cost_le
        exact bindV_sigDdh_cost_le _ _ (mapComp_liftGdhToSigDdh_cost_le_three _) (ret_sigDdh_cost_le _)
    · have hb1568 : bits 1568 = 11 := by decide
      simp only [sig1KeyTargetGenSpkBH, genSpkGdh2BH, wrapSim2, saTP, saInner, optNatMatchesE, eLet2,
        isSomeE, s1Forgery, s1Base, s1Fg, s1Target, s1Pk, s1Budget, s1Upd, s1Mk,
        pa2Mk, pa2SpkTarget, pa2V, smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
        smUpd, smMk, stPrin, stSpks, stUpd, stMk, peIkAPk, peSecIKAsign, sbMk, buMk,
        rNone_costUB, rBundle_costUB, nat2Eq, natEq,
        letV_costUB, bindV_costUB, caseOptV_costUB, s1Prim_costUB, gPrim_costUB,
        sBytes32_costUB, sRandom64_costUB, qX25519Base_costUB, qKemKeyGen_costUB,
        qSigSign_costUB, qSigDdhSign_costUB, encEC_costUB, encKEM_costUB, widenEC_costUB, takeKB_costUB,
        eLet_costUB, eCaseOpt_costUB, eAny_costUB, eFind_costUB,
        u32OfNat_costUB, litB_costUB, v_costUB, Comp.costUB, Expr.costUB,
        List.length_nil, PNat.val_ofNat, bits_0, bits_1, bits_32, hb1568]
      omega
  omega

/-- The hoisted `genSpk` arm fits `sigOnlineArmBudget`. -/
theorem sigGenSpkArmH_cost_le (S : Setup) (f : KeyIndKFuels) :
    (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)))
      (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn)).cost ≤ sigOnlineArmBudget S f := by
  have h3 := sigKindGenSpkLegH_arm_cost_le S f
  dsimp only [sigOnlineArmBudget]
  omega

/-- **Gate 3 (sig).** The hoisted `sigKeyInd1KeyKindAtomicProgH` meets `stepCostBudget`. -/
theorem sigKeyInd1KeyKindAtomicProgH_totalCost_le (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let f := keyIndKFuelsOfBudget S b
  let q := b.q_total
  let M_dh := min q S.N_dh
  let M_sess := min q S.N_sess_tot
  let B := 22536 * q + 25100 * M_dh + 23100 * M_sess + 102200
  have hkOn : f.kOn ≤ q := Nat.min_le_right _ _
  have hkFg : f.kFg ≤ q := Nat.min_le_left _ _
  have hmDh : min f.kOn S.N_dh ≤ M_dh := le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hmSess : min f.kOn S.N_sess_tot ≤ M_sess := le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hOnLeB : sigOnlineArmBudget S f ≤ B := by
    dsimp only [sigOnlineArmBudget, B]
    omega
  have hAvlLe : bits f.kAvl ≤ 3 * q + 2 := by
    have hkAvl : f.kAvl ≤ 3 * q + 1 := by
      dsimp only [f, keyIndKFuelsOfBudget, q]
      have := Nat.min_le_right b.q_on b.q_total
      have := Nat.min_le_right b.q_ro b.q_total
      omega
    rw [bits_eq_log2_succ]
    have := Nat.log_le_self 2 f.kAvl
    omega
  have hRoLeB : (sigKindRoArm S f).cost ≤ B := by
    have := sigKindRoArm_cost_le S f
    dsimp only [B]
    omega
  obtain ⟨h1, h2, _, h4, _, _, _, _, h9, h11, h12, h13, h14⟩ := sigOnlineArms_all_cost_le S f
  have h3B := (sigGenSpkArmH_cost_le S f).trans hOnLeB
  obtain ⟨h5, h6, h7, h8⟩ := sigSessArmsH_cost_le S f
  have hHandle : (sig1KeyKindHandleCH S b).cost ≤ B + 27 := by
    unfold sig1KeyKindHandleCH
    dsimp only
    refine (dispatchKeyIndQ_cost_le S .v1 B _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (h1.trans hOnLeB) (h2.trans hOnLeB) h3B (h4.trans hOnLeB)
      (h5.trans hOnLeB) (h6.trans hOnLeB) (h7.trans hOnLeB) (h8.trans hOnLeB)
      (h9.trans hOnLeB) hRoLeB (h11.trans hOnLeB) (h12.trans hOnLeB)
      (h13.trans hOnLeB) (h14.trans hOnLeB)).trans ?_
    have hv1 : (.v1 : Expr pqAtomicOps [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] _).cost = 1 := rfl
    omega
  have hInit : (sig1KeyKindInitC S b).cost ≤ 22 * Nat.log 2 S.N_dh + 11 * q + 2922 := by
    have hI := sig1KeyKindInitC_cost_le_split S b
    have hbOn : bits (min b.q_on b.q_total + 1) ≤ q + 2 := by
      rw [bits_eq_log2_succ]
      have := Nat.log_le_self 2 (min b.q_on b.q_total + 1)
      have := Nat.min_le_right b.q_on b.q_total
      omega
    omega
  have hMax := max_uCost_codecCost_le S hHandle
  unfold CostedReduction.totalCost sigKeyInd1KeyKindAtomicProgH
  dsimp only
  exact (Nat.add_le_add (Nat.add_le_add hInit (Nat.mul_le_mul_left q hMax)) sig1KeyKindFinishC_cost_le).trans
    ((total_budget_arith q M_dh M_sess (Nat.log 2 S.N_dh) (Nat.log 2 S.N_sess_tot)).trans
      (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
        _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b))

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsH
