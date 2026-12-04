/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhWire
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.PqxdhIoFacts
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost

/-!
# Gate 3 (gdh): total step-cost bound for the hoisted `fgKeyInd1KeyGapDhKindAtomicProgH`

Mirrors `KeyInd1KeyKindGapDhBounds(Arms)`: the four hoisted session arms and the hoisted finisher
meet exactly the unhoisted per-arm budgets, so `totalCost ≤ stepCostBudget` carries over.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsH

public section

open Computational.Proofs.SignalPqxdh.PqxdhIoFacts (ioHonest_keyInd_sigAndDdh)

set_option autoImplicit false

open OracleSpec
open _root_.ReductionDsl (Expr Comp Var Ty Env Iface CostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqSigAndDdhIface pqKeyIndCodec
  B PB drKeyT bits bits_mono bits_mul bits_le_succ reductionSizeBudget
  pqAtomicSamplers_sizeHonest)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec KeyIndQuery
  activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded keyIndQueryKind keyIndKindCounts
  chalIfaceSigQueryWeight chalIfaceDdhQueryWeight chalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps sigAndDdhOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v letV bindV caseOptV caseSumV findMV anyMV
  isSomeE eCaseOpt eAny eFind eMap litB rNone
  keyIndRespTy initQTy accQTy keyIndStateTy simTy paramsTy params2Ty gdhStateTy gdhState2Ty
  emptySimE emptyStE smMk smUpd stMk stUpd smBase paMk pa2Mk
  paU paV paUp paOpkMode
  wrapBase2 wrapSim2 corruptB testB revealB registerGdhB revealSpkB
  finishAcceptGdhC chooseArm2C bernoulliRatioGdhC
  sBool sIndex sBytes32 sRandom64 sDrKey96
  qX25519 qX25519Base qPow8 qIsCanonical qSigPkGen qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps
  fgPosTy fgPatchEntryTy drKeyTy bits_0 bits_1 bits_2 bits_3 bits_eq_log2_succ)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  letV_costUB bindV_costUB sIndex_costUB sBool_costUB v_costUB gPrim_costUB
  bindV_queries letV_queries caseOptV_queries findMV_queries foldMV_queries
  letV_queriesUB bindV_queriesUB caseOptV_queriesUB caseSumV_queriesUB findMV_queriesUB
  wDdhGdh wPrimGdh wsZero
  gPrim_queries_wDdhGdh gPrim_queries_wPrimGdh gPrim_queriesUB_wPrimGdh
  mkSecretPosC_chal computePosC_chal computeOptPosInitC_chal
  entryMatchesC_chal chooseInitRandC_chal
  koskBundleOkPowsC_primUB koskSenderOkPowsC_primUB
  isGameSpkC_primUB isGameOpkC_primUB partnerC_primUB
  resolveSigPkC_primUB lookupSpkSkC_primUB honestPeerC_primUB checkProvC_primUB
  findHonestC_primUB chooseInitRandC_primUB chooseRespRandC_primUB
  computePosC_primUB computeOptPosInitC_primUB mkSecretPosC_primUB mkPairPosC_primUB
  ddhEqC_primUB ddhEqOptC_primUB entryMatchesC_primUB
  sIndex_queriesUB sBool_queriesUB sBytes32_queriesUB sRandom64_queriesUB sDrKey96_queriesUB
  qX25519_queriesUB qX25519Base_queriesUB qIsCanonical_queriesUB qPow8_queriesUB
  qSigPkGen_queriesUB qSigSign_queriesUB qSigVerify_queriesUB
  qKemKeyGen_queriesUB qKemEncaps_queriesUB qKemDecaps_queriesUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp liftGdhComp_cost
  liftGdhComp_queries_sig liftGdhComp_queries_ddh liftGdhComp_queries_prim
  sigChalQ_dsl)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  activeSigBudget fgActiveTotalIndexCount optNatMatchesE gdh1KeyActiveStateTy
  initPrin1KeyActiveGdhB genSpk1KeyActiveGdhB genSpkGdhActiveB genOpkActiveGdhB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift mapExpr mapComp tlSigDdhKeyInd embedTy embedCtx
  compRename exprRename exprRename_cost compRename_cost
  mapComp_cost_eleven_mul_le mapComp_cost_two_mul_le
  mapComp_queries_le samplerZeroQueryWeight_eq
  tlSigDdhKeyInd_sigW tlSigDdhKeyInd_ddhW tlSigDdhKeyInd_primW
  compLitSize exprLitSize pqOpLitSize mapComp_size_le tlSigDdhKeyInd_sizeLe
  bits_le_bits_stepCostBudget
  gredBlockBounded_atomic_of_totalCost_le
  one_le_pqSigAndDdhIface_qCost one_le_pqAtomicSamplers_sCost)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  fgKeyInd1KeyGapDhKindAtomicProg gdh1KeyKindInitC gdh1KeyKindHandleC gdh1KeyKindFinishC
  gdh1KeyKindBaseInit initParams1KeyKindC gdhKindRoArm
  gdhKindInitPrinLeg gdhKindGenSpkLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg

  liftSigDdhNoFgArm liftSigDdhSessArm gdh1KeyActiveKindStateTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndSentinel dispatchKeyIndQ atomicRNoneE runAt2 runAt3 runAt4)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  dispatchKeyIndQ_ro_costAt_le dispatchKeyIndQ_online_costAt_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget gdhLift1Key liftGdhAtomic seqFgEntryTy fgSessCtrTy
  fgSessScanPackC fgPatchShadowC sessScanMinPredC
  roParsedPrePos160C roParsedPrePos192C roRawFallbackShadowAtomicC
  roParsedPostPosShadowAtomicC roParsedShadowAtomicC sampleDrKey96LiftC
  initiateGdhActiveShadowInnerB acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB
  gdhFinishK extractMode0KC emptyFgShadowE runAt1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  roParsedShadowAtomicC_cost_le gdhFinishK_atomic_cost_le
  genSpkGdhActiveKB_atomic_cost_le
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_cost_le avlInsertAtPathC_cost_le
  avlSearchB192C_queries avlInsertAtPathC_queries
  avlSearchB192C_size_le avlInsertAtPathC_size_le)
open Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms (
  gdhOnlineArmBudget gdhKindRoArm_cost_le
  gdh1KeyKindHandleC_costAt_online_le gdh1KeyKindHandleC_costAt_ro_le
  fgKeyInd1KeyGapDhKindAtomicProg_size_le_aux)
open OracleSpec
open _root_.ReductionDsl (Expr Comp Var Ty Env Iface CostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqSigAndDdhIface pqKeyIndCodec
  B PB drKeyT bits bits_mono reductionSizeBudget atomicPureOps AtomicPureOp)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec KeyIndQuery
  activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount)
open _root_.SignalPqxdh.Security (stepCostBudget keyIndQueryKind)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps sigAndDdhOracle ChallengerOracle U32)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v letV bindV caseOptV caseSumV findMV mapMV foldMV anyMV
  isSomeE eCaseOpt eCaseSum eAny eFind eMap eLet eLet2 litB rNone
  keyIndRespTy initQTy accQTy keyIndStateTy simTy paramsTy params2Ty gdhStateTy gdhState2Ty
  emptySimE emptyStE smMk smUpd stMk stUpd smBase paMk pa2Mk
  paU paV paUp paPrinFlag paPrinIdx paSpkIdx paOpkMode paOpkIdx paMode
  pa2U pa2V pa2Up pa2OpkMode
  wrapBase2 wrapSim2 corruptB testB revealB registerGdhB revealSpkB
  finishAcceptGdhC chooseArm2C bernoulliRatioGdhC
  sBool sIndex sBytes32 sRandom64 sDrKey96
  qX25519 qX25519Base qPow8 qIsCanonical qSigPkGen qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps
  fgPosTy fgPatchEntryTy drKeyTy bits_0 bits_1 bits_2 bits_3 bits_32 bits_eq_log2_succ)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  activeSigBudget fgActiveTotalIndexCount optNatMatchesE gdh1KeyActiveStateTy
  initPrin1KeyActiveGdhB genSpk1KeyActiveGdhB genSpkGdhActiveB genOpkActiveGdhB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift mapExpr mapComp tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe embedTy embedCtx
  compRename exprRename exprRename_cost compRename_cost exprRename_size compRename_size
  mapExpr_size mapComp_size_le compLitSize exprLitSize pqOpLitSize pqxdhOps_opSize
  mapComp_cost_eleven_mul_le mapComp_cost_two_mul_le
  finSidToNatExpr bits_le_bits_stepCostBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_size_le avlInsertAtPathC_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndSentinel keyIndSentinel_le dispatchKeyIndQ
  finPairToNatE finTripleToNatE initPayToNatE accPayToNatE atomicRNoneE
  runAt2 runAt3 runAt4 ren1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  dispatchKeyIndQ_online_costAt_le dispatchKeyIndQ_ro_costAt_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget
  fgShadowAtomicTy fgSessCtrTy seqFgEntryTy gdhLift1Key liftGdhAtomic runAt1
  roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
  roParsedPrePos160C roParsedPrePos192C fgSessScanPackC sessScanMinPredC sampleDrKey96LiftC
  fgPatchShadowC initiateGdhActiveShadowInnerB acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB
  gdhFinishK extractMode0KC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  roParsedShadowAtomicC_cost_le


)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  initParams1KeyKindC gdhKindInitPrinLeg gdhKindGenSpkLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg

  gdh1KeyActiveKindStateTy liftSigDdhNoFgArm liftSigDdhSessArm gdhKindRoArm
  gdh1KeyKindBaseInit gdh1KeyKindInitC gdh1KeyKindHandleC gdh1KeyKindFinishC
  fgKeyInd1KeyGapDhKindAtomicProg)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp liftGdhComp_cost liftGdhComp_costUB liftGdhComp_size
  sigChalQ_dsl sigChalQ_dsl_costUB sigChalQ_dsl_size)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  genSpkGdhActiveBH genSpk1KeyActiveGdhBH gdhKindGenSpkLegH
  gdhKindInitiateSessLegH gdhKindAcceptOpkSessLegH gdhKindAcceptNoOpkSessLegH
  gdh1KeyKindHandleCH gdh1KeyKindFinishCH fgKeyInd1KeyGapDhKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  initiateGdhActiveShadowInnerBH acceptOpkGdh2ShadowBH acceptNoOpkGdhShadowBH gdhFinishKH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost (
  initiateGdhActiveShadowInnerBH_atomic_cost_le acceptOpkGdh2ShadowBH_atomic_cost_le
  acceptNoOpkGdhShadowBH_atomic_cost_le gdhFinishKH_atomic_cost_le)

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  natEq nat2Eq nat3Eq sidEq
  stPrin stSpks stOpks peIkAPk peSecIKAsign peUpd peMk sbSpkPk sbPqspkPk sbUpd sbMk
  buIkB buSpkB buSpkSig buPqspkB buPqspkSig buMk
  rInitPrin rBundle rPk rCorr rDrKey rSpkSk oeMk seMk seUpd reMk reUpd rs freshE
  encEC encKEM widenEC consB widenB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  letV_costUB bindV_costUB caseOptV_costUB eLet_costUB eCaseOpt_costUB eCaseSum_costUB
  eFind_costUB eAny_costUB eMap_costUB
  litB_costUB lenB_costUB takeKB_costUB eqB_costUB u32OfNat_costUB
  sBytes32_costUB sRandom64_costUB qX25519Base_costUB qPow8_costUB
  qSigPkGen_costUB qSigSign_costUB qSigVerify_costUB qKemKeyGen_costUB
  gPrim_costUB v_costUB encEC_costUB encKEM_costUB
  rNone_costUB rInitPrin_costUB rPk_costUB rCorr_costUB rBundle_costUB rDrKey_costUB rSpkSk_costUB
  smBase_costUB smFgL_costUB smRaw_costUB smLog_costUB smPows_costUB)
open Computational.Proofs.SignalPqxdh.AtomicLift (expr_cost_two_mul_le)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

private theorem expr_cost_le_costUB_loc {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    e.cost ≤ e.costUB := by
  have h := (Comp.ret (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface) e).cost_le_costUB
  simp only [Comp.cost, Comp.costUB] at h; omega

private theorem mapExpr_cost_le_two_costUB_loc {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    (mapExpr e).cost ≤ 2 * e.costUB := by
  have h1 := expr_cost_two_mul_le e
  have h2 := expr_cost_le_costUB_loc e
  omega

private theorem mapComp_sigDdh_cost_le_eleven_costUB {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ) :
    (mapComp tlSigDdhKeyInd c).cost ≤ 11 * c.costUB := by
  have h1 := mapComp_cost_eleven_mul_le tlSigDdhKeyInd c
  have h2 := c.cost_le_costUB
  omega

private theorem mapComp_liftGdhComp_cost_le_three_costUB {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ τ) :
    (mapComp tlSigDdhKeyInd (liftGdhComp c)).cost ≤ 3 * c.costUB := by
  have heq : (mapComp tlSigDdhKeyInd (liftGdhComp c)).cost =
      (liftGdhAtomic gdhLift1Key c).cost := rfl
  rw [heq,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost.liftGdhAtomic_gdhLift1Key_cost_eq]
  have h11 := mapComp_cost_eleven_mul_le Computational.Proofs.SignalPqxdh.AtomicLift.tlGapDhKeyInd c
  have hUB := c.cost_le_costUB
  dsimp only [liftGdhAtomic,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.gdhLift2Key]
  omega

private theorem letV_sigDdh_cost_le {Γ : List PT} {τ₁ τ₂ : PT}
    (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    {Bk : Nat} (hk : (mapComp tlSigDdhKeyInd (k .zero)).cost ≤ Bk) :
    (mapComp tlSigDdhKeyInd (letV e k)).cost ≤ 2 * e.costUB + Bk + 2 := by
  have he := mapExpr_cost_le_two_costUB_loc e
  simp only [letV, mapComp, Comp.cost] at hk ⊢; omega

private theorem bindV_sigDdh_cost_le {Γ : List PT} {τ₁ τ₂ : PT}
    (m : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    {Bm Bk : Nat} (hm : (mapComp tlSigDdhKeyInd m).cost ≤ Bm)
    (hk : (mapComp tlSigDdhKeyInd (k .zero)).cost ≤ Bk) :
    (mapComp tlSigDdhKeyInd (bindV m k)).cost ≤ Bm + Bk + 1 := by
  simp only [bindV, mapComp, Comp.cost] at hm hk ⊢; omega

private theorem ite_sigDdh_cost_le {Γ : List PT} {τ : PT}
    (b : Expr pqxdhOps Γ .bool)
    (t e : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ)
    {Bt Be : Nat} (ht : (mapComp tlSigDdhKeyInd t).cost ≤ Bt)
    (he : (mapComp tlSigDdhKeyInd e).cost ≤ Be) :
    (mapComp tlSigDdhKeyInd (.ite b t e)).cost ≤ 2 * b.costUB + max Bt Be + 1 := by
  have hb := mapExpr_cost_le_two_costUB_loc b
  simp only [mapComp, Comp.cost] at ht he ⊢; omega

private theorem ret_sigDdh_cost_le {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    (mapComp tlSigDdhKeyInd (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface) (.ret e)).cost ≤
      2 * e.costUB + 1 := by
  have h := mapExpr_cost_le_two_costUB_loc e
  dsimp only [mapComp, Comp.cost]; omega

set_option linter.unusedSimpArgs false in
private theorem gdhPayExprs_cost_le (S : Setup) {A : Ty pqAtomicSig} (N_s N_o : Nat) :
    (aop (.finVal S.N_id) (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finPairToNatE S.N_id S.N_recv
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finTripleToNatE S.N_id S.N_recv S.N_opk
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
        A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finSidToNatExpr S (.v0 : Expr pqAtomicOps (_root_.ReductionDsl.sidT S :: [A, (pqKeyIndCodec S).Q]) _)).cost ≤ 60 ∧
    (initPayToNatE N_s S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (accPayToNatE N_o S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))),
        A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (.v0 : Expr pqAtomicOps [PB 32, A, (pqKeyIndCodec S).Q] (PB 32)).cost ≤ 60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [finPairToNatE, finTripleToNatE, finSidToNatExpr, initPayToNatE, accPayToNatE,
      aop, Expr.cost, Expr.v0, pqAtomicOps, atomicPureOps, AtomicPureOp.cost]; omega)

private theorem liftSigDdhNoFgArm_cost_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy)) :
    (liftSigDdhNoFgArm S payE arm).cost ≤ payE.cost + (mapComp tlSigDdhKeyInd arm).cost + 20 := by
  unfold liftSigDdhNoFgArm runAt2
  simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem liftSigDdhSessArm_cost_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy))) :
    (liftSigDdhSessArm S payE arm).cost ≤ payE.cost + (mapComp tlSigDdhKeyInd arm).cost + 40 := by
  unfold liftSigDdhSessArm runAt2
  simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

set_option linter.unusedSimpArgs false in
private theorem gdhWrapDelegNoFgLeg_atomic_cost_le {qPayTy : PT}
    (gdhBody : Var [params2Ty, paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, paramsTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, paramsTy,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
          gdh1KeyActiveStateTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty)) :
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg gdhBody)).cost ≤
      3 * (gdhBody .zero .zero .zero (.succ .zero)).costUB + 200 := by
  apply Nat.le_trans
  · dsimp only [gdhWrapDelegNoFgLeg]
    apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
    apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
    apply bindV_sigDdh_cost_le
    · exact mapComp_liftGdhComp_cost_le_three_costUB _
    · exact ret_sigDdh_cost_le _
  · simp only [pa2Mk, paU, paV, paUp, paOpkMode, smBase_costUB, v_costUB, Expr.costUB, bits_1]
    omega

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
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le
      apply bindV_sigDdh_cost_le
      · simpa only [liftGdhAtomic, gdhLift1Key] using
          initiateGdhActiveShadowInnerBH_atomic_cost_le gdhLift1Key S f
            .zero .zero .zero .zero .zero hasOpk (.succ .zero)
      · exact ret_sigDdh_cost_le _
    · simp only [smBase_costUB, v_costUB, Expr.costUB]
      linarith
  · apply Nat.le_trans
    · dsimp only [gdhKindAcceptOpkSessLegH]
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le
      apply bindV_sigDdh_cost_le
      · simpa only [liftGdhAtomic, gdhLift1Key] using
          acceptOpkGdh2ShadowBH_atomic_cost_le gdhLift1Key S f
            .zero .zero .zero .zero (.succ .zero)
      · exact ret_sigDdh_cost_le _
    · simp only [pa2Mk, paU, paV, paUp, paOpkMode, smBase_costUB, v_costUB, Expr.costUB, bits_1]
      linarith
  · apply Nat.le_trans
    · dsimp only [gdhKindAcceptNoOpkSessLegH]
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply bindV_sigDdh_cost_le
      · simpa only [liftGdhAtomic, gdhLift1Key] using
          acceptNoOpkGdhShadowBH_atomic_cost_le gdhLift1Key S f
            .zero .zero .zero (.succ .zero)
      · exact ret_sigDdh_cost_le _
    · simp only [smBase_costUB, v_costUB, Expr.costUB]
      linarith

private theorem caseOptV_sigDdh_cost_le {Γ : List PT} {τ₁ τ₂ : PT}
    (o : Expr pqxdhOps Γ (.opt τ₁))
    (kn : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ →
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    {Bn Bs : Nat} (hn : (mapComp tlSigDdhKeyInd kn).cost ≤ Bn)
    (hs : (mapComp tlSigDdhKeyInd (ks .zero)).cost ≤ Bs) :
    (mapComp tlSigDdhKeyInd (caseOptV o kn ks)).cost ≤ 2 * o.costUB + max Bn (Bs + 1) + 2 := by
  have ho := mapExpr_cost_le_two_costUB_loc o
  simp only [caseOptV, mapComp, Comp.cost] at hn hs ⊢; omega

set_option linter.unusedSimpArgs false in
private theorem gdhNoFgLegs_atomic_cost_le (K : Nat) :
    (mapComp tlSigDdhKeyInd (gdhKindInitPrinLeg K)).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindGenSpkLegH K)).cost ≤ 12000 * K + 101500 ∧
    (mapComp tlSigDdhKeyInd (gdhKindGenOpkLeg K)).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt u =>
      wrapBase2 pa sm (corruptB K bSt u))).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid =>
      wrapBase2 pa sm (testB K bSt sid))).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid =>
      wrapBase2 pa sm (revealB K bSt sid))).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sk =>
      wrapSim2 pa (registerGdhB sm bSt sk))).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt x =>
      wrapBase2 pa sm (revealSpkB K bSt x))).cost ≤ 12000 * K + 20000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (mapComp_sigDdh_cost_le_eleven_costUB _).trans ?_
    simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB,
      paPrinFlag, paPrinIdx, paUp, smUpd, smMk,
      smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      stPrin, stUpd, stMk, peMk, rNone_costUB, rInitPrin_costUB, natEq,
      letV_costUB, bindV_costUB, liftGdhComp_costUB, gPrim_costUB,
      sBytes32_costUB, qX25519Base_costUB, eAny_costUB, litB_costUB,
      v_costUB, Comp.costUB, Expr.costUB, List.length_nil, PNat.val_ofNat]
    omega
  · apply Nat.le_trans
    · dsimp only [gdhKindGenSpkLegH, genSpk1KeyActiveGdhBH]
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
      apply ite_sigDdh_cost_le
      · apply ite_sigDdh_cost_le
        · exact ret_sigDdh_cost_le _
        · apply caseOptV_sigDdh_cost_le
          · exact ret_sigDdh_cost_le _
          · apply ite_sigDdh_cost_le
            · exact ret_sigDdh_cost_le _
            · apply letV_sigDdh_cost_le
              apply bindV_sigDdh_cost_le; · exact mapComp_liftGdhComp_cost_le_three_costUB _
              apply bindV_sigDdh_cost_le; · exact mapComp_liftGdhComp_cost_le_three_costUB _
              apply letV_sigDdh_cost_le; apply letV_sigDdh_cost_le
              apply bindV_sigDdh_cost_le; · exact mapComp_sigDdh_cost_le_eleven_costUB _
              apply bindV_sigDdh_cost_le; · exact mapComp_liftGdhComp_cost_le_three_costUB _
              apply bindV_sigDdh_cost_le; · exact mapComp_liftGdhComp_cost_le_three_costUB _
              apply bindV_sigDdh_cost_le; · exact mapComp_sigDdh_cost_le_eleven_costUB _
              exact ret_sigDdh_cost_le _
      · apply bindV_sigDdh_cost_le
        · exact mapComp_liftGdhComp_cost_le_three_costUB _
        · exact ret_sigDdh_cost_le _
    · have hb32 : bits 32 = 6 := by decide
      have hb1568 : bits 1568 = 11 := by decide
      simp only [genSpkGdhActiveBH, optNatMatchesE, eLet2,
        paSpkIdx, paV, smUpd, smMk,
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
  · refine (mapComp_sigDdh_cost_le_eleven_costUB _).trans ?_
    simp only [gdhKindGenOpkLeg, genOpkActiveGdhB,
      paOpkMode, paOpkIdx, paV, smUpd, smMk,
      smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      stOpks, stUpd, stMk, oeMk, rNone_costUB, rPk_costUB, nat3Eq, nat2Eq, natEq,
      letV_costUB, bindV_costUB, liftGdhComp_costUB, gPrim_costUB,
      sBytes32_costUB, qX25519Base_costUB, eAny_costUB, litB_costUB,
      v_costUB, Comp.costUB, Expr.costUB, List.length_nil, PNat.val_ofNat]
    omega
  · refine (gdhWrapDelegNoFgLeg_atomic_cost_le _).trans ?_
    simp only [wrapBase2, corruptB, rs, peUpd, peMk, stUpd, stMk, smUpd, smMk,
      gPrim_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      rNone_costUB, rCorr_costUB, bindV_costUB, caseOptV_costUB, eFind_costUB, eMap_costUB,
      natEq, v_costUB, Comp.costUB, Expr.costUB]; omega
  · refine (gdhWrapDelegNoFgLeg_atomic_cost_le _).trans ?_
    simp only [wrapBase2, testB, freshE, rs, seUpd, seMk, reUpd, reMk, stUpd, stMk, smUpd, smMk,
      gPrim_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      rNone_costUB, rDrKey_costUB, bindV_costUB, caseOptV_costUB,
      eLet_costUB, eCaseOpt_costUB, eCaseSum_costUB, eFind_costUB, eMap_costUB,
      sidEq, eLet2, nat3Eq, nat2Eq, natEq, v_costUB, Comp.costUB, Expr.costUB]; omega
  · refine (gdhWrapDelegNoFgLeg_atomic_cost_le _).trans ?_
    simp only [wrapBase2, revealB, rs, seUpd, seMk, reUpd, reMk, stUpd, stMk, smUpd, smMk,
      gPrim_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      rNone_costUB, rDrKey_costUB, bindV_costUB, caseOptV_costUB,
      eLet_costUB, eCaseSum_costUB, eFind_costUB, eMap_costUB,
      sidEq, eLet2, nat3Eq, nat2Eq, natEq, v_costUB, Comp.costUB, Expr.costUB]; omega
  · refine (gdhWrapDelegNoFgLeg_atomic_cost_le _).trans ?_
    simp only [wrapSim2, registerGdhB, stUpd, stMk, smUpd, smMk,
      gPrim_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      rNone_costUB, rPk_costUB, bindV_costUB, qX25519Base_costUB, qPow8_costUB, lenB_costUB,
      natEq, v_costUB, Comp.costUB, Expr.costUB, PNat.val_ofNat, bits_32]; omega
  · refine (gdhWrapDelegNoFgLeg_atomic_cost_le _).trans ?_
    simp only [wrapBase2, revealSpkB, rs, sbUpd, sbMk, stUpd, stMk, smUpd, smMk,
      gPrim_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      rNone_costUB, rSpkSk_costUB, bindV_costUB, caseOptV_costUB, eFind_costUB, eMap_costUB,
      nat2Eq, natEq, v_costUB, Comp.costUB, Expr.costUB]; omega

set_option linter.unusedSimpArgs false in
private theorem dispatchKeyIndQ_cost_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) (B : Nat)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14)
    (h1 : c1.cost ≤ B) (h2 : c2.cost ≤ B) (h3 : c3.cost ≤ B) (h4 : c4.cost ≤ B)
    (h5 : c5.cost ≤ B) (h6 : c6.cost ≤ B) (h7 : c7.cost ≤ B) (h8 : c8.cost ≤ B)
    (h9 : c9.cost ≤ B) (h10 : c10.cost ≤ B) (h11 : c11.cost ≤ B) (h12 : c12.cost ≤ B)
    (h13 : c13.cost ≤ B) (h14 : c14.cost ≤ B) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 :
      Comp pqAtomicOps I Γ τ).cost ≤ qE.cost + B + 26 := by
  simp only [dispatchKeyIndQ, Comp.cost, compRename_cost, Expr.cost, Expr.v0]; omega

private theorem gdhOnlineArmsH_all_cost_le (S : Setup) (f : KeyIndKFuels) :
    let A := gdh1KeyActiveKindStateTy
    let B := gdhOnlineArmBudget S f
    (liftSigDdhNoFgArm S (PayAtomic := .base (.fin S.N_id)) (aop (.finVal S.N_id) .v0)
      (gdhKindInitPrinLeg f.kOn)).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := .base (.fin S.N_id)) (aop (.finVal S.N_id) .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB f.kOn bSt u))).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)))
      (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH f.kOn)).cost ≤ B ∧
    (liftSigDdhNoFgArm S
      (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))))
      (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (gdhKindGenOpkLeg f.kOn)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))))
      (initPayToNatE S.N_send_opk S .v0) (gdhKindInitiateSessLegH S f true)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))))
      (initPayToNatE S.N_send_no_opk S .v0) (gdhKindInitiateSessLegH S f false)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin S.N_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))))
      (accPayToNatE S.N_opk S .v0) (gdhKindAcceptOpkSessLegH S f)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin S.N_no_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))))
      (accPayToNatE S.N_no_opk S .v0) (gdhKindAcceptNoOpkSessLegH S f)).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := _root_.ReductionDsl.sidT S) (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB f.kOn bSt sid))).cost ≤ B ∧
    (Comp.ret (I := pqSigAndDdhIface) (Γ := .unit :: [A, (pqKeyIndCodec S).Q])
      (.pair (atomicRNoneE (S := S)) .v1)).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := _root_.ReductionDsl.sidT S) (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB f.kOn bSt sid))).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := PB 32) .v0
      (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)))
      (finPairToNatE S.N_id S.N_recv .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB f.kOn bSt x))).cost ≤ B := by
  intro A B
  obtain ⟨hN1, hN3, hN4, hN2, hN9, hN12, hN13, hN14⟩ := gdhNoFgLegs_atomic_cost_le f.kOn
  obtain ⟨hSi, hSaO, hSaN⟩ := gdhSessLegsH_atomic_cost_le S f
  have hS5 := hSi true; have hS6 := hSi false
  obtain ⟨hP1, hPP, hPT, hPS, hP5b, hP7b, hPV0⟩ :=
    gdhPayExprs_cost_le S (A := .prod (embedTy gdh1KeyActiveStateTy) fgShadowAtomicTy) S.N_send_opk S.N_opk
  obtain ⟨_, _, _, _, hP6b, hP8b, _⟩ :=
    gdhPayExprs_cost_le S (A := .prod (embedTy gdh1KeyActiveStateTy) fgShadowAtomicTy) S.N_send_no_opk S.N_no_opk
  have hB : gdhOnlineArmBudget S f = B := rfl
  rw [← hB]; unfold gdhOnlineArmBudget
  have := Nat.zero_le f.kFg
  have := Nat.zero_le f.kOn
  have := Nat.zero_le (min f.kOn S.N_dh)
  have := Nat.zero_le (min f.kOn S.N_sess_tot)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (liftSigDdhNoFgArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hP1 hN1; linarith
  · refine (liftSigDdhNoFgArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hP1 hN2; linarith
  · refine (liftSigDdhNoFgArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hPP hN3; linarith
  · refine (liftSigDdhNoFgArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hPT hN4; linarith
  · refine (liftSigDdhSessArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hP5b hS5; linarith
  · refine (liftSigDdhSessArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hP6b hS6; linarith
  · refine (liftSigDdhSessArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hP7b hSaO; linarith
  · refine (liftSigDdhSessArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hP8b hSaN; linarith
  · refine (liftSigDdhNoFgArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hPS hN9; linarith
  · simp only [atomicRNoneE, Comp.cost, Expr.cost, Expr.v1,
      pqAtomicOps, atomicPureOps]; linarith
  · refine (liftSigDdhNoFgArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hPS hN12; linarith
  · refine (liftSigDdhNoFgArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hPV0 hN13; linarith
  · refine (liftSigDdhNoFgArm_cost_le S _ _).trans ?_; have := Nat.add_le_add hPP hN14; linarith

private theorem gdh1KeyKindHandleCH_cost_le (S : Setup) (b : QueryBudget) {B : Nat}
    (hOn : gdhOnlineArmBudget S (keyIndKFuelsOfBudget S b) ≤ B)
    (hRo : (gdhKindRoArm S (keyIndKFuelsOfBudget S b)).cost ≤ B) :
    (gdh1KeyKindHandleCH S b).cost ≤ B + 27 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14⟩ :=
    gdhOnlineArmsH_all_cost_le S (keyIndKFuelsOfBudget S b)
  unfold gdh1KeyKindHandleCH; dsimp only
  refine (dispatchKeyIndQ_cost_le S .v1 B _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (h1.trans hOn) (h2.trans hOn) (h3.trans hOn) (h4.trans hOn)
    (h5.trans hOn) (h6.trans hOn) (h7.trans hOn) (h8.trans hOn)
    (h9.trans hOn) hRo (h11.trans hOn) (h12.trans hOn)
    (h13.trans hOn) (h14.trans hOn)).trans ?_
  have hv1 : (.v1 : Expr pqAtomicOps [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _).cost = 1 := rfl
  omega

private theorem bits_le_log_dh_succ {n : Nat} {S : Setup} (h : n ≤ S.N_dh) :
    bits n ≤ Nat.log 2 S.N_dh + 1 := by
  rw [bits_eq_log2_succ]
  exact Nat.add_le_add_right (Nat.log_mono_right h) 1

private theorem bits_le_two_log_dh_succ {n : Nat} {S : Setup} (h : n ≤ S.N_dh * S.N_dh) :
    bits n ≤ 2 * Nat.log 2 S.N_dh + 2 := by
  have h1 : bits n ≤ bits (S.N_dh * S.N_dh) := bits_mono h
  have h2 := bits_mul S.N_dh S.N_dh
  have h3 : bits S.N_dh = Nat.log 2 S.N_dh + 1 := bits_eq_log2_succ S.N_dh
  omega

private theorem bits_keyIndSentinel_le_split (S : Setup) (b : QueryBudget) :
    bits (keyIndSentinel S b) ≤ Nat.log 2 S.N_dh + bits (min b.q_on b.q_total + 1) + 3 := by
  have hle : keyIndSentinel S b ≤ S.N_dh + (min b.q_on b.q_total + 1) := by
    unfold keyIndSentinel
    exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
  by_cases hdh : S.N_dh = 0
  · have hb := bits_mono (by omega : keyIndSentinel S b ≤ min b.q_on b.q_total + 1)
    omega
  · have hpos : 1 ≤ S.N_dh := Nat.pos_of_ne_zero hdh
    have hprod1 : S.N_dh ≤ S.N_dh * (min b.q_on b.q_total + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hprod2 : min b.q_on b.q_total + 1 ≤ S.N_dh * (min b.q_on b.q_total + 1) :=
      Nat.le_mul_of_pos_left _ hpos
    have hprod : S.N_dh + (min b.q_on b.q_total + 1) ≤
        2 * S.N_dh * (min b.q_on b.q_total + 1) := by linarith
    have hb1 := bits_mono (Nat.le_trans hle hprod)
    have hb2 := bits_mul (2 * S.N_dh) (min b.q_on b.q_total + 1)
    have hb3 := bits_mul 2 S.N_dh
    have hb2_val : bits 2 = 2 := by decide
    have hb_dh : bits S.N_dh = Nat.log 2 S.N_dh + 1 := bits_eq_log2_succ S.N_dh
    omega

private theorem act_bernoulliRatioGdhC_cost_le {Δ : List PT} (A B : Nat) :
    (bernoulliRatioGdhC (Δ := Δ) A B).cost ≤ 3 * bits (A + B) + 25 := by
  refine (bernoulliRatioGdhC (Δ := Δ) A B).cost_le_costUB.trans ?_
  unfold bernoulliRatioGdhC
  split_ifs with hA hB hAB
  · simp [Comp.costUB, Expr.costUB]
  · simp [Comp.costUB, Expr.costUB]
  · have hb : bits A ≤ bits (A + B) := bits_mono (Nat.le_add_right A B)
    simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB, Expr.costUB, bits_1]
    omega
  · have hb : bits B ≤ bits (A + B) := bits_mono (Nat.le_add_left B A)
    simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB, Expr.costUB, bits_1]
    omega

private theorem act_chooseArm2C_cost_le {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {τ : PT}
    (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Δ' τ)
    (B : Nat)
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).cost ≤ B)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).cost ≤ B) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).cost ≤ 3 * bits (w1 + w2) + B + 30 := by
  unfold chooseArm2C
  split_ifs with hw1 hw2
  · exact (hc2 (Δ' := Δ)).trans (by omega)
  · exact (hc1 (Δ' := Δ)).trans (by omega)
  · have hb := act_bernoulliRatioGdhC_cost_le (Δ := Δ) w1 w2
    have h1 := hc1 (Δ' := .bool :: Δ)
    have h2 := hc2 (Δ' := .bool :: Δ)
    simp only [bindV, v, Comp.cost, Expr.cost]
    omega

private theorem initParams1KeyKindC_cost_le_split (S : Setup) (b : QueryBudget)
    {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (uv : Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    (initParams1KeyKindC S b (Δ := Δ) uv).cost ≤
      20 * Nat.log 2 S.N_dh + 4 * bits (min b.q_on b.q_total + 1) + 200 := by
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have hd2 : S.N_send_tot = S.N_send_opk_tot + S.N_send_no_opk_tot := rfl
  have hId : activeIdCount S b.q_on ≤ S.N_id := Nat.min_le_right _ _
  have hSpk : activeSpkCount S b.q_on ≤ S.N_spk_tot := Nat.min_le_right _ _
  have hOpk : activeOpkCount S b.q_on ≤ S.N_opk_tot := Nat.min_le_right _ _
  have hSend : activeSendCount S b.q_on ≤ S.N_send_tot := Nat.min_le_right _ _
  have hSendO : activeSendOpkCount S b.q_on ≤ S.N_send_opk_tot := Nat.min_le_right _ _
  have bId := bits_le_log_dh_succ (S := S) (by omega : activeIdCount S b.q_on ≤ S.N_dh)
  have bSpk := bits_le_log_dh_succ (S := S) (by omega : activeSpkCount S b.q_on ≤ S.N_dh)
  have bOpk := bits_le_log_dh_succ (S := S) (by omega : activeOpkCount S b.q_on ≤ S.N_dh)
  have bSend := bits_le_log_dh_succ (S := S) (by omega : activeSendCount S b.q_on ≤ S.N_dh)
  have bSendO := bits_le_log_dh_succ (S := S) (by omega : activeSendOpkCount S b.q_on ≤ S.N_dh)
  have bUnr := bits_keyIndSentinel_le_split S b
  have hmA := Nat.mul_le_mul hId hSpk; have hmC := Nat.mul_le_mul hSend hSpk
  have hmB := Nat.mul_le_mul hSend hId; have hmD := Nat.mul_le_mul hSendO hOpk
  have hSumSq : S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot +
      S.N_send_tot * S.N_id + S.N_send_opk_tot * S.N_opk_tot ≤ S.N_dh * S.N_dh := by nlinarith
  have bAC := bits_le_two_log_dh_succ (S := S) (by omega :
    activeIdCount S b.q_on * activeSpkCount S b.q_on + activeSendCount S b.q_on * activeSpkCount S b.q_on ≤ S.N_dh * S.N_dh)
  have bBD := bits_le_two_log_dh_succ (S := S) (by omega :
    activeSendCount S b.q_on * activeIdCount S b.q_on + activeSendOpkCount S b.q_on * activeOpkCount S b.q_on ≤ S.N_dh * S.N_dh)
  have bAll := bits_le_two_log_dh_succ (S := S) (by omega :
    (activeIdCount S b.q_on * activeSpkCount S b.q_on + activeSendCount S b.q_on * activeSpkCount S b.q_on) +
    (activeSendCount S b.q_on * activeIdCount S b.q_on + activeSendOpkCount S b.q_on * activeOpkCount S b.q_on) ≤ S.N_dh * S.N_dh)
  let Bleaf := 4 * Nat.log 2 S.N_dh + 2 * bits (min b.q_on b.q_total + 1) + 80
  unfold initParams1KeyKindC; dsimp only
  by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
  · simp only [h0, ↓reduceIte]
    refine (Comp.cost_le_costUB _).trans ?_
    simp only [paMk, v_costUB, Comp.costUB, Expr.costUB, bits_0]; omega
  · simp only [h0, ↓reduceIte]
    let Bmid := 10 * Nat.log 2 S.N_dh + 2 * bits (min b.q_on b.q_total + 1) + 116
    refine (act_chooseArm2C_cost_le (Γ₁ := Γ₁) (Δ := Δ) _ _ _ _ Bmid ?_ ?_).trans
      (by dsimp [Bmid]; omega)
    · intro Δ' _
      refine (act_chooseArm2C_cost_le (Γ₁ := Γ₁) (Δ := Δ') _ _ _ _ Bleaf ?_ ?_).trans
        (by dsimp [Bleaf, Bmid]; omega)
      · intro Δ'' _
        refine (Comp.cost_le_costUB _).trans ?_
        split_ifs <;> (simp only [paMk, bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB,
          Comp.costUB, Expr.costUB, bits_0]; dsimp [Bleaf]; omega)
      · intro Δ'' _
        refine (Comp.cost_le_costUB _).trans ?_
        split_ifs <;> (simp only [paMk, bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB,
          Comp.costUB, Expr.costUB, bits_0, bits_1]; dsimp [Bleaf]; omega)
    · intro Δ' _
      refine (act_chooseArm2C_cost_le (Γ₁ := Γ₁) (Δ := Δ') _ _ _ _ Bleaf ?_ ?_).trans
        (by dsimp [Bleaf, Bmid]; omega)
      · intro Δ'' _
        refine (Comp.cost_le_costUB _).trans ?_
        split_ifs <;> (simp only [paMk, bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB,
          Comp.costUB, Expr.costUB, bits_0, bits_2]; dsimp [Bleaf]; omega)
      · intro Δ'' _
        refine (Comp.cost_le_costUB _).trans ?_
        split_ifs <;> (simp only [paMk, bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB,
          Comp.costUB, Expr.costUB, bits_0, bits_3]; dsimp [Bleaf]; omega)

private theorem gdh1KeyKindBaseInit_cost_le_split (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindBaseInit S b).cost ≤
      21 * Nat.log 2 S.N_dh + 4 * bits (min b.q_on b.q_total + 1) + 260 := by
  have hP := initParams1KeyKindC_cost_le_split S b
    (Γ₁ := .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32) ::
           [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])
    (Δ := .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32) ::
          [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]) .zero
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have hsb : activeSigBudget S b ≤ S.N_dh :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) (by omega))
  have bSb := bits_le_log_dh_succ hsb
  have hsB : (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim
      (sBool (Γ := paramsTy :: .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32) ::
        [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]))).cost ≤ 4 :=
    (Comp.cost_le_costUB _).trans (by simp [sBool_costUB])
  unfold gdh1KeyKindBaseInit
  simp only [letV, bindV, liftGdhComp_cost, emptySimE, smMk, emptyStE, stMk,
    v, Comp.cost, Expr.cost, bits_0]
  omega

private theorem gdh1KeyKindInitC_cost_le_split (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindInitC S b).cost ≤
      63 * Nat.log 2 S.N_dh + 12 * bits (min b.q_on b.q_total + 1) + 2000 := by
  have hBase := gdh1KeyKindBaseInit_cost_le_split S b
  have hMap := mapComp_cost_eleven_mul_le tlSigDdhKeyInd (gdh1KeyKindBaseInit S b)
  have hTail : (Expr.pair (Expr.fst (Expr.var
      (Γ := [embedTy (.prod .unit gdh1KeyActiveStateTy), .prod (PB 32) (PB 32)]) .zero))
      (Expr.pair (Expr.snd (Expr.var .zero)) emptyFgShadowE)).cost ≤ 1200 := by
    decide
  unfold gdh1KeyKindInitC
  simp only [Comp.cost]
  omega

private theorem gdh1KeyKindFinishCH_cost_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindFinishCH S b).cost ≤
      207 * (min (keyIndKFuelsOfBudget S b).kOn S.N_dh) ^ 2 +
        207 * (keyIndKFuelsOfBudget S b).kOn * min (keyIndKFuelsOfBudget S b).kOn S.N_dh +
        198 * min (keyIndKFuelsOfBudget S b).kOn S.N_dh *
          min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot +
        1269 * min (keyIndKFuelsOfBudget S b).kOn S.N_dh +
        789 * min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot +
        6396 * (keyIndKFuelsOfBudget S b).kOff + 1255 := by
  have hF := gdhFinishKH_atomic_cost_le gdhLift1Key S (keyIndKFuelsOfBudget S b)
  unfold gdh1KeyKindFinishCH runAt2
  simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1]
  omega

private theorem bits_le_succ_self (n : Nat) : bits n ≤ n + 1 := by
  unfold bits; have := Nat.log_le_self 2 n; omega

theorem fgKeyInd1KeyGapDhKindAtomicProgH_totalCost_le (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let q := b.q_total
  let M_dh := min q S.N_dh
  let M_sess := min q S.N_sess_tot
  let logDh := Nat.log 2 S.N_dh
  let logSess := Nat.log 2 S.N_sess_tot
  let f := keyIndKFuelsOfBudget S b
  let B := 15000 * q + 25500 * M_dh + 23500 * M_sess + 102000
  have hkOn : f.kOn ≤ q := Nat.min_le_right _ _
  have hkOff : f.kOff ≤ q := Nat.min_le_right _ _
  have hkFg : f.kFg ≤ q := Nat.min_le_left _ _
  have hmDh : min f.kOn S.N_dh ≤ M_dh :=
    le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hmSess : min f.kOn S.N_sess_tot ≤ M_sess :=
    le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hbAvl : bits f.kAvl ≤ 3 * q + 2 := by
    have hkAvl : f.kAvl ≤ 3 * q + 1 := by
      dsimp only [f, keyIndKFuelsOfBudget]
      linarith [Nat.min_le_right b.q_ro q, Nat.min_le_right b.q_on q]
    exact (bits_le_succ_self f.kAvl).trans (by linarith)
  have hbOn1 : bits (min b.q_on q + 1) ≤ q + 2 :=
    (bits_le_succ_self _).trans (by linarith [Nat.min_le_right b.q_on q])
  have hOnB : gdhOnlineArmBudget S f ≤ B := by
    unfold gdhOnlineArmBudget; dsimp only [B]
    linarith [Nat.zero_le q, Nat.zero_le M_dh, Nat.zero_le M_sess]
  have hRoB : (gdhKindRoArm S f).cost ≤ B :=
    (gdhKindRoArm_cost_le S f).trans
      (by dsimp only [B]; linarith [Nat.zero_le q, Nat.zero_le M_dh, Nat.zero_le M_sess])
  have hHdl : (gdh1KeyKindHandleCH S b).cost ≤ B + 27 :=
    gdh1KeyKindHandleCH_cost_le S b hOnB hRoB
  have hCodec : (pqKeyIndCodec S).codecCost = 64 := rfl
  have hUCost : pqSigAndDdhIface.uCost ≤ 91 := by decide
  have hMax : max pqSigAndDdhIface.uCost
      ((gdh1KeyKindHandleCH S b).cost + (pqKeyIndCodec S).codecCost) ≤ B + 91 :=
    max_le (hUCost.trans (by linarith [Nat.zero_le B])) (by rw [hCodec]; linarith)
  have hInit : (gdh1KeyKindInitC S b).cost ≤ 63 * logDh + 12 * q + 2024 :=
    (gdh1KeyKindInitC_cost_le_split S b).trans (by dsimp only [q, logDh]; linarith)
  have hFin : (gdh1KeyKindFinishCH S b).cost ≤
      207 * M_dh ^ 2 + 207 * q * M_dh + 198 * M_dh * M_sess +
        1269 * M_dh + 789 * M_sess + 6396 * q + 1255 := by
    have h0 := gdh1KeyKindFinishCH_cost_le S b
    have hEq : f = keyIndKFuelsOfBudget S b := rfl
    rw [← hEq] at h0
    have hSq : (min f.kOn S.N_dh) ^ 2 ≤ M_dh ^ 2 := Nat.pow_le_pow_left hmDh 2
    have hQM : f.kOn * min f.kOn S.N_dh ≤ q * M_dh := Nat.mul_le_mul hkOn hmDh
    have hDS : min f.kOn S.N_dh * min f.kOn S.N_sess_tot ≤ M_dh * M_sess :=
      Nat.mul_le_mul hmDh hmSess
    linarith
  have hTot : (fgKeyInd1KeyGapDhKindAtomicProgH S b).totalCost q ≤
      (63 * logDh + 12 * q + 2024) + q * (B + 91) +
        (207 * M_dh ^ 2 + 207 * q * M_dh + 198 * M_dh * M_sess +
          1269 * M_dh + 789 * M_sess + 6396 * q + 1255) := by
    dsimp only [CostedReduction.totalCost, fgKeyInd1KeyGapDhKindAtomicProgH]
    exact Nat.add_le_add (Nat.add_le_add hInit (Nat.mul_le_mul_left q hMax)) hFin
  refine hTot.trans (le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b))
  dsimp only [q, M_dh, M_sess, logDh, logSess, B]
  exact Nat.le.intro (k :=
    50536 * q ^ 2 + 22573 * q + 62257 +
    7061 * q * M_dh + 31499 * M_dh +
    9268 * q * M_sess + 31979 * M_sess +
    1024 * q * logDh + 961 * logDh +
    1024 * q * logSess + 1024 * logSess +
    1841 * M_dh ^ 2 + 58 * M_dh * M_sess) (by ring)
end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsH
