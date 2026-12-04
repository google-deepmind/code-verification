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
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms -- proof-setup: allow-public-import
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
# Public per-arm cost bounds for the hoisted gap-DH handler `gdh1KeyKindHandleCH`

Proof-side copy of the (private) per-arm bounds in `KeyInd1KeyKindGapDhBoundsH`, exposing
`gdhOnlineArmsH_all_cost_le` publicly for the per-kind form-1 fuel route (`GdhHgKindTagCap`).
-/

namespace Computational.Proofs.WordRAM.Form1.GdhHOnlineArms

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
  litB_costUB takeKB_costUB lenB_costUB eqB_costUB u32OfNat_costUB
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

private theorem bits_1568 : bits 1568 = 11 := by decide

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
    · simp only [genSpkGdhActiveBH, optNatMatchesE, eLet2,
        paSpkIdx, paV, smUpd, smMk,
        smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
        stPrin, stSpks, stUpd, stMk, peIkAPk, peSecIKAsign, sbMk, buMk,
        rNone_costUB, rBundle_costUB, nat2Eq, natEq,
        letV_costUB, bindV_costUB, caseOptV_costUB, liftGdhComp_costUB, gPrim_costUB,
        sigChalQ_dsl_costUB, sBytes32_costUB, sRandom64_costUB,
        qX25519Base_costUB, qKemKeyGen_costUB, qSigSign_costUB,
        encEC_costUB, encKEM_costUB, takeKB_costUB, eLet_costUB, eCaseOpt_costUB, eAny_costUB, eFind_costUB,
        u32OfNat_costUB, litB_costUB, v_costUB, Comp.costUB, Expr.costUB,
        List.length_nil, PNat.val_ofNat, bits_0, bits_1, bits_32,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.bits_64, bits_1568]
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

theorem gdhOnlineArmsH_all_cost_le (S : Setup) (f : KeyIndKFuels) :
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

end

end Computational.Proofs.WordRAM.Form1.GdhHOnlineArms
