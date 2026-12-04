/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.KindedDispatch
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.RoTableBudget -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoistCost
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost

/-!
# Cost Bounds for Hoisted Shadow-Indexed `KeyInd` Gap-DH Session Legs (E8 lane A1)

Atomic `Comp.cost` bounds for the hoisted session legs and stage-1 finisher of `KeyIndGapDhKH`.
The bounds coincide with those of the unhoisted legs in `KeyIndGapDhKCost`, so every downstream
per-arm budget is unchanged.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost

open OracleSpec
open _root_.SignalPqxdh (Setup Bytes F_X25519 QueryBudget KeyIndQuery)
open _root_.SignalPqxdh.Security (stepCostBudgetSplit keyIndQueryKind)
open _root_.ReductionDsl (
  Ty Var Expr Comp Env Iface
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqKeyIndCodec
  AtomicPureOp atomicPureOps atomicBaseSamplers unifSamplers AtomicBaseUnif
  PB drKeyT bits bits_mono
)
open _root_.SignalPqxdh.Costed (PTag)
open _root_.SignalPqxdh.LegacyCosted (B pqSig pqxdhOps pqGapDhIface pqSamplers)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  PT Ext v letV bindV caseOptV caseSumV findMV anyMV mapMV foldMV
  eLet eCaseOpt eCaseSum eFind eAny eMap eqB orE eLet2
  fgPosTy fgPatchEntryTy drKeyTy simTy keyIndStateTy keyIndRespTy
  paramsTy params2Ty gdhStateTy gdhState2Ty initQTy accQTy
  fePos1 fePos2 fePos3 fePos4 feSs feDk feMk ddhQ ddhEqC ddhEqOptC
  gPrim sBytes32 sRandom64 sDrKey96
  qX25519 qX25519Base qIsCanonical qPow8 qSigPkGen qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps
  mkSecretPosC computePosC computeOptPosInitC chooseInitRandC chooseRespRandC
  koskBundleOkPowsC koskSenderOkPowsC resolveSigPkC lookupSpkSkC
  honestPeerC checkProvC findHonestC finishAcceptGdhC
  slice32 litB takeKB lenB natEq nat2Eq nat3Eq sidEq kyberEq kyberCheckE
  u32OfNat eqU32 optU32Eq isSomeE optFst optSnd nonZero32 encEC encKEM
  initSidE initSlotIdxE ephSidMatchesE spkFlatIdxE opkFlatIdxE
  stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb
  peSecIKA0 peIkAPk peSecIKAsign peIkSignPk peMk peUpd
  sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk sbMk sbUpd
  oeOpkSk oeOpkPk oeConsumed oeMk oeUpd
  buIkB buSpkB buSpkId buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig buMk
  hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt hdMk
  seSid seMk seUpd reMk reUpd stMk stUpd
  qK qJ qO qHdr qKJO
  rNone rInitPrin rPk rCorr rBundle rHdr rInitUnfresh rAccFresh rDrKey rSpkSk
  paU paV paUp paPrinFlag paPrinIdx paDhFlag paEphIdx paSpkIdx paOpkMode paOpkIdx paMode
  pa2U pa2V pa2Up pa2PrinTarget pa2DhFlag pa2EphTarget pa2SpkTarget pa2OpkMode pa2OpkTarget pa2Mode
  smBase smFgL smRaw smLog smPows smMk smUpd
  wrapBase wrapSim wrapBase2 wrapSim2
  initPrinGdhB initPrinGdh2B corruptB genSpkGdhB genSpkGdh2B genOpkGdhB genOpkGdh2B
  testB revealB registerGdhB revealSpkB
  logFindC logFind2C spkPowsC initDh1CandC respDh1CandC findMapStepC findMapStep2C
  entryMatchesC mulRight rs freshE
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  isSecEntry
  letV_costUB bindV_costUB caseOptV_costUB caseSumV_costUB
  findMV_costUB anyMV_costUB mapMV_costUB foldMV_costUB
  eLet_costUB eCaseOpt_costUB eCaseSum_costUB eFind_costUB eAny_costUB eMap_costUB
  litB_costUB takeKB_costUB lenB_costUB eqB_costUB u32OfNat_costUB eqU32_costUB
  sBool_costUB sBytes32_costUB sRandom64_costUB sDrKey96_costUB sIndex_costUB
  qX25519_costUB qX25519Base_costUB qIsCanonical_costUB qPow8_costUB
  qSigPkGen_costUB qSigSign_costUB qSigVerify_costUB
  qKemKeyGen_costUB qKemEncaps_costUB qKemDecaps_costUB ddhQ_costUB
  gPrim_costUB v_costUB mkSecretPosC_costUB computePosC_costUB computeOptPosInitC_costUB
  koskBundleOkPowsC_costUB koskSenderOkPowsC_costUB resolveSigPkC_costUB lookupSpkSkC_costUB
  honestPeerC_costUB checkProvC_costUB findHonestC_costUB chooseInitRandC_costUB
  finishAcceptGdhC_costUB encEC_costUB encKEM_costUB slice32_costUB
  rNone_costUB rInitPrin_costUB rPk_costUB rCorr_costUB rBundle_costUB rHdr_costUB
  rInitUnfresh_costUB rAccFresh_costUB rDrKey_costUB rSpkSk_costUB
  qK_costUB qJ_costUB qO_costUB qHdr_costUB
  smBase_costUB smFgL_costUB smRaw_costUB smLog_costUB smPows_costUB
  paU_costUB paV_costUB paUp_costUB paPrinFlag_costUB paPrinIdx_costUB
  paDhFlag_costUB paEphIdx_costUB paSpkIdx_costUB paOpkMode_costUB paOpkIdx_costUB paMode_costUB
  wrapBase_costUB wrapSim_costUB
  logFindC_costUB spkPowsC_costUB initDh1CandC_costUB respDh1CandC_costUB findMapStepC_costUB
  bits_0 bits_1 bits_2 bits_32 bits_64 bits_96 bits_128 bits_160 bits_192
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlSearchResTy avlSearchB192C avlInsertAtPathC
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_cost_le avlInsertAtPathC_cost_le
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.ReductionDsl.KindedDispatch (
  DispatchesTo costAt_eq_of_dispatchesTo costAt_le_arm_cost_of_dispatchesTo
)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface aiOfIface aiGapDh aiSigDdh
  embedSort embedTy embedCtx embedVar
  exprRename exprRename_cost compRename compRename_cost
  aop mapOpExpr mapExpr expr_cost_two_mul_le mapSamp mapSampH mapSampCast mapKeyIndPrimTag
  mapComp mapComp_cost_two_mul_le mapComp_cost_eleven_mul_le sampR64W
  tlGapDhKeyInd tlSigDdhKeyInd finSidToNatExpr
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.RoTableBudget (
  roTableKappa roTableStepCost
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  dispatchKeyIndQ_ro_costAt_le dispatchKeyIndQ_online_costAt_le
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  wkRen1 dispatchKeyIndQ
  finPairToNatE finTripleToNatE initPayToNatE accPayToNatE atomicRNoneE emptyVarRen
  ren2 ren3 ren4 runAt2 runAt3 runAt4
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget
  seqFgEntryTy fgSessCtrTy fgListAndShadowTy roPosPackTy
  fgPatchShadowC sessScanMinPredC fgSessScanC fgSessScanPackC
  roParsedPrePos160C roParsedPrePos192C
  extractMode0KC gdhFinishK extractMode0_2KC gdhFinish2K
  fgRoValAtomicTy rawRoValAtomicTy fgShadowAtomicTy simShadowAtomicTy
  gdhShadowStateAtomicTy gdhShadowState2AtomicTy
  genSpkGdhActiveKB initiateGdhShadowB initiateGdh2ShadowB initiateGdhActiveShadowInnerB
  acceptOpkGdhCoreShadowB acceptOpkGdhShadowB acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB
  GdhAtomicLift gdhLift2Key gdhLift1Key liftGdhAtomic
  ren1 wkSndVar runAt1 sampleDrKey96LiftC
  roNotPrefixE roLenEqE seqFgEntryDkE roHitRespSimE rawMissRespSimE parsedMissRespSimE
  roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC roParsedShadowAtomicC
  liftKind0NoFgArm liftKind0SessArm liftKind1RoArm wrapSimSessArm wrapNoFgArm
  gdhShadowHandle2Atomic gdhShadowHandleAtomic gdhShadowFinish2Atomic gdhShadowFinishAtomic
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  extractMode0KCH gdhFinishKH initiateGdh2ShadowBH initiateGdhActiveShadowInnerBH
  acceptOpkGdhCoreShadowBH acceptOpkGdh2ShadowBH acceptNoOpkGdhShadowBH
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  bundleP8C koskBundleOkPowsHC lookupSpkSkHC resolveSigPkHC honestPeerHC checkProvHC
  chooseInitRandHC findHonestHC finishAcceptGdhHC initDh1CandHC koskSenderOkPowsHC
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  bundleP8C_costUB koskBundleOkPowsHC_costUB lookupSpkSkHC_costUB resolveSigPkHC_costUB
  honestPeerHC_costUB checkProvHC_costUB chooseInitRandHC_costUB findHonestHC_costUB
  finishAcceptGdhHC_costUB initDh1CandHC_costUB koskSenderOkPowsHC_costUB
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  StdGdhLift fgPatchShadowC_atomic_cost_le
)

private theorem expr_cost_le_costUB {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    e.cost ≤ e.costUB := by
  have h := (Comp.ret (I := pqGapDhIface) e).cost_le_costUB
  simp only [Comp.cost, Comp.costUB] at h
  omega

private theorem mapExpr_cost_le_two_costUB {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    (mapExpr e).cost ≤ 2 * e.costUB := by
  have h2 := expr_cost_two_mul_le e
  have hUB := expr_cost_le_costUB e
  omega

private theorem liftGdhAtomic_cost_le_three_costUB {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    (liftGdhAtomic gl c).cost ≤ 3 * c.costUB := by
  rw [StdGdhLift.cost_eq_twoKey]
  have h11 := mapComp_cost_eleven_mul_le tlGapDhKeyInd c
  have hUB := c.cost_le_costUB
  simp only [liftGdhAtomic, gdhLift2Key]
  omega

private theorem le_atomic_letV {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ : List PT} {τ₁ τ₂ : PT}
    (e : Expr pqxdhOps Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ) τ₂)
    {Bk : ℕ} (hk : (liftGdhAtomic gl (k .zero)).cost ≤ Bk) :
    (liftGdhAtomic gl (letV e k)).cost ≤ 2 * e.costUB + Bk + 2 := by
  rw [StdGdhLift.cost_eq_twoKey] at hk ⊢
  have he := mapExpr_cost_le_two_costUB e
  simp only [liftGdhAtomic, gdhLift2Key, letV, mapComp, Comp.cost] at hk ⊢
  omega

private theorem le_atomic_bindV {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ : List PT} {τ₁ τ₂ : PT}
    (m : Comp pqxdhOps pqGapDhIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ) τ₂)
    {Bm Bk : ℕ} (hm : (liftGdhAtomic gl m).cost ≤ Bm)
    (hk : (liftGdhAtomic gl (k .zero)).cost ≤ Bk) :
    (liftGdhAtomic gl (bindV m k)).cost ≤ Bm + Bk + 1 := by
  rw [StdGdhLift.cost_eq_twoKey] at hm hk ⊢
  simp only [liftGdhAtomic, gdhLift2Key, bindV, mapComp, Comp.cost] at hm hk ⊢
  omega

private theorem le_atomic_bindV_ub {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ : List PT} {τ₁ τ₂ : PT}
    (m : Comp pqxdhOps pqGapDhIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ) τ₂)
    {Bk : ℕ} (hk : (liftGdhAtomic gl (k .zero)).cost ≤ Bk) :
    (liftGdhAtomic gl (bindV m k)).cost ≤ 3 * m.costUB + Bk + 1 :=
  le_atomic_bindV gl m k (liftGdhAtomic_cost_le_three_costUB gl m) hk

private theorem le_atomic_ite {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ : List PT} {τ : PT}
    (b : Expr pqxdhOps Γ .bool) (t e : Comp pqxdhOps pqGapDhIface Γ τ)
    {Bt Be : ℕ} (ht : (liftGdhAtomic gl t).cost ≤ Bt) (he : (liftGdhAtomic gl e).cost ≤ Be) :
    (liftGdhAtomic gl (.ite b t e)).cost ≤ 2 * b.costUB + max Bt Be + 1 := by
  rw [StdGdhLift.cost_eq_twoKey] at ht he ⊢
  have hb := mapExpr_cost_le_two_costUB b
  simp only [liftGdhAtomic, gdhLift2Key, mapComp, Comp.cost] at ht he ⊢
  omega

private theorem le_atomic_caseOptV {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] {Γ : List PT} {τ₁ τ₂ : PT}
    (o : Expr pqxdhOps Γ (.opt τ₁)) (kn : Comp pqxdhOps pqGapDhIface Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ) τ₂)
    {Bn Bs : ℕ} (hn : (liftGdhAtomic gl kn).cost ≤ Bn)
    (hs : (liftGdhAtomic gl (ks .zero)).cost ≤ Bs) :
    (liftGdhAtomic gl (caseOptV o kn ks)).cost ≤ 2 * o.costUB + max Bn (Bs + 1) + 2 := by
  rw [StdGdhLift.cost_eq_twoKey] at hn hs ⊢
  have ho := mapExpr_cost_le_two_costUB o
  simp only [liftGdhAtomic, gdhLift2Key, caseOptV, mapComp, Comp.cost] at hn hs ⊢
  omega

private theorem fgPatchShadowC_atomic_cost_le_ub {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (kFg : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) :
    (liftGdhAtomic gl (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr)).cost ≤
      1336 * kFg + 2 * fgL.costUB + 2 * fgSess.costUB + 2 * ctr.costUB + 350 := by
  have h := fgPatchShadowC_atomic_cost_le gl kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr
  have h1 := mapExpr_cost_le_two_costUB fgL
  have h2 := mapExpr_cost_le_two_costUB fgSess
  have h3 := mapExpr_cost_le_two_costUB ctr
  omega

local macro "peel_atomic_cost" : tactic => `(tactic|
  repeat (first
    | (apply le_atomic_bindV; · exact fgPatchShadowC_atomic_cost_le_ub _ _ _ _ _ _ _ _ _ _)
    | apply le_atomic_letV
    | apply le_atomic_bindV_ub
    | apply le_atomic_ite
    | apply le_atomic_caseOptV
    | exact liftGdhAtomic_cost_le_three_costUB _ _))

theorem initiateGdh2ShadowBH_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (hasOpk : Bool) (x : Var Γ₄ initQTy) :
    (liftGdhAtomic gl (initiateGdh2ShadowBH S f (Δ := Δ) pa sm bSt fgSh hasOpk x)).cost ≤
      1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh +
        23000 * min f.kOn S.N_sess_tot + 55000 := by
  cases hasOpk <;> (
    apply Nat.le_trans
    · dsimp only [initiateGdh2ShadowBH]; peel_atomic_cost
    · have hb1568 : _root_.ReductionDsl.bits 1568 = 11 := by decide
      simp only [ephSidMatchesE, pa2U, pa2DhFlag, pa2EphTarget, initSidE,
        sidEq, eLet2, nat3Eq, nat2Eq, natEq, isSomeE, optFst,
        buIkB, buSpkB, buSpkSig, buOpkB, buPqspkB, buPqspkSig,
        peSecIKA0, peIkAPk, seSid, stSess, stPrin,
        seMk, seUpd, stUpd, stMk, smUpd, smMk,
        eLet_costUB, eCaseOpt_costUB, eCaseSum_costUB, eAny_costUB, eFind_costUB,
        gPrim_costUB, sBytes32_costUB, qX25519Base_costUB, qSigVerify_costUB, qKemEncaps_costUB,
        bundleP8C_costUB, koskBundleOkPowsHC_costUB, resolveSigPkHC_costUB, lookupSpkSkHC_costUB,
        computePosC_costUB, computeOptPosInitC_costUB,
        honestPeerHC_costUB, checkProvHC_costUB, chooseInitRandHC_costUB, findHonestHC_costUB,
        encEC_costUB, encKEM_costUB, litB_costUB, lenB_costUB, takeKB_costUB,
        rNone_costUB, rHdr_costUB, rInitUnfresh_costUB,
        smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
        v_costUB, Comp.costUB, Expr.costUB, List.length_nil, PNat.val_ofNat, bits_32, bits_64, hb1568,
        ↓reduceIte, Bool.false_eq_true]
      omega)

theorem initiateGdhActiveShadowInnerBH_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat)
    (hasOpk : Bool) (x : Var Γ₄ initQTy) :
    (liftGdhAtomic gl (initiateGdhActiveShadowInnerBH S f (Δ := Δ)
        pa sm bSt fgSh sendOpkCnt hasOpk x)).cost ≤
      1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh +
        23000 * min f.kOn S.N_sess_tot + 55000 := by
  cases hasOpk <;> (
    apply Nat.le_trans
    · dsimp only [initiateGdhActiveShadowInnerBH]; peel_atomic_cost
    · have hb1568 : _root_.ReductionDsl.bits 1568 = 11 := by decide
      simp only [initSidE, sidEq, eLet2, nat3Eq, nat2Eq, natEq, isSomeE, optFst,
        buIkB, buSpkB, buSpkSig, buOpkB, buPqspkB, buPqspkSig,
        peSecIKA0, peIkAPk, seSid, stSess, stPrin,
        seMk, seUpd, stUpd, stMk, smUpd, smMk,
        eLet_costUB, eCaseOpt_costUB, eCaseSum_costUB, eAny_costUB, eFind_costUB,
        gPrim_costUB, sBytes32_costUB, qX25519Base_costUB, qSigVerify_costUB, qKemEncaps_costUB,
        bundleP8C_costUB, koskBundleOkPowsHC_costUB, resolveSigPkHC_costUB, lookupSpkSkHC_costUB,
        computePosC_costUB, computeOptPosInitC_costUB,
        honestPeerHC_costUB, checkProvHC_costUB, chooseInitRandHC_costUB, findHonestHC_costUB,
        encEC_costUB, encKEM_costUB, litB_costUB, lenB_costUB, takeKB_costUB,
        rNone_costUB, rHdr_costUB, rInitUnfresh_costUB,
        paU_costUB, paDhFlag_costUB, paEphIdx_costUB, paOpkMode_costUB,
        smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
        v_costUB, Comp.costUB, Expr.costUB, List.length_nil, PNat.val_ofNat, bits_1, bits_32, bits_64, hb1568,
        ↓reduceIte, Bool.false_eq_true]
      omega)

theorem acceptOpkGdhCoreShadowBH_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (opkModeB : Var Γ₁ .bool) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (liftGdhAtomic gl (acceptOpkGdhCoreShadowBH S f (Δ := Δ) opkModeB sm bSt fgSh x)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35000 := by
  apply Nat.le_trans
  · dsimp only [acceptOpkGdhCoreShadowBH]; peel_atomic_cost
  · simp only [kyberCheckE, kyberEq, qKJO, optU32Eq, nonZero32, eLet2,
      nat3Eq, nat2Eq, natEq,
      hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt,
      peSecIKA0, peIkAPk, sbSpkSk, sbSpkPk, sbPqspkSk, oeOpkSk, oeOpkPk, oeUpd, oeMk,
      stUsedO, stUsedN, stPrin, stSpks, stOpks, stKyb,
      qK_costUB, qJ_costUB, qO_costUB, qHdr_costUB,
      eLet_costUB, eCaseOpt_costUB, eAny_costUB, eFind_costUB, eMap_costUB,
      gPrim_costUB, qIsCanonical_costUB, qX25519_costUB, qKemDecaps_costUB, qPow8_costUB,
      koskSenderOkPowsHC_costUB, computePosC_costUB, mkSecretPosC_costUB, finishAcceptGdhHC_costUB,
      litB_costUB, lenB_costUB, eqB_costUB, u32OfNat_costUB, eqU32_costUB,
      rNone_costUB, smFgL_costUB, smPows_costUB,
      v_costUB, Comp.costUB, Expr.costUB, List.length_nil, List.length_replicate,
      PNat.val_ofNat, bits_32]
    omega

theorem acceptOpkGdh2ShadowBH_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (liftGdhAtomic gl (acceptOpkGdh2ShadowBH S f (Δ := Δ) pa sm bSt fgSh x)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35050 := by
  apply Nat.le_trans (le_atomic_letV gl _ _
    (acceptOpkGdhCoreShadowBH_atomic_cost_le gl S f .zero sm bSt fgSh x))
  simp only [pa2OpkMode, v_costUB, Expr.costUB]; omega

theorem acceptNoOpkGdhShadowBH_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (liftGdhAtomic gl (acceptNoOpkGdhShadowBH S f (Δ := Δ) sm bSt fgSh x)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35000 := by
  apply Nat.le_trans
  · dsimp only [acceptNoOpkGdhShadowBH]; peel_atomic_cost
  · simp only [kyberCheckE, kyberEq, qKJO, optU32Eq, nonZero32, eLet2,
      nat3Eq, nat2Eq, natEq,
      hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt,
      peSecIKA0, peIkAPk, sbSpkSk, sbSpkPk, sbPqspkSk,
      stUsedO, stUsedN, stPrin, stSpks, stOpks, stKyb,
      qK_costUB, qJ_costUB, qO_costUB, qHdr_costUB,
      eLet_costUB, eCaseOpt_costUB, eAny_costUB, eFind_costUB,
      gPrim_costUB, qIsCanonical_costUB, qX25519_costUB, qKemDecaps_costUB, qPow8_costUB,
      koskSenderOkPowsHC_costUB, computePosC_costUB, finishAcceptGdhHC_costUB,
      litB_costUB, lenB_costUB, eqB_costUB, u32OfNat_costUB, eqU32_costUB,
      rNone_costUB, smFgL_costUB, smPows_costUB,
      v_costUB, Comp.costUB, Expr.costUB, List.length_nil, List.length_replicate,
      PNat.val_ofNat, bits_32]
    omega

/-- Closed form of the hoisted stage-1 finisher's `costUB`. The candidate pass drops the
per-candidate `pow8` (`423 → 359` on the `min kOn N_dh` coefficient). -/
private theorem gdhFinishKH_costUB (S : Setup) (f : KeyIndKFuels) :
    (gdhFinishKH S f).costUB =
      69 * (min f.kOn S.N_dh) ^ 2 + 69 * f.kOn * min f.kOn S.N_dh +
        66 * min f.kOn S.N_dh * min f.kOn S.N_sess_tot +
        359 * min f.kOn S.N_dh + 263 * min f.kOn S.N_sess_tot + 2132 * f.kOff + 409 := by
  simp only [gdhFinishKH, extractMode0KCH, logFindC_costUB, spkPowsC_costUB, findMapStepC_costUB,
    initDh1CandHC_costUB, respDh1CandC_costUB, slice32_costUB,
    smBase_costUB, smLog_costUB, smPows_costUB, paU_costUB, paV_costUB, paMode_costUB, natEq,
    letV_costUB, bindV_costUB, caseOptV_costUB, findMV_costUB, foldMV_costUB,
    eCaseOpt_costUB, eMap_costUB, ddhQ_costUB, litB_costUB, v_costUB, Comp.costUB, Expr.costUB,
    List.length_replicate, PNat.val_ofNat, bits_0, bits_1, bits_2, bits_32, bits_64, bits_96, bits_128]
  ring

/-- Hoisted stage-1 finisher: same bound as the unhoisted `gdhFinishK_atomic_cost_le`. -/
theorem gdhFinishKH_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels) :
    (liftGdhAtomic gl (gdhFinishKH S f)).cost ≤
      207 * (min f.kOn S.N_dh) ^ 2 + 207 * f.kOn * min f.kOn S.N_dh +
        198 * min f.kOn S.N_dh * min f.kOn S.N_sess_tot +
        1269 * min f.kOn S.N_dh + 789 * min f.kOn S.N_sess_tot + 6396 * f.kOff + 1230 := by
  have h3 := liftGdhAtomic_cost_le_three_costUB gl (gdhFinishKH S f)
  have h3' : 3 * (gdhFinishKH S f).costUB =
      207 * (min f.kOn S.N_dh) ^ 2 + 207 * f.kOn * min f.kOn S.N_dh +
        198 * min f.kOn S.N_dh * min f.kOn S.N_sess_tot +
        1077 * min f.kOn S.N_dh + 789 * min f.kOn S.N_sess_tot + 6396 * f.kOff + 1227 := by
    rw [gdhFinishKH_costUB]; ring
  omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost
