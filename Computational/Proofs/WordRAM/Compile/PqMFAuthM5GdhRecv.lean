/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuth
import Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Compile.QueriesInTac
import Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
import Computational.Proofs.WordRAM.Form1.PqT1TightHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps

/-!
# Macro-Free Word-RAM Compilation, Split Costs, Fuels & `RawStats1` for Audit-M5 `gdhRecv` (`PqMFAuthM5GdhRecv`)

Untrusted, proofs only (`std3` axioms only). Defines the canonical truncating macro-free
Word-RAM transducer `authM5GdhRecvRedOf` for `a1g2RecvKindProgH` (Audit-M5 Arm 4, Case-A
`DH1`-only Gap-DH) and proves:
* `a1g2RecvKindProgH_splitCert`, `gdhRecvSplitNums`, `gdhRecvFuels`, `au_gdhRecv_fuels_okT`;
* `a1g2RecvH_{init,handle,finish}_{pb,nb}`, `a1g2RecvH_pqAuthMFOpB`;
* `a1g2RecvKindProgH_size_le`, `a1g2RecvH_red_qin`, `a1g2RecvH_inRange`;
* `auth_gdhRecv_rawStats : RawStats1 (2 ^ 22) 69501 3440551 474001 255000000 1130 1133 0`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhRecv

open _root_.MainSecurity (OracleRAMTransducer RAMKindBudget wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface PB Ty bits bits_mono
  pqAtomicOps pqAtomicSig reductionSizeBudget)
open _root_.SignalPqxdh (AuthQuery F_X25519 QueryBudget Setup authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.LegacyCosted (B pqGapDhIface pqPrimIface pqSig pqSigAndDdhIface pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind stepCostBudget stepCostBudgetRAM
  stepCostBudgetSplit stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext aBundle aInitPrin aNone aPk aRecvHonest
  aRecvUnfresh aSendFresh aSendUnfresh anyMV bindV buIkB buMk buOpkB buPqspkB buPqspkId buPqspkSig
  buSpkB buSpkId buSpkSig bundleLenOkE bytesEmpty caseOptV caseSumV ddhEqC ddhEqOptC eAny eCaseOpt
  eCaseSum eFind eMap encEC encKEM entryMatchesC feDk findHonestC findHonestHC findMV firstMsgADE
  foldMV fsBase fsL fsLog fsPows fsRaw fsResp fsRootL fsUpd hdEkAPk hdIkAPk hdKemCt hdMk hdOpkId
  hdPqspkId hdSpkId isGameOpkHC isGameSpkHC isSomeE koskBundleOkPowsC koskBundleOkPowsHC
  koskSenderOkPowsC kyberCheckE letV lookupSpkSkC mapMV mkSecretPosC nat2Eq nat3Eq natEq oeConsumed
  oeOpkPk oeOpkSk oeUpd optFst optSnd optU32Eq pa2Role pa2U pa2V peCorrupted peIkAPk peMk peSecIKA0
  peSecIKAsign pkP1 pkP2 pkP3 pkP4 pkSs pmAeadCt pmEphAPk pmHdr pmPqMsg q4 reCk rePos reRk reRk1
  resolveSigPkC resolveSigPkHC sbMk sbPqspkPk sbPqspkSk sbSpkPk sbSpkSk seMk sendGuardE sidEq
  slice32 stAdv stKyb stOpks stPrin stSecb stSess stSpks stUpd stUsedN stUsedO stUsedS twoSideC
  twoSideOptC v zero32)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (boolOr bytesBeq hdrEkAPk hdrIkAPk hdrKemCt
  iasCk1_1 iasDrKey iasEkAPk iasEphAPk iasIkAPk iasKemCt iasMk iasPeerIkPk iasPeerOpkPk?
  iasPeerPqspkPk iasPeerSpkPk iasRk1 iasSpqrSalt? litB sameSaltKeyE saltBytesE widenB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (compLitSize compRename compRename_cost
  compRename_size embedTy exprLitSize mapComp mapComp_size_le pqOpLitSize tlAuthSigDdh
  tlAuthSigDdh_sizeLe)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ wk1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (dispatchAuthQ_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery
  a1gHaltGuard2E_size_le auxFgCtrE auxFgRoAvlE auxFgRootCtrE auxFgRootRoAvlE auxFgRootSessE
  auxFgSessE auxPutSessSliceE auxRawAvlE auxSessSliceE fgAuxMkE liftGdh1 patchWithShadowC
  rootPatchWithShadowC saFgCtr saFgSess saRootCtr saRootSess)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
  (a1g2Kind0ArmCostBound a1gArm_corrupt_cost_le a1gArm_corrupt_size_sharp_le a1gArm_genOPK_cost_le
  a1gArm_genOPK_size_sharp_le a1gArm_initPrin_cost_le a1gArm_initPrin_size_sharp_le
  a1gArm_registerKey_cost_le a1gArm_registerKey_size_sharp_le a1gArm_revealDh_cost_le
  a1gArm_revealDh_size_sharp_le authKind0ArmSizeBound)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
  (a1gArm_roQuery_cost_le a1gArm_roQuery_size_le authKind1ArmCostBound authKind1ArmSizeBound)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_genSPKH
  a1gArm_roRootQueryH sendBundleOkB5E)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
  (a1gArm_roRootQueryH_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
  (a1g2Kind0ArmCostBoundH a1gArm_genSPKH_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (a1g2RecvKindFinish a1g2RecvKindInit a1g2RecvShadowStTy a1gRecvLiftA1gArm iasAdG iasAeadCtG
  iasMsgPlainG iasMsgPlainWireG sampleMsgKeys80GdhC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
  (a1g2RecvKindFinish_cost_le a1g2RecvKindFinish_size_le a1g2RecvKindInit_cost_le
  a1g2RecvKindInit_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH
  (a1g2RecvKindHandleH a1g2RecvKindProgH a1gRecvArm_recvH a1gRecvArm_sendH
  checkBundleProvExactGdhCH checkBundleSpkHonIdealGdhCH clampBundleB5E fgM5RecvSendShadowCH
  fgM5RecvSendShadowLegCH fgM5RecvShadowBH fgM5RecvShadowCH koskSenderOkPowsHC
  matchIdealAuthHandshakePreC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost
  (a1g2RecvKindHandleH_cost_unsplit_le a1g2RecvKindProgH_totalCost_le_stepCostBudget
  a1gRecvArm_recvH_bounds a1gRecvArm_sendH_bounds)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (compNB_dispatchAuthQ)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (authPhaseB authPhaseB_clampPhase1
  authPhaseB_dispatchAuthQ compNB_clampPhase1)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (auth_handlePC_small22
  natFinishPC_small22 natInitPC_small22 wordsFor_fb_hb2M_le_two_pow_192)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (noQHM_authRSer noQHM_natFinishPC
  noQHM_natHandlePC noQHM_natInitPC noQHM_pbSer noQHM_pqAuthSigDdhQuerySer noQHM_unitSer)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth (generic_auth_raw1)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (pqAuthSigAndDdhTC)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize (a1gArm_genSPKH_size_sharp_le
  a1gArm_roRootQueryH_size_le)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS
  costAtS_le_arm_cost_of_dispatchesToS)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ)
open Computational.Proofs.WordRAM.Form1.PqT1TightHalts (stepCostBudget_eq_RAM)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuKiTruncC_cost_le canonAuTruncC
  canonAuTruncR canonKiTruncC_auth_stats)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange
  mapQueryRed tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampExprSize clampIn1
  clampTypeCost cost_clampPhase1_le redQueriesIn_clampIn1 size_clampIn1_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (AuthSplitNums authNIO_ge_n
  canonAuthNatFuels natRC_all_fuels_ok_offOn stepCostBudgetRAM_floor)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (armSplitNumsOf1 canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOpsB_of_sites)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (authKindCounts_le_q_total pqCanonTSplit
  pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (SplitCost1Cert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auAuthSigDdhCapG_le
  pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolLay_phaseDesLen layW_authQ layW_bool
  layW_pbPair natRC pbPairLay_phaseDesLen pbSer_len sp_pbSer sp_unitSer unitSer_len)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay authRSer boolLay pbPairLay pbSer
  unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)
open _root_.SignalPqxdh.Security.RAM (authWireMin)

/-! ## §1. Split-Cost Certificate, Fuels, and Transducer Definitions -/

private theorem a1gRecvLiftA1gArm_cost_le {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
        a1g2ShadowStTy)) :
    (a1gRecvLiftA1gArm arm).cost ≤ arm.cost + 15 := by
  simp only [a1gRecvLiftA1gArm, Comp.cost, Expr.cost, Expr.v0, Expr.v1, compRename_cost]
  omega

private theorem dispatchAuthQ_v1_costAtS_kind0_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    (armInitPrin  : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armCorrupt   : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armGenSpk    : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (armGenOpk    : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (armSendOpk   : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armSendNoOpk : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvOpk   : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvNoOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRo        : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (armRoRoot    : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (armRevealDh  : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (armRegister  : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (s : sTy.denote) (q : AuthQuery S) {B₀ : ℕ}
    (hk : authQueryKind q = 0)
    (hInit : armInitPrin.cost ≤ B₀) (hCorr : armCorrupt.cost ≤ B₀)
    (hSpk : armGenSpk.cost ≤ B₀) (hOpk : armGenOpk.cost ≤ B₀)
    (hSO : armSendOpk.cost ≤ B₀) (hSN : armSendNoOpk.cost ≤ B₀)
    (hRO : armRecvOpk.cost ≤ B₀) (hRN : armRecvNoOpk.cost ≤ B₀)
    (hRev : armRevealDh.cost ≤ B₀) (hReg : armRegister.cost ≤ B₀) :
    costAtS (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister)
        (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B₀ + 22 := by
  let prog := dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
    armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister
  cases q with
  | initPrin u =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.initPrin u)) .nil)) 2 _ _ :=
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    exact (costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 2 ≤ 22)).trans
      (Nat.add_le_add_right hInit 22)
  | corruptIK u =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.corruptIK u)) .nil)) 4 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 4 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hCorr 22)
  | genSPK u j =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.genSPK u j)) .nil)) 6 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 6 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hSpk 22)
  | genOPK u j o =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.genOPK u j o)) .nil)) 8 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 8 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hOpk 22)
  | sendOPK u i bu m0 m1 =>
    have hD : DispatchesToS prog
        (.cons s (.cons ((authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil)) 10 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 10 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hSO 22)
  | sendNoOPK u i bu m0 m1 =>
    have hD : DispatchesToS prog
        (.cons s (.cons ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil)) 12 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 12 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hSN 22)
  | recvOPK k j o msg =>
    have hD : DispatchesToS prog
        (.cons s (.cons ((authCodec S).qenc (.recvOPK k j o msg)) .nil)) 14 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 14 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hRO 22)
  | recvNoOPK k j o msg =>
    have hD : DispatchesToS prog
        (.cons s (.cons ((authCodec S).qenc (.recvNoOPK k j o msg)) .nil)) 16 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 16 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hRN 22)
  | roQuery inp => simp [authQueryKind] at hk
  | roRootQuery rk dh => simp [authQueryKind] at hk
  | revealDhSecrets =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc .revealDhSecrets) .nil)) 22 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 22 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hRev 22)
  | registerKey pk =>
    have hD : DispatchesToS prog
        (.cons s (.cons ((authCodec S).qenc (.registerKey pk)) .nil)) 22 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 22 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hReg 22)

private theorem dispatchAuthQ_v1_costAtS_kind1_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    (armInitPrin  : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armCorrupt   : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armGenSpk    : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (armGenOpk    : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (armSendOpk   : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armSendNoOpk : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvOpk   : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvNoOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRo        : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (armRoRoot    : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (armRevealDh  : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (armRegister  : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (s : sTy.denote) (q : AuthQuery S) {B₁ : ℕ}
    (hk : authQueryKind q = 1)
    (hRo : armRo.cost ≤ B₁) (hRoRoot : armRoRoot.cost ≤ B₁) :
    costAtS (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister)
        (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B₁ + 20 := by
  let prog := dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
    armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister
  cases q with
  | roQuery inp =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.roQuery inp)) .nil)) 18 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 18 ≤ 20)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hRo 20)
  | roRootQuery rk dh =>
    have hD : DispatchesToS prog
        (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) 20 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 20 ≤ 20)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hRoRoot 20)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | sendOPK _ _ _ _ _
  | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | revealDhSecrets | registerKey _ =>
    simp [authQueryKind] at hk

/-- Concrete split-cost certificate for `a1g2RecvKindProgH` (`Auth.gdhRecv`), sharing the exact
`cOn` and `cOff` constants of `a1g2KindProgH_splitCert`. -/
def a1g2RecvKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (a1g2RecvKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1820 + 25 * Nat.log 2 S.N_dh) +
      (600 + 400 * F.M_on + 900 * F.M_off + 800 * F.M_dh + 500 * F.M_sess +
        130 * (F.M_on * F.M_dh) + 280 * F.M_dh ^ 2 + 40 * (F.M_dh * F.M_sess))
    cOn := 1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026
    cOff := 4500 * bits F.K_cap + 1375 * F.K_on + 6026
    fix_le := Nat.add_le_add (a1g2RecvKindInit_cost_le S b) (a1g2RecvKindFinish_cost_le S b)
    on_le := fun st t ht => by
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hMsessLe : F.M_sess ≤ F.K_on := by
        have hK : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
        rw [hK]; exact Nat.min_le_left _ _
      have h0 : a1g2Kind0ArmCostBound S F + 15 ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1g2Kind0ArmCostBound]; omega
      have h0H : a1g2Kind0ArmCostBoundH S F + 15 ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1g2Kind0ArmCostBoundH]; omega
      have h0R : 1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        rw [hMdh]; omega
      dsimp only [a1g2RecvKindProgH, a1g2RecvKindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind0_le _ _ _ _ _ _ _ _ _ _ _ _ st t ht
        ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_initPrin_cost_le S F) 15).trans h0))
        ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_corrupt_cost_le S F) 15).trans h0))
        ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_genSPKH_cost_le S F) 15).trans h0H))
        ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_genOPK_cost_le S F) 15).trans h0))
        ((a1gRecvArm_sendH_bounds S b true).1.trans h0R)
        ((a1gRecvArm_sendH_bounds S b false).1.trans h0R)
        ((a1gRecvArm_recvH_bounds S b true).1.trans h0R)
        ((a1gRecvArm_recvH_bounds S b false).1.trans h0R)
        ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_revealDh_cost_le S F) 15).trans h0))
        ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_registerKey_cost_le S F) 15).trans h0))).trans
        (by omega)
    off_le := fun st t ht => by
      have h1 : authKind1ArmCostBound F + 15 ≤ 4500 * bits F.K_cap + 1375 * F.K_on + 6000 := by
        dsimp only [authKind1ArmCostBound]; omega
      dsimp only [a1g2RecvKindProgH, a1g2RecvKindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t ht
        ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_roQuery_cost_le F) 15).trans h1))
        ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_roRootQueryH_cost_le F) 15).trans h1))).trans
        (by omega)
    split_le := by
      change _ ≤ stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hKcap : F.K_cap = F.M_off + 2 * F.M_on + 1 := rfl
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      have hBitsPos : 1 ≤ bits (F.M_off + 2 * F.M_on + 1) := by
        unfold bits; omega
      rw [hK0, hK1, hMdh, hKon, hKcap]
      have hOnMul := Nat.mul_le_mul_left F.M_on
        (show 1800 * F.K_ro + 40000 * F.M_on + 30000 * F.M_dh + 200026 ≤
          1800 * (F.M_off + F.M_on) + 40000 * F.M_on + 30000 * F.M_dh + 200026 by omega)
      refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
        _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _ _)
      change ((1820 + 25 * Nat.log 2 S.N_dh) +
          (600 + 400 * F.M_on + 900 * F.M_off + 800 * F.M_dh + 500 * F.M_sess +
            130 * (F.M_on * F.M_dh) + 280 * F.M_dh ^ 2 + 40 * (F.M_dh * F.M_sess))) +
          F.M_on * (1800 * F.K_ro + 40000 * F.M_on + 30000 * F.M_dh + 200026) +
          F.M_off * (4500 * bits (F.M_off + 2 * F.M_on + 1) + 1375 * F.M_on + 6026) ≤
        2 ^ 16 * (F.M_on + 1) * (F.M_on + 1) + 2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits (F.M_off + 2 * F.M_on + 1) + 4) +
          2 ^ 13 * F.M_off * F.M_on + 2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      generalize bits (F.M_off + 2 * F.M_on + 1) = bk at hBitsPos ⊢
      generalize Nat.log 2 S.N_dh = ld; generalize Nat.log 2 S.N_sess_tot = ls
      have hM2 : 2 * F.M_on ≤ F.M_on ^ 2 + 1 := by
        zify; nlinarith [sq_nonneg ((F.M_on : ℤ) - 1)]
      nlinarith [Nat.zero_le (F.M_on * ld), Nat.zero_le (F.M_off * ld),
        Nat.zero_le (F.M_on * ls), Nat.zero_le (F.M_off * ls), Nat.zero_le (F.M_on * bk),
        Nat.zero_le (F.M_off * bk), Nat.zero_le (F.M_off * F.M_on), Nat.zero_le (F.M_on * F.M_dh),
        Nat.zero_le (F.M_on * F.M_sess), Nat.zero_le (F.M_dh * F.M_sess), Nat.zero_le (F.M_dh ^ 2)] }

/-- Nominal `AuthSplitNums` with the `gdh` slot replaced by `a1g2RecvKindProgH_splitCert`. -/
@[expose] def gdhRecvSplitNums (S : Setup) (b : QueryBudget) : AuthSplitNums :=
  { canonAuthSplitNums S b with gdh := armSplitNumsOf1 (a1g2RecvKindProgH_splitCert S b) }

theorem gdhRecvSplitNums_cOn (S : Setup) (b : QueryBudget) :
    (gdhRecvSplitNums S b).gdh.cOn =
      1800 * (AuthKindFuels.ofBudget S b).K_ro + 40000 * (AuthKindFuels.ofBudget S b).K_on +
        30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200026 := by rfl

theorem gdhRecvSplitNums_cOff (S : Setup) (b : QueryBudget) :
    (gdhRecvSplitNums S b).gdh.cOff =
      4500 * bits (AuthKindFuels.ofBudget S b).K_cap +
        1375 * (AuthKindFuels.ofBudget S b).K_on + 6026 := by rfl

/-- Canonical native fuels for `authM5GdhRecvRedOf`. -/
@[expose] def gdhRecvFuels (S : Setup) (b : QueryBudget) (n : ℕ) : AuthNatFuels :=
  canonAuthNatFuels b n (gdhRecvSplitNums S b)

/-- Canonical truncating resampled `CostedReduction` for `a1g2RecvKindProgH`. -/
@[expose] def canonAuTGdhRecvR (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32) :=
  reSampR (pqBaseSampFn w hw0) (canonAuTruncR tightWidths (clampIn1 (a1g2RecvKindProgH S b)))

/-- Macro-free `RedCode` for `canonAuTGdhRecvR`. -/
@[expose] def canonAuTGdhRecvNatRCG (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuTGdhRecvR S b w (by omega))
    FB HB F.gdhXI F.gdhXS F.gdhXF F.gdhTDI F.gdhTSI F.gdhTDS F.gdhTSS F.gdhTDF F.gdhTSF
    (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (pbSer w 32 []) 3

/-- Compiled macro-free Word-RAM transducer for `a1g2RecvKindProgH`. -/
@[expose] def authM5GdhRecvRedOf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
      (canonAuTGdhRecvR S b w (by omega)) (canonAuTGdhRecvNatRCG S b hw n F))
    F.gdhKs

/-! ## §2. Static `authPhaseB`, `compNB`, and `redOpsB pqAuthMFOpB` Bounds -/

theorem a1g2RecvH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 30000 30 30 (a1g2RecvKindProgH S b).init = true := by
  simp only [a1g2RecvKindProgH, a1g2RecvKindInit,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.a1g2RecvInitDsl,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.fgInitRecv2Dsl,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.sampleRoleRecv2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2RecvH_init_nb (S : Setup) (b : QueryBudget) :
    compNB 2000 (a1g2RecvKindProgH S b).init = true := by
  simp only [a1g2RecvKindProgH, a1g2RecvKindInit,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.a1g2RecvInitDsl,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.fgInitRecv2Dsl,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.sampleRoleRecv2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2RecvH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 600000 + 2 * 500000 + 550)
      (8 * 15 + 2 * 60 + 2 * 50)
      (8 * 15 + 2 * 200 + 2 * 200)
      (a1g2RecvKindProgH S b).handle = true := by
  show authPhaseB _ _ _ (a1g2RecvKindHandleH S b) = true
  refine authPhaseB_dispatchAuthQ 50000 15 15 600000 60 200 500000 50 200 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2RecvH_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 45000 + 35) (a1g2RecvKindProgH S b).handle = true := by
  show compNB _ (a1g2RecvKindHandleH S b) = true
  refine compNB_dispatchAuthQ 6000 45000 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2RecvH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 300000 60 180 (a1g2RecvKindProgH S b).finish = true := by
  as_aux_lemma => kernel_rfl

theorem a1g2RecvH_finish_nb (S : Setup) (b : QueryBudget) :
    compNB 15000 (a1g2RecvKindProgH S b).finish = true := by
  as_aux_lemma => kernel_rfl

theorem a1g2RecvH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (a1g2RecvKindProgH S b) = true := by
  refine redOpsB_of_sites ?_ ?_ (by as_aux_lemma => kernel_rfl)
  · simp only [a1g2RecvKindProgH, a1g2RecvKindInit,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.a1g2RecvInitDsl,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.fgInitRecv2Dsl,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.sampleRoleRecv2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
    repeat' split
    all_goals as_aux_lemma => kernel_rfl
  · show Computational.Proofs.WordRAM.Compile.SitesBudgetV.compOpsB pqAuthMFOpB (a1g2RecvKindHandleH S b) = true
    refine compOpsB_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals as_aux_lemma => kernel_rfl

/-! ## §3. Static Size Bound `a1g2RecvKindProgH_size_le` -/

private theorem liftGdh1_size {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftGdh1 c argE).size = 2 + argE.size + (mapComp tlAuthSigDdh (liftGdhComp c)).size := by
  have h := compRename_size (ξ := fun {_} => wk1 (Γ := Γ)) (mapComp tlAuthSigDdh (liftGdhComp c))
  change (argE.size + 1) + (compRename (fun {_} => wk1) (mapComp tlAuthSigDdh (liftGdhComp c))).size + 1 = _
  omega

private theorem a1gRecvLiftA1gArm_size_le {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
        a1g2ShadowStTy)) :
    (a1gRecvLiftA1gArm arm).size ≤ arm.size + 15 := by
  simp only [a1gRecvLiftA1gArm, Comp.size, Expr.size, Expr.v0, Expr.v1, compRename_size]
  omega

private theorem pqBytesOps_opSize_zero (op : _root_.SignalPqxdh.LegacyCosted.pqBytesOps.Op) :
    _root_.SignalPqxdh.LegacyCosted.pqBytesOps.opSize op = 0 := by cases op <;> rfl

private theorem pqU32Ops_opSize_zero (op : _root_.SignalPqxdh.LegacyCosted.pqU32Ops.Op) :
    _root_.SignalPqxdh.LegacyCosted.pqU32Ops.opSize op = 0 := by cases op <;> rfl

private theorem liftGdhComp_litSize {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) : compLitSize (liftGdhComp c) = compLitSize c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => cases g <;> rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp [liftGdhComp, compLitSize, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
    simp [liftGdhComp, compLitSize, ih]

private theorem liftChal_size {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (Comp.liftChal (C := C) c).size = c.size := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp [Comp.liftChal, Comp.size, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
    simp [Comp.liftChal, Comp.size, ih]

private theorem liftChal_litSize {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (Comp.liftChal (C := C) c) = compLitSize c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp [Comp.liftChal, compLitSize, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
    simp [Comp.liftChal, compLitSize, ih]

private theorem liftChal_gdh_size {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    Comp.size (I := pqGapDhIface) c.liftChal = c.size :=
  liftChal_size c

private theorem liftChal_gdh_litSize {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (I := pqGapDhIface) c.liftChal = compLitSize c :=
  liftChal_litSize c

private theorem mapComp_liftGdhComp_size_le {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).size ≤ 10 * c.size + compLitSize c := by
  have h := mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe (liftGdhComp c)
  rw [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_size,
    liftGdhComp_litSize] at h
  exact h

private theorem bits_0 : bits 0 = 1 := by decide
private theorem bits_1 : bits 1 = 1 := by decide
private theorem bits_32 : bits 32 = 6 := by decide
private theorem bits_33 : bits 33 = 6 := by decide
private theorem bits_64 : bits 64 = 7 := by decide
private theorem bits_96 : bits 96 = 7 := by decide
private theorem bits_158 : bits 158 = 8 := by decide
private theorem bits_192 : bits 192 = 8 := by decide
private theorem bits_1536 : bits 1536 = 11 := by decide
private theorem bits_1568 : bits 1568 = 11 := by decide
private theorem bits_1569 : bits 1569 = 11 := by decide
private theorem bits_3168 : bits 3168 = 12 := by decide
private theorem F_X25519_len : F_X25519.length = 32 := by decide

local macro "leg_h_base_simp1" : tactic => `(tactic|
  simp only [Bool.false_eq_true, ↓reduceIte, liftGdhComp, liftBase, patchWithShadowC,
    rootPatchWithShadowC,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.sampleRootPair64LegC,
    entryMatchesC, ddhEqOptC, ddhEqC, twoSideC, twoSideOptC, mkSecretPosC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC, findHonestC, resolveSigPkC,
    koskBundleOkPowsC, koskSenderOkPowsC, lookupSpkSkC,
    findHonestHC, isGameSpkHC, isGameOpkHC, koskBundleOkPowsHC, resolveSigPkHC, bundleLenOkE,
    sendBundleOkB5E, clampBundleB5E, koskSenderOkPowsHC, checkBundleProvExactGdhCH,
    checkBundleSpkHonIdealGdhCH, matchIdealAuthHandshakePreC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC,
    sampleMsgKeys80GdhC, iasMk, iasIkAPk, iasPeerIkPk, iasPeerSpkPk, iasPeerOpkPk?, iasEkAPk,
    iasPeerPqspkPk, iasKemCt, iasEphAPk, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1,
    iasAdG, iasAeadCtG, iasMsgPlainG, iasMsgPlainWireG, sameSaltKeyE, saltBytesE, widenB,
    boolOr, bytesBeq, hdrIkAPk, hdrEkAPk, hdrKemCt, litB,
    pkP1, pkP2, pkP3, pkP4, pkSs, feDk, reRk, rePos, reRk1, reCk,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feP1, SignalPqxdh.Security.ReductionDsl.AuthHs.feP2,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feP3, SignalPqxdh.Security.ReductionDsl.AuthHs.feP4,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feSs, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp,
    fsPows, fsUpd, SignalPqxdh.Security.ReductionDsl.AuthHs.fsMk, stPrin, stSpks, stOpks, stSess,
    stUsedS, stUsedO, stUsedN, stKyb, stAdv, stSecb, stUpd,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stHasWon,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stSOE, SignalPqxdh.Security.ReductionDsl.AuthHs.stSNE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stROE, SignalPqxdh.Security.ReductionDsl.AuthHs.stRNE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stRo, SignalPqxdh.Security.ReductionDsl.AuthHs.stRoot,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stMk])

local macro "leg_h_base_simp2" : tactic => `(tactic|
  simp only [Bool.false_eq_true, ↓reduceIte, pa2U, pa2Role, pa2V,
    peMk, peSecIKA0, peIkAPk, peSecIKAsign, SignalPqxdh.Security.ReductionDsl.AuthHs.peIkSignPk,
    peCorrupted,
    sbMk, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk, oeOpkSk, oeOpkPk, oeConsumed, oeUpd,
    buMk, buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig,
    hdMk, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, pmHdr, pmEphAPk, pmPqMsg,
    pmAeadCt, seMk, aNone, aInitPrin, aBundle, aPk, aSendFresh, aSendUnfresh, aRecvHonest,
    aRecvUnfresh, saFgSess, saFgCtr, saRootSess, saRootCtr, natEq, nat2Eq, nat3Eq, sidEq, optU32Eq,
    isSomeE, sendGuardE, kyberCheckE, firstMsgADE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.kyberEq,
    SignalPqxdh.Security.ReductionDsl.AuthHs.eLet, SignalPqxdh.Security.ReductionDsl.AuthHs.eLet2,
    encEC, encKEM, slice32, bytesEmpty, zero32, optFst, optSnd,
    q4, letV, bindV, caseOptV, caseSumV, findMV, mapMV, anyMV, foldMV, eAny, eFind, eMap,
    eCaseOpt, eCaseSum, v,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM, Comp.foldBoundedM,
    Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96,
    Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C,
    Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
    SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE,
    Expr.boolNot, Expr.boolAnd, Expr.boolOr, Expr.listNil, Expr.listCons,
    Expr.findBounded, Expr.anyBounded, Expr.mapBounded, Expr.litBytes, Expr.bytesAppend,
    Expr.bytesCons, Expr.bytesWiden, Expr.bytesTakeK, Expr.bytesDrop, Expr.bytesLen,
    Expr.bytesBeq, Expr.bytesVarint, Expr.u32OfNat, Expr.u32Beq])

local macro "leg_h_size_simp" : tactic => `(tactic| (
  leg_h_base_simp1; leg_h_base_simp2;
  simp only [Comp.liftChal, liftChal_size, liftChal_gdh_size, Comp.size, Expr.size, pqxdhOps,
    ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr,
    pqBytesOps_opSize_zero, pqU32Ops_opSize_zero, bits_0, bits_1, bits_32, bits_33, bits_64,
    bits_96, bits_158, bits_192, bits_1536, bits_1568, bits_1569, bits_3168];
  simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]))

local macro "leg_h_litsz_simp" : tactic => `(tactic| (
  leg_h_base_simp1; leg_h_base_simp2;
  simp only [Comp.liftChal, liftChal_litSize, liftChal_gdh_litSize, compLitSize, exprLitSize,
    pqOpLitSize, List.length_nil, List.length_cons, List.length_replicate, F_X25519_len]))

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvSendShadowLegCH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))).size ≤
      125000 + 180 * bits F.K_on + 20 * bits F.K_ro + 140 * bits (min F.K_on S.N_dh) +
        40 * bits F.M_dh := by
  have hsz0 : (fgM5RecvSendShadowLegCH S F opk).size ≤
      12000 + 18 * bits F.K_on + 2 * bits F.K_ro + 14 * bits (min F.K_on S.N_dh) +
        4 * bits F.M_dh := by
    cases opk <;> (simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH]; leg_h_size_simp; omega)
  have hlit0 : compLitSize (fgM5RecvSendShadowLegCH S F opk) ≤ 3500 := by
    cases opk <;> (simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH]; leg_h_litsz_simp; omega)
  have hsz := mapComp_liftGdhComp_size_le (fgM5RecvSendShadowLegCH S F opk)
  omega

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvShadowBH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowBH S F opk))).size ≤
      125000 + 180 * bits F.K_on + 20 * bits F.K_ro + 60 * bits (min F.K_on S.N_dh) +
        20 * bits (min F.K_on S.N_send_tot) := by
  have hsz0 : (fgM5RecvShadowBH S F opk).size ≤
      12000 + 18 * bits F.K_on + 2 * bits F.K_ro + 6 * bits (min F.K_on S.N_dh) +
        2 * bits (min F.K_on S.N_send_tot) := by
    cases opk <;> (simp only [fgM5RecvShadowBH, fgM5RecvShadowCH]; leg_h_size_simp; omega)
  have hlit0 : compLitSize (fgM5RecvShadowBH S F opk) ≤ 3500 := by
    cases opk <;> (simp only [fgM5RecvShadowBH, fgM5RecvShadowCH]; leg_h_litsz_simp; omega)
  have hsz := mapComp_liftGdhComp_size_le (fgM5RecvShadowBH S F opk)
  omega

private theorem a1gRecvArm_sendH_size_le (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_sendH S F opk).size ≤
      126000 + 200 * bits F.K_on + 20 * bits F.K_ro + 180 * bits F.M_dh := by
  intro F
  have hHaltS := a1gHaltGuard2E_size_le F.K_on
    (.fst (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
    (.snd (.fst (.fst (.fst .v1))))
  have hS := fgM5RecvSendShadowLegCH_size_le S F opk
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hLiftS := liftGdh1_size (fgM5RecvSendShadowLegCH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0)))
  rw [hMdh] at hS
  dsimp only [a1gRecvArm_sendH, Comp.size]
  rw [hLiftS]
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE,
    auxSessSliceE, auxPutSessSliceE, auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE,
    auxFgRootCtrE, auxFgRootRoAvlE, auxRawAvlE, fgAuxMkE, Expr.size, Expr.v0, Expr.v1, Expr.v2] at hHaltS ⊢
  omega

private theorem a1gRecvArm_recvH_size_le (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_recvH S F opk).size ≤
      126000 + 200 * bits F.K_on + 20 * bits F.K_ro + 60 * bits F.M_dh + 20 * bits F.M_sess := by
  intro F
  have hHaltS := a1gHaltGuard2E_size_le F.K_on
    (.fst (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
    (.snd (.fst (.fst (.fst .v1))))
  have hS := fgM5RecvShadowBH_size_le S F opk
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hSendLe : min F.K_on S.N_send_tot ≤ F.M_sess := by
    change min F.K_on S.N_send_tot ≤ min F.M_on S.N_sess_tot
    have hK : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
    have hS' : S.N_send_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
    omega
  have hSendB : bits (min F.K_on S.N_send_tot) ≤ bits F.M_sess := bits_mono hSendLe
  have hLiftS := liftGdh1_size (fgM5RecvShadowBH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0)))
  rw [hMdh] at hS
  dsimp only [a1gRecvArm_recvH, Comp.size]
  rw [hLiftS]
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE,
    auxSessSliceE, auxPutSessSliceE, auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE,
    auxFgRootCtrE, auxFgRootRoAvlE, auxRawAvlE, fgAuxMkE, Expr.size, Expr.v0, Expr.v1, Expr.v2] at hHaltS ⊢
  omega

theorem a1g2RecvKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProgH S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hF : AuthKindFuels.ofBudget S b = F := rfl
  have hInit := a1g2RecvKindInit_size_le S b
  have hFin := a1g2RecvKindFinish_size_le S b
  have hScb : 3 * b.q_total + 1 ≤ stepCostBudget S b := by
    have hFl := _root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      _root_.SignalPqxdh.Security.stepCostLead_floor_le S b
    have h1 : 3 * b.q_total + 1 ≤ 498016 * (b.q_total + 1) * (b.q_total + 1) := by nlinarith
    omega
  have hB : bits (3 * b.q_total + 1) ≤ bits (stepCostBudget S b) := bits_mono hScb
  have hKon : bits F.K_on ≤ bits (stepCostBudget S b) :=
    (bits_mono (le_trans (AuthKindFuels.K_on_le_q_total S b) (by omega))).trans hB
  have hKro : bits F.K_ro ≤ bits (stepCostBudget S b) :=
    (bits_mono (le_trans (AuthKindFuels.K_ro_le_q_total S b) (by omega))).trans hB
  have hKcap : bits F.K_cap ≤ bits (stepCostBudget S b) := by
    have hCap : F.K_cap ≤ 3 * b.q_total + 1 := by
      change F.M_off + 2 * F.M_on + 1 ≤ 3 * b.q_total + 1
      have h1 : F.M_off ≤ b.q_total := Nat.min_le_right _ _
      have h2 : F.M_on ≤ b.q_total := Nat.min_le_right _ _
      omega
    exact (bits_mono hCap).trans hB
  have hMdh : bits F.M_dh ≤ bits (stepCostBudget S b) :=
    (bits_mono (le_trans (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) (by omega)))).trans hB
  have hMsess : bits F.M_sess ≤ bits (stepCostBudget S b) :=
    (bits_mono (le_trans (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) (by omega)))).trans hB
  have h1z := a1gArm_initPrin_size_sharp_le F; have h2z := a1gArm_corrupt_size_sharp_le F
  have h3z := a1gArm_genSPKH_size_sharp_le F; have h4z := a1gArm_genOPK_size_sharp_le F
  have h5z := a1gRecvArm_sendH_size_le S b true; have h6z := a1gRecvArm_sendH_size_le S b false
  have h7z := a1gRecvArm_recvH_size_le S b true; have h8z := a1gRecvArm_recvH_size_le S b false
  have h9z := a1gArm_roQuery_size_le F; have h10z := a1gArm_roRootQueryH_size_le F
  have h11z := a1gArm_revealDh_size_sharp_le F; have h12z := a1gArm_registerKey_size_sharp_le F
  dsimp only [authKind0ArmSizeBound, authKind1ArmSizeBound] at h1z h2z h3z h4z h5z h6z h7z h8z h9z h10z h11z h12z
  rw [hF] at h5z h6z h7z h8z
  have hl1 := a1gRecvLiftA1gArm_size_le (a1gArm_initPrin F)
  have hl2 := a1gRecvLiftA1gArm_size_le (a1gArm_corrupt F)
  have hl3 := a1gRecvLiftA1gArm_size_le (a1gArm_genSPKH F)
  have hl4 := a1gRecvLiftA1gArm_size_le (a1gArm_genOPK F)
  have hl9 := a1gRecvLiftA1gArm_size_le (a1gArm_roQuery F)
  have hl10 := a1gRecvLiftA1gArm_size_le (a1gArm_roRootQueryH F)
  have hl11 := a1gRecvLiftA1gArm_size_le (a1gArm_revealDh F)
  have hl12 := a1gRecvLiftA1gArm_size_le (a1gArm_registerKey F)
  have hDisp := dispatchAuthQ_size_le (qE := .v1)
    (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (a1gRecvArm_sendH S F true) (a1gRecvArm_sendH S F false)
    (a1gRecvArm_recvH S F true) (a1gRecvArm_recvH S F false)
    (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
  change (a1g2RecvKindInit S b).size + (a1g2RecvKindHandleH S b).size + (a1g2RecvKindFinish S b).size ≤ _
  dsimp only [a1g2RecvKindHandleH, reductionSizeBudget]
  rw [hF]; dsimp only [Expr.v1, Expr.size] at hDisp ⊢
  omega

/-! ## §4. `RedQueriesIn` (`TagSmall` & `AuthSigDdhTagInRange`), Fuels, and `RawStats1` -/

private theorem qin_dispatchAuthQ {P : pqAuthSigAndDdhIface.Tag → Prop}
    {σ out : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (qE : Expr pqAtomicOps (σ :: Γ) authQueryAtomicTy)
    (a0 a1 : Comp pqAtomicOps pqAuthSigAndDdhIface (.nat :: σ :: Γ) out)
    (a2 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat .nat :: σ :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat (.prod .nat .nat) :: σ :: Γ) out)
    (a4 a5 : Comp pqAtomicOps pqAuthSigAndDdhIface (authSendQAtomicTy :: σ :: Γ) out)
    (a6 a7 : Comp pqAtomicOps pqAuthSigAndDdhIface (authRecvQAtomicTy :: σ :: Γ) out)
    (a8 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 192 :: σ :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod (PB 32) (PB 32) :: σ :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthSigAndDdhIface (.unit :: σ :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 32 :: σ :: Γ) out)
    (h0 : QueriesIn P a0) (h1 : QueriesIn P a1) (h2 : QueriesIn P a2) (h3 : QueriesIn P a3)
    (h4 : QueriesIn P a4) (h5 : QueriesIn P a5) (h6 : QueriesIn P a6) (h7 : QueriesIn P a7)
    (h8 : QueriesIn P a8) (h9 : QueriesIn P a9) (h10 : QueriesIn P a10) (h11 : QueriesIn P a11) :
    QueriesIn P (dispatchAuthQ qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) := by
  dsimp only [dispatchAuthQ, QueriesIn]
  refine ⟨h0, ?_⟩
  refine ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h1, ?_⟩
  refine ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h2, ?_⟩
  refine ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h3, ?_⟩
  refine ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h4, ?_⟩
  refine ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h5, ?_⟩
  refine ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h6, ?_⟩
  refine ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h7, ?_⟩
  refine ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h8, ?_⟩
  refine ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h9, ?_⟩
  exact ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h10,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h11⟩

private theorem qin_a1gRecvLiftA1gArm {P : pqAuthSigAndDdhIface.Tag → Prop} {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
        a1g2ShadowStTy))
    (h : QueriesIn P arm) : QueriesIn P (a1gRecvLiftA1gArm arm) := by
  dsimp only [a1gRecvLiftA1gArm, QueriesIn]
  exact ⟨trivial, ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h, trivial⟩⟩

private theorem a1gRecvArm_sendH_qin {w : ℕ} (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1gRecvArm_sendH S F opk) := by
  cases opk <;> qin_pqa hw

private theorem a1gRecvArm_recvH_qin {w : ℕ} (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1gRecvArm_recvH S F opk) := by
  cases opk <;> qin_pqa hw

theorem a1g2RecvH_red_qin {w : ℕ} (S : Setup) (b : QueryBudget) (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1g2RecvKindProgH S b) := by
  refine ⟨?_, ?_, ?_⟩
  · change QueriesIn _ (a1g2RecvKindInit S b)
    qin_pqa hw
  · change QueriesIn _ (a1g2RecvKindHandleH S b)
    unfold a1g2RecvKindHandleH
    refine qin_dispatchAuthQ _ _ _ _ _ _ _ _ _ _ _ _ _
      (qin_a1gRecvLiftA1gArm _ (by qin_pqa hw))
      (qin_a1gRecvLiftA1gArm _ (by qin_pqa hw))
      (qin_a1gRecvLiftA1gArm _ (by qin_pqa hw))
      (qin_a1gRecvLiftA1gArm _ (by qin_pqa hw))
      (a1gRecvArm_sendH_qin S _ true hw) (a1gRecvArm_sendH_qin S _ false hw)
      (a1gRecvArm_recvH_qin S _ true hw) (a1gRecvArm_recvH_qin S _ false hw)
      (qin_a1gRecvLiftA1gArm _ (by qin_pqa hw))
      (qin_a1gRecvLiftA1gArm _ (by qin_pqa hw))
      (qin_a1gRecvLiftA1gArm _ (by qin_pqa hw))
      (qin_a1gRecvLiftA1gArm _ (by qin_pqa hw))
  · change QueriesIn _ (a1g2RecvKindFinish S b)
    qin_pqa hw

local macro "qin_range_tac" : tactic => `(tactic| (
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhToSigDdh,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp];
  all_goals (simp only [AuthSigDdhTagInRange, AuthPTagInRange, tightWidths]; try decide)))

private theorem a1gRecvArm_sendH_inRange (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    QueriesIn (AuthSigDdhTagInRange tightWidths) (a1gRecvArm_sendH S F opk) := by
  cases opk <;> qin_range_tac

private theorem a1gRecvArm_recvH_inRange (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    QueriesIn (AuthSigDdhTagInRange tightWidths) (a1gRecvArm_recvH S F opk) := by
  cases opk <;> qin_range_tac

theorem a1g2RecvH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (AuthSigDdhTagInRange tightWidths) (a1g2RecvKindProgH S b) := by
  refine ⟨?_, ?_, ?_⟩
  · change QueriesIn (AuthSigDdhTagInRange tightWidths) (a1g2RecvKindInit S b)
    qin_range_tac
  · change QueriesIn (AuthSigDdhTagInRange tightWidths) (a1g2RecvKindHandleH S b)
    unfold a1g2RecvKindHandleH
    refine qin_dispatchAuthQ _ _ _ _ _ _ _ _ _ _ _ _ _
      (qin_a1gRecvLiftA1gArm _ (by qin_range_tac))
      (qin_a1gRecvLiftA1gArm _ (by qin_range_tac))
      (qin_a1gRecvLiftA1gArm _ (by qin_range_tac))
      (qin_a1gRecvLiftA1gArm _ (by qin_range_tac))
      (a1gRecvArm_sendH_inRange S _ true) (a1gRecvArm_sendH_inRange S _ false)
      (a1gRecvArm_recvH_inRange S _ true) (a1gRecvArm_recvH_inRange S _ false)
      (qin_a1gRecvLiftA1gArm _ (by qin_range_tac))
      (qin_a1gRecvLiftA1gArm _ (by qin_range_tac))
      (qin_a1gRecvLiftA1gArm _ (by qin_range_tac))
      (qin_a1gRecvLiftA1gArm _ (by qin_range_tac))
  · change QueriesIn (AuthSigDdhTagInRange tightWidths) (a1g2RecvKindFinish S b)
    qin_range_tac

theorem a1g2RecvH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  stepCostBudget_eq_RAM S b ▸ a1g2RecvKindProgH_totalCost_le_stepCostBudget S b

theorem a1g2RecvH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hH := a1g2RecvKindHandleH_cost_unsplit_le S b
    have hFl := stepCostBudgetRAM_floor S b
    exact hH.trans (by rw [h0, Nat.zero_min]; omega)
  · have hTot := a1g2RecvH_totalCost_le_RAM S b
    have hSum : (a1g2RecvKindProgH S b).init.cost + b.q_total * (a1g2RecvKindProgH S b).handle.cost +
        (a1g2RecvKindProgH S b).finish.cost ≤ (a1g2RecvKindProgH S b).totalCost b.q_total := by
      have hMul : b.q_total * (a1g2RecvKindProgH S b).handle.cost ≤
          b.q_total * max pqAuthSigAndDdhIface.uCost
            ((a1g2RecvKindProgH S b).handle.cost + (authCodec S).codecCost) :=
        Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
      unfold CostedReduction.totalCost; omega
    have h1 : (a1g2RecvKindProgH S b).handle.cost ≤ b.q_total * (a1g2RecvKindProgH S b).handle.cost :=
      Nat.le_mul_of_pos_left _ hpos
    omega

/-- Static fuel obligations (`tStep_le`, `total_le`, `kind_le`) for `authM5GdhRecvRedOf` at
`gdhRecvFuels S b n`. -/
theorem au_gdhRecv_fuels_okT (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let R := authM5GdhRecvRedOf S b hs.1.1 n (gdhRecvFuels S b n)
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hFl := stepCostBudgetRAM_floor S b
  have hT := a1g2RecvH_inRange S b
  have hTc := redQueriesIn_clampIn1 _ _ hT
  let hSp := a1g2RecvKindProgH_splitCert S b
  have hHdl0 := a1g2RecvH_handleCost_le_RAM S b
  have hTot0 := a1g2RecvH_totalCost_le_RAM S b
  have hFix0 := hSp.fix_le
  have hct : clampTypeCost (.prod (PB 32) (PB 32)) ≤ 10000 := by decide
  have hi0 := cost_clampPhase1_le (a1g2RecvKindProgH S b).init
  have hHdl : 35 * (canonAuTGdhRecvR S b w hw0).handle.cost ≤ 12000 * stepCostBudgetRAM S b := by
    dsimp only [canonAuTGdhRecvR, reSampR]; rw [cost_reSampC]
    exact le_trans (Nat.mul_le_mul_left 35 (le_trans (canonAuKiTruncC_cost_le _ hT.handle)
      (Nat.mul_le_mul_left 310 hHdl0))) (by omega)
  have hTot : 35 * ((canonAuTGdhRecvR S b w hw0).init.cost +
      b.q_total * (canonAuTGdhRecvR S b w hw0).handle.cost +
      (canonAuTGdhRecvR S b w hw0).finish.cost) ≤ 12000 * stepCostBudgetRAM S b := by
    dsimp only [canonAuTGdhRecvR, reSampR]; rw [cost_reSampC, cost_reSampC, cost_reSampC]
    have hi := canonAuKiTruncC_cost_le _ hTc.init
    have hh := canonAuKiTruncC_cost_le _ hT.handle
    have hf := canonAuKiTruncC_cost_le _ hT.finish
    have hm := Nat.mul_le_mul_left b.q_total hh
    rw [Nat.mul_left_comm] at hm
    have hs0 : (a1g2RecvKindProgH S b).init.cost + b.q_total * (a1g2RecvKindProgH S b).handle.cost +
        (a1g2RecvKindProgH S b).finish.cost ≤ (a1g2RecvKindProgH S b).totalCost b.q_total := by
      have hMul : b.q_total * (a1g2RecvKindProgH S b).handle.cost ≤
          b.q_total * max pqAuthSigAndDdhIface.uCost
            ((a1g2RecvKindProgH S b).handle.cost + (authCodec S).codecCost) :=
        Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
      unfold CostedReduction.totalCost; omega
    dsimp only [canonAuTruncR, mapQueryRed, canonAuTruncC, clampIn1] at hi hh hf hm ⊢
    omega
  have hFix : 35 * ((canonAuTGdhRecvR S b w hw0).init.cost +
      (canonAuTGdhRecvR S b w hw0).finish.cost) ≤ 10850 * hSp.cFix + 200000000 := by
    dsimp only [canonAuTGdhRecvR, reSampR]; rw [cost_reSampC, cost_reSampC]
    have hi := canonAuKiTruncC_cost_le _ hTc.init
    have hf := canonAuKiTruncC_cost_le _ hT.finish
    dsimp only [canonAuTruncR, mapQueryRed, canonAuTruncC, clampIn1] at hi hf ⊢
    omega
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  dsimp only [authM5GdhRecvRedOf, canonAuTGdhRecvNatRCG, gdhRecvFuels, gdhRecvSplitNums,
    canonAuthNatFuels]
  exact natRC_all_fuels_ok_offOn S b hs.1.1 (le_trans (by unfold authWireMin; decide) hs.2.1)
    (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
    (armSplitNumsOf1 hSp) hHdl hTot hFix hSp.split_le

/-- **Exact `RawStats1` for `Auth.gdhRecv` (`authM5GdhRecvRedOf`)** at `N₀ = 2 ^ 22`. -/
theorem auth_gdhRecv_rawStats {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats1 (2 ^ 22) 69501 3440551 474001 255000000 1130 1133 0
      (authM5GdhRecvRedOf S b hs.1.1 n F) := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := clampIn1 (a1g2RecvKindProgH S b)
  exact generic_auth_raw1 (I := pqAuthSigAndDdhIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthSigDdhCapG authAnsCap) (auAuthSigDdhCapG_le (by decide))
    (pqAuthSigDdhQuerySer hw0) (noQHM_pqAuthSigDdhQuerySer hw0) P0 (canonAuTruncR tightWidths P0)
    (canonKiTruncC_auth_stats tightWidths P0.init) (canonKiTruncC_auth_stats tightWidths P0.handle)
    (canonKiTruncC_auth_stats tightWidths P0.finish) (canonAuTGdhRecvNatRCG S b hs.1.1 n F) F.gdhKs
    (authPhaseB_clampPhase1 (a1g2RecvH_init_pb S b)) (a1g2RecvH_handle_pb S b) (a1g2RecvH_finish_pb S b)
    (compNB_clampPhase1 (a1g2RecvH_init_nb S b)) (a1g2RecvH_handle_nb S b) (a1g2RecvH_finish_nb S b)
    (by dsimp only [P0]; have h0 := size_clampIn1_le (a1g2RecvKindProgH S b); have h1 := a1g2RecvKindProgH_size_le S b; dsimp only [clampExprSize] at h0; omega)
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) (pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) rfl (by decide) (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide) (pbSer w 32 []) (by rw [pbSer_len]; decide) (sp_pbSer 32 [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbSer w 32 []) 3)

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhRecv
