/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrExactXCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Native Serializer & `exactX` Closure for `KeyInd.shcr` (`PqCanonKiShcrExactX`)

Untrusted proof module (`std3` axioms only). Establishes:
1. **`ShcrRespFit` & native serializer step bounds (`§1`):** proves `30 + (pbSer w 1568 π).time c ≤ 26_000_000`
   and `30 + (keyIndRSer w π).time r ≤ 110_000_000` across all 6 phases of `canonKiShcrHR2` using only
   `LeafAll ShcrCap` (from `PqCanonKiShcrResClose`) plus local query-answer caps on `rBundle` and
   `rInitUnfresh`, and proves that any `.inr` pause in `handlePre` occurs on online kind `0`.
2. **`kiPX` (`exactX`) & per-kind `tB` / `stepFuel` bounds (`§2–§3`):** proves closed `exactX` bounds for
   `init`, `chDone`, `resume`, `finish`, `handlePre`, and `handlePost` (and per-kind `35 * costAtS + exactX`
   body bounds matching `canonKeyIndHeadlineFuels S b n`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrExactXPhases

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindInitC)

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ramWireMax stepFuel)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B Comp Env Expr Iface Ops PB PTag Sig Ty Var
  bits bundleT drKeyT hdrT pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface sidT)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32 keyIndSpec primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame shcrWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrim castLegacySamp compRename embedCtx embedTy
  embedVar exprRename exprRename_eval finSidToNatExpr liftRen mapComp mapExpr mapKeyIndPrimTag
  mapOpExpr mapSamp mapSampCast mapSampH tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (accPayToNatE dispatchKeyIndQ finPairToNatE finTripleToNatE initFinishPreRoC initPayToNatE
   keyIndCoreFuels ren2 ren3 ren4 ren5 ren6 roAvlTy roListAtomicTy roShadowQueryC runAt2 runAt3 runAt4 runAt5 runAt6
   shcrActiveGenSpkLeg shcrCorruptLeg shcrExtractLeg shcrGenOpkLeg shcrInitPrin1KeyLeg
   shcrKindChDoneC shcrKindFinishC shcrKindStTy shcrLiftLegArmK shcrRegKeyLeg shcrResumePreRoC
   shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg shcrRoArmK shcrRoListAtomicE shcrSetRoRespC
   shcrTestLeg wkRen1 wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (coreAcceptPreRoCH initFinishPostRoCH shcrAccArmPostKH shcrAcceptPostRoCH shcrAcceptPreRoCH
   shcrInitArmPostKH shcrInitArmPreKH shcrInitiatePostRoCH shcrInitiatePreRoCH
   shcrKindHandlePostCH shcrKindHandlePreCH shcrKindResumeCH shcrResumePostRoCH tryPauseHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlHeightCap avlInsertAtPathC avlRebalanceStepE avlSearchB192C avlTy sampleDrKey96AtomicC
   samplePbytes32C)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_bind compOpsB_caseSum
  compOpsB_rename exprOpsB_rename)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra foldrX loopX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit (compOpsB_dispatch)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB exprOpsB)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.LeafAllWalk (EnvLeaf compLeaf exprLeaf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange PBT canonAuthPTagQuery
  canonAuthPrimC canonAuthPrimR2 mapQueryComp mapQueryRed2 tightWidths widenPBE widenSigDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (avlRebalanceStepE_noOp
  exprExtra_eq_zero_of_noOp exprExtra_exprRename loopX_le_mul nat_sSup_le_const)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim
  pqECNatReSamp_queryX_bits_le pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampIn2 clampPhase1 clampPhase3 needsClamp renClamp1 renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndSplitNums canonKiShcrHR2_costAtS_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (kiShcr_exactX_cd_eq_zero
  kiShcr_exactX_init_le kiShcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (ByteCap KiShcrWidthHyps LNLe
  ShcrCap ansLeaf_byteCap_prim ansLeaf_shcrCap
 
  gsupp_canonKiPrim_subset kiShcrNBase kiShcrNTop
  kiShcr_noDh_post kiShcr_noDh_pre kiShcr_noDh_res opLeaf_shcrCap opShcrCapB pbSer_time_le_any primPullA
  shcrCap_clampIn2 shcrCap_keyIndQ shcrKH_sc_handlePost
  shcrKH_sc_handlePre shcrKH_sc_resume shcrWidthCap smpLeaf_shcrCap wireEval_clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length
  keyIndGame_roQuery_len_le_wireMax pqEMF_opX_bv256ToPbytes32 pqEMF_opX_bytesEq_le
  pqEMF_opX_bytesLtOp_le pqEMF_opX_finVal_le_10k pqEMF_opX_pbytesCat pqEMF_opX_pbytesCons
  pqEMF_opX_pbytesDrop pqEMF_opX_pbytesEq_le pqEMF_opX_pbytesLen pqEMF_opX_pbytesLit_le
  pqEMF_opX_pbytesTakeK pqEMF_opX_pbytesToBytes pqEMF_opX_pbytesWiden pqEMF_opX_pu32Eq_le
  pqEMF_opX_pu32OfNat toQ_hkdfDerive96_encode_len_le toQ_isCanonical_encode_len_le
  toQ_kemDecaps_encode_len_le toQ_kemEncaps_encode_len_le toQ_kemKeyGen_encode_len_le
  toQ_pow8_encode_len_le toQ_sigPkGen_encode_len_le toQ_sigSign_encode_len_le
  toQ_sigVerify_encode_len_le toQ_x25519Base_encode_len_le toQ_x25519_encode_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd keyIndRSer
  keyIndRSer_bits keyIndRSer_time_le pbSer)

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit (AtomicWP ShcrRespFit atomicWP_bind atomicWP_let atomicWP_of_forall atomicWP_sound buildSecretsE_eval_len_le canonKiShcrHR2_fin_eq canonKiShcrHR2_post_eq canonKiShcrHR2_pre_eq canonKiShcrHR2_res_eq gsupp_runAt2_sub gsupp_runAt3_sub kiPrimA0 shcrInitiatePreRoCH_gsupp_bounds shcrResumePreRoC_gsupp_bounds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrExactXCore (KiPMem compLeaf_of_opShcrCapB compLeaf_of_shcrOpB compOpsB_mapComp_shcrOpB envLeaf_cons envLeaf_nil exprExtra_le_shcrExprW exprExtra_sitesNoOp exprOpsB_shcrRoListAtomicE_sc kiPSupp_subset kiPX kiPX_bind_le kiPX_bind_ret kiPX_caseOpt kiPX_caseSum kiPX_compRename kiPX_le_shcrCompW kiPX_mapComp_le kiPX_ret kiPX_roShadowQueryC_le kiPX_runAt2 kiPX_runAt3 kiPX_runAt4 kiPX_runAt5 kiPX_runAt6 kiPX_sample_eq legCompW legCompW_bindV_le legCompW_bundleP8C_zero_le legCompW_caseOptV_le legCompW_findHonestHC_le legCompW_initFinishPostRoCH_le legCompW_isGameOpkHC_le legCompW_isGameSpkHC_le legCompW_ite_le legCompW_letV_le legCompW_noOp legCompW_qPow8_le legCompW_recordRespHC_le legCompW_ret_noOp legCompW_sBytes32_le legCompW_sRandom64_le legExprW legExprW_eAny_le legExprW_eCaseOpt_le legExprW_eLet2_le legExprW_getDBytes_le legExprW_ite_le legExprW_noOp legExprW_pair_le legOpW legPTagW legacyQueriesInB legacyShcrOpB queriesInB queriesInB_mapComp_shcrPTagB queriesInB_rename queriesIn_authRange_of_shcrPTagB roShadowQueryC_gsupp_shcrCap shcrCompW shcrCompW_extractLeg_le shcrCompW_mapComp_le shcrExprW shcrOpB shcrOpW shcrPTagB shcrRoListAtomicE_exprExtra_zero toQ_prim_le_sigDdh)

section ExactXEngine

private theorem shcrCompW_resumePostRoCH_le (S : Setup) (K : ℕ) :
    shcrCompW (mapComp tlPrimKeyInd (shcrResumePostRoCH S K)) ≤ 190000000 + 620000000 * K := by
  refine (shcrCompW_mapComp_le _).trans ?_
  unfold shcrResumePostRoCH
  dsimp only
  iterate 6 (
    refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 190000000 + 620000000 * K)
      legExprW_noOp ?_ (by omega)
  )
  refine legCompW_bindV_le _ _ (B₁ := 190000000 + 620000000 * K) (B₂ := 0)
    (legCompW_initFinishPostRoCH_le S K _ _ _ _ _ _ _ _ _) ?_ (by omega)
  exact legCompW_letV_le _ _ (B₁ := 0) (B₂ := 0)
    legExprW_noOp legCompW_ret_noOp (by omega)

private theorem shcrCompW_initiatePostRoCH_le (S : Setup) (K : ℕ) :
    shcrCompW (mapComp tlPrimKeyInd (shcrInitiatePostRoCH S K)) ≤ 190000000 + 620000000 * K := by
  refine (shcrCompW_mapComp_le _).trans ?_
  unfold shcrInitiatePostRoCH
  dsimp only
  iterate 7 (
    refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 190000000 + 620000000 * K)
      legExprW_noOp ?_ (by omega)
  )
  exact legCompW_bindV_le _ _ (B₁ := 190000000 + 620000000 * K) (B₂ := 0)
    (legCompW_initFinishPostRoCH_le S K _ _ _ _ _ _ _ _ _)
    legCompW_ret_noOp (by omega)

private theorem legCompW_koskBundleOkHC_le (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (ikP8 : Var Γ₂ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (spkP8 : Var Γ₃ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (opkP8 : Var Γ₄ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₄ Δ] :
    legCompW (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.koskBundleOkHC
      (Δ := Δ) S K st ikP8 spkP8 opkP8) ≤ 185000000 * K := by
  have hp : shcrOpW (.pbytesEq 32 32) ≤ 260000 := by decide
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.koskBundleOkHC
  refine legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 123700000 * K)
    (legCompW_findHonestHC_le S K st _ legExprW_noOp) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 62400000 * K)
    (legCompW_isGameSpkHC_le S K st _ legExprW_noOp) ?_ (by omega)
  refine legCompW_letV_le _ _ (B₁ := 300000 * K) (B₂ := 62100000 * K)
    (legExprW_eAny_le K _ _ (B₀ := 0) (B₁ := 300000) legExprW_noOp
      (by show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 300000; omega) (by omega)) ?_ (by omega)
  refine legCompW_letV_le _ _ (B₁ := 300000 * K) (B₂ := 61800000 * K)
    (legExprW_eAny_le K _ _ (B₀ := 0) (B₁ := 300000) legExprW_noOp
      (by show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 300000; omega) (by omega)) ?_ (by omega)
  refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 61800000 * K)
    legExprW_noOp legCompW_ret_noOp ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 500000 * K)
    (legCompW_isGameOpkHC_le S K st _ legExprW_noOp) ?_ (by omega)
  exact legCompW_letV_le _ _ (B₁ := 300000 * K) (B₂ := 0)
    (legExprW_eAny_le K _ _ (B₀ := 0) (B₁ := 300000) legExprW_noOp
      (by show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 300000; omega) (by omega))
    legCompW_ret_noOp (by omega)

private theorem legCompW_qSigVerify_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT} (w : PNat)
    (pk : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (msg : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B w))
    (sig : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 64))
    {B : ℕ} (hpk : legExprW pk ≤ 0) (hmsg : legExprW msg ≤ 4500000) (hsig : legExprW sig ≤ 0)
    (hB : 219500000 ≤ B) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qSigVerify w (.pair pk (.pair msg sig))) ≤ B := by
  show (legExprW pk + (legExprW msg + legExprW sig)) + 215000000 ≤ B
  omega

private theorem legCompW_checkSigsHC_le (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (bu : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (ikP8 : Var Γ₃ (_root_.SignalPqxdh.LegacyCosted.B 32))
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₃ Δ] :
    legCompW (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.checkSigsHC
      (Δ := Δ) S K st bu ikP8) ≤ 460000000 + 62000000 * K := by
  have hc1 : shcrOpW (.pbytesCons _root_.SignalPqxdh.TAG_EC_DJB 32) ≤ 4500000 := by decide
  have hc2 : shcrOpW (.pbytesCons _root_.SignalPqxdh.TAG_KYBER_1024 1568) ≤ 4500000 := by decide
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.checkSigsHC
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.resolveSigPkHC
  refine legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 460000000) ?_ ?_ (by omega)
  · refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 61300000 * K) legExprW_noOp ?_ (by omega)
    exact legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 0)
      (legCompW_findHonestHC_le S K st _ legExprW_noOp)
      legCompW_ret_noOp (by omega)
  · refine legCompW_bindV_le _ _ (B₁ := 225000000) (B₂ := 235000000) ?_ ?_ (by omega)
    · refine legCompW_qSigVerify_le 33 _ _ _ legExprW_noOp ?_ legExprW_noOp (by omega)
      exact Nat.add_le_add legExprW_noOp hc1
    · refine legCompW_bindV_le _ _ (B₁ := 225000000) (B₂ := 0) ?_ legCompW_ret_noOp (by omega)
      refine legCompW_qSigVerify_le 1569 _ _ _ legExprW_noOp ?_ legExprW_noOp (by omega)
      exact Nat.add_le_add legExprW_noOp hc2

private theorem legExprW_initGuardE_le (opk : Bool) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initGuardE opk
      (.var (.succ .zero) :
        Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps
          [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
           _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy] _)) ≤ 2000000 := by
  cases opk <;> decide

private theorem legCompW_preCheckHC_le (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (sid : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.sidT)
    (u : Var Γ₃ .nat)
    (bu : Var Γ₄ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (ikP8 : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (spkP8 : Var Γ₆ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (opkP8 : Var Γ₇ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₄ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₅ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₆ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₇ Δ] :
    legCompW (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.preCheckHC
      (Δ := Δ) S K st sid u bu ikP8 spkP8 opkP8) ≤ 185000000 * K := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.preCheckHC
  refine legCompW_ite_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 185000000 * K)
    legExprW_noOp legCompW_ret_noOp ?_ (by omega)
  refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 185000000 * K)
    legExprW_noOp legCompW_ret_noOp ?_ (by omega)
  exact legCompW_bindV_le _ _ (B₁ := 185000000 * K) (B₂ := 0)
    (legCompW_koskBundleOkHC_le S K st ikP8 spkP8 opkP8)
    legCompW_ret_noOp (by omega)

private theorem shcrCompW_tryPauseHC_le (S : Setup) (K : ℕ) (opk : Bool) :
    shcrCompW (mapComp tlPrimKeyInd (tryPauseHC S K opk
      (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
      (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
             _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero)) ≤
      650000000 + 250000000 * K := by
  refine (shcrCompW_mapComp_le _).trans ?_
  have hg := legExprW_initGuardE_le opk
  unfold tryPauseHC
  refine legCompW_ite_le _ _ _ (B₀ := 2000000) (B₁ := 0) (B₂ := 645000000 + 250000000 * K)
    hg legCompW_ret_noOp ?_ (by omega)
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 645000000 + 250000000 * K) legExprW_noOp ?_ (by omega)
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 645000000 + 250000000 * K)
    (by cases opk <;> exact legExprW_noOp) ?_ (by omega)
  iterate 2 (
    refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 645000000 + 250000000 * K)
      legExprW_noOp ?_ (by omega)
  )
  refine legCompW_bindV_le _ _ (B₁ := 185000000) (B₂ := 460000000 + 250000000 * K)
    (legCompW_bundleP8C_zero_le _ legExprW_noOp) ?_ (by omega)
  iterate 3 (
    refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 460000000 + 250000000 * K)
      legExprW_noOp ?_ (by omega)
  )
  refine legCompW_bindV_le _ _ (B₁ := 185000000 * K) (B₂ := 460000000 + 62000000 * K)
    (legCompW_preCheckHC_le S K _ _ _ _ _ _ _) ?_ (by omega)
  refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 460000000 + 62000000 * K)
    legExprW_noOp legCompW_ret_noOp ?_ (by omega)
  exact legCompW_bindV_le _ _ (B₁ := 460000000 + 62000000 * K) (B₂ := 0)
    (legCompW_checkSigsHC_le S K _ _ _)
    legCompW_ret_noOp (by omega)

private theorem legExprW_buildSecretsE_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (dh1 dh2 dh3 : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (dh4? : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (ss : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    {B₅ : ℕ}
    (h1 : legExprW dh1 ≤ 0) (h2 : legExprW dh2 ≤ 0) (h3 : legExprW dh3 ≤ 0)
    (h4 : legExprW dh4? ≤ 0) (h5 : legExprW ss ≤ B₅) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.buildSecretsE dh1 dh2 dh3 dh4? ss) ≤
      92000000 + B₅ := by
  have hlF : shcrOpW (.pbytesLit 32 _root_.SignalPqxdh.F_X25519) ≤ 100000 := by decide
  have hc32 : shcrOpW (.pbytesCat 32 32) ≤ 9000000 := by decide
  have hc64 : shcrOpW (.pbytesCat 64 32) ≤ 14000000 := by decide
  have hc96 : shcrOpW (.pbytesCat 96 32) ≤ 18000000 := by decide
  have hc128 : shcrOpW (.pbytesCat 128 32) ≤ 23000000 := by decide
  have hc160 : shcrOpW (.pbytesCat 160 32) ≤ 27000000 := by decide
  have hw160 : shcrOpW (.pbytesWiden 160 32) ≤ 20000 := by decide
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.buildSecretsE
  refine legExprW_eLet2_le _ _ _ (B₁ := B₅) (B₂ := 0) (B₃ := 92000000)
    (by show legExprW dh1 + (legExprW dh2 + (legExprW dh3 + legExprW ss)) ≤ B₅; omega)
    h4 ?_ (by omega)
  refine legExprW_eCaseOpt_le _ _ _ (B₀ := 0) (B₁ := 92000000) (B₂ := 92000000)
    legExprW_noOp ?_ ?_ (by omega)
  · show ((((((0 + shcrOpW (.pbytesLit 32 _root_.SignalPqxdh.F_X25519)) + 0) +
      shcrOpW (.pbytesCat 32 32)) + 0) + shcrOpW (.pbytesCat 64 32)) + 0 +
      shcrOpW (.pbytesCat 96 32) + 0 + shcrOpW (.pbytesCat 128 32)) +
      shcrOpW (.pbytesWiden 160 32) ≤ 92000000
    omega
  · show (((((((0 + shcrOpW (.pbytesLit 32 _root_.SignalPqxdh.F_X25519)) + 0) +
      shcrOpW (.pbytesCat 32 32)) + 0) + shcrOpW (.pbytesCat 64 32)) + 0 +
      shcrOpW (.pbytesCat 96 32)) + 0 + shcrOpW (.pbytesCat 128 32)) + 0 +
      shcrOpW (.pbytesCat 160 32) ≤ 92000000
    omega

private theorem legCompW_initFinishPreRoC_le
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (bu : Var Γ₁ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (uE : Var Γ₂ (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy))
    (ekSk : Var Γ₃ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (sc : Var Γ₄ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                        (_root_.SignalPqxdh.LegacyCosted.B 1568)))
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₄ Δ] :
    legCompW (initFinishPreRoC (Δ := Δ) bu uE ekSk sc) ≤ 602000000 := by
  unfold initFinishPreRoC
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 541000000)
    (by show 0 + 61000000 ≤ 61000000; omega) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 429000000)
    (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 317000000)
    (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 205000000)
    (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112100000) (B₂ := 92000000) ?_ ?_ (by omega)
  · refine (Nat.add_le_add_right
      (Nat.add_le_add_left (legExprW_getDBytes_le _ legExprW_noOp) 0) 112000000).trans (by omega)
  · refine (Nat.add_le_add_right (legExprW_buildSecretsE_le _ _ _ _ _
      (B₅ := 0) legExprW_noOp legExprW_noOp legExprW_noOp
      legExprW_noOp legExprW_noOp) 0).trans (by omega)

private theorem shcrCompW_initiatePreRoCH_le (S : Setup) (K : ℕ) (opk : Bool) :
    shcrCompW (mapComp tlPrimKeyInd (shcrInitiatePreRoCH S K opk)) ≤
      1370000000 + 250000000 * K := by
  refine (shcrCompW_mapComp_le _).trans ?_
  have hg := legExprW_initGuardE_le opk
  unfold shcrInitiatePreRoCH
  dsimp only
  refine legCompW_ite_le _ _ _ (B₀ := 2000000) (B₁ := 0) (B₂ := 1365000000 + 250000000 * K)
    hg legCompW_ret_noOp ?_ (by omega)
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 1365000000 + 250000000 * K) legExprW_noOp ?_ (by omega)
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 1365000000 + 250000000 * K)
    (by cases opk <;> exact legExprW_noOp) ?_ (by omega)
  iterate 2 (
    refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 1365000000 + 250000000 * K)
      legExprW_noOp ?_ (by omega)
  )
  refine legCompW_bindV_le _ _ (B₁ := 185000000) (B₂ := 1180000000 + 250000000 * K)
    (legCompW_bundleP8C_zero_le _ legExprW_noOp) ?_ (by omega)
  iterate 3 (
    refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 1180000000 + 250000000 * K)
      legExprW_noOp ?_ (by omega)
  )
  refine legCompW_bindV_le _ _ (B₁ := 185000000 * K) (B₂ := 1180000000 + 62000000 * K)
    (legCompW_preCheckHC_le S K _ _ _ _ _ _ _) ?_ (by omega)
  refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 1180000000 + 62000000 * K)
    legExprW_noOp legCompW_ret_noOp ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 11000) (B₂ := 1179900000 + 62000000 * K)
    legCompW_sBytes32_le ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 11000) (B₂ := 1179800000 + 62000000 * K)
    legCompW_sBytes32_le ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 460000000 + 62000000 * K) (B₂ := 715000000)
    (legCompW_checkSigsHC_le S K _ _ _) ?_ (by omega)
  refine legCompW_ite_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 715000000)
    legExprW_noOp legCompW_ret_noOp ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 602000000)
    (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
  refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 602000000)
    legExprW_noOp legCompW_ret_noOp ?_ (by omega)
  exact legCompW_bindV_le _ _ (B₁ := 602000000) (B₂ := 0)
    (legCompW_initFinishPreRoC_le _ _ _ _) legCompW_ret_noOp (by omega)

private theorem kiPX_sBytes32_le {w : ℕ} (hw0 : 0 < w)
    {Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env (embedCtx Δ)) :
    kiPX w hw0 (mapComp tlPrimKeyInd
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBytes32 :
        Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
          _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ _)) ρ ≤ 1442 ∧
    ∀ ekSk, KiPMem w hw0 (mapComp tlPrimKeyInd
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBytes32 :
        Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
          _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ _)) ρ ekSk →
      ekSk.length = 32 := by
  have hdef : mapComp tlPrimKeyInd
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBytes32 :
        Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
          _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ _) =
      .bind (Comp.sample (I := pqPrimIface) (_root_.ReductionDsl.UniformSamplerTag.base .bv256) .unit)
        (.ret (aop .bv256ToPbytes32 .v0)) := rfl
  rw [hdef]
  refine ⟨?_, ?_⟩
  · refine (kiPX_bind_le hw0 _ _ ρ (B₁ := 6) (B₂ := 1436) ?_ ?_).trans (by decide)
    · rw [kiPX_sample_eq]; simp [exprExtra]
    · intro _ _; simp [kiPX_ret, aop, exprExtra, Expr.v0, pqEMF_opX_bv256ToPbytes32]
  · intro ekSk hek
    have hek0 := kiPSupp_subset hw0
      (.bind (Comp.sample (I := pqPrimIface) (_root_.ReductionDsl.UniformSamplerTag.base .bv256) .unit)
        (.ret (aop .bv256ToPbytes32 .v0)))
      (queriesIn_authRange_of_shcrPTagB _ rfl) ρ hek
    obtain ⟨bv, _, hret⟩ := mem_gsupp_bind hek0
    have hev := mem_gsupp_pure hret
    subst hev
    change (ReductionDsl.AtomicPureOp.eval 0 Empty .bv256ToPbytes32 bv).length = 32
    dsimp only [ReductionDsl.AtomicPureOp.eval]
    simp [_root_.SignalPqxdh.word256ToBytes]

set_option linter.unusedSimpArgs false in
/-- Tight `kiPX` bound (`≤ 395,000,000`) on `shcrResumePreRoC` exploiting `ekSk.length = 32`
on `sBytes32` (`word256ToBytes`), saving `205M` across `1` `x25519Base` and `3` `x25519` queries. -/
private theorem kiPX_resumePreRoC_tight_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    {ρ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
              .prod (PB 32) (PB 1568)]}
    (hρ : EnvLeaf ShcrCap ρ) :
    kiPX w hw0 (mapComp tlPrimKeyInd shcrResumePreRoC) ρ ≤ 395000000 := by
  have hcap : keyIndAnsCap = 131072 := by unfold keyIndAnsCap; rfl
  have hbase : ∀ (g : AuthPTag) (v : (pqAuthPrimIface.dom g).denote),
      (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX g v ≤
        49 * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g v)).length + 8927394 := by
    intro g v
    unfold pqECNatAuthPrim
    exact (pqECNatReSamp_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl
      (Computational.Proofs.WordRAM.Native.PqQuerySer.pqAuthPrimQuerySer hw0) keyIndAnsCap g v).trans
      (by rw [hcap]; omega)
  let pv := ρ.get (.succ .zero)
  have hpv : LeafAll ShcrCap (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) pv :=
    LeafAllWalk.envLeaf_get ShcrCap ρ (.succ .zero) hρ
  have hbu : LeafAll ShcrCap (embedTy _root_.SignalPqxdh.LegacyCosted.bundleT) pv.2.1 := hpv.2.1
  have huE : LeafAll ShcrCap (embedTy (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy)) pv.2.2 := hpv.2.2
  have hs32 := kiPX_sBytes32_le hw0
    (Δ := _ :: _ :: [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
                     _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
                     .prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                           (_root_.SignalPqxdh.LegacyCosted.B 1568)])
    (.cons pv.2.2 (.cons pv.2.1 ρ))
  unfold shcrResumePreRoC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk]
  dsimp only [mapComp]; rw [kiPX_bind_ret]; dsimp only [mapExpr, exprExtra, Expr.eval, Env.get]; rw [Nat.zero_add]
  rw [kiPX_bind_ret]; dsimp only [mapExpr, exprExtra, Expr.eval, Env.get]; rw [Nat.zero_add]
  refine (kiPX_bind_le hw0 _ _ _ (B₁ := 1442) (B₂ := 393000000) hs32.1 fun ekSk hek => ?_).trans (by omega)
  have hekLen : ekSk.length = 32 := hs32.2 ekSk hek
  have hekSc : LeafAll ShcrCap (PB 32) ekSk := by show ekSk.length ≤ 116508; omega
  have hρ3 := envLeaf_cons hekSc (envLeaf_cons huE (envLeaf_cons hbu hρ))
  refine (kiPX_bind_le hw0 _ _ _ (B₁ := 393000000) (B₂ := 0) ?_ fun _ _ => ?_).trans (by omega)
  · unfold initFinishPreRoC
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk, mapComp]
    refine (kiPX_bind_le hw0 _ _ _ (B₁ := 9000000) (B₂ := 384000000) ?_ fun ekPk hekPk => ?_).trans (by omega)
    · have hq := hbase (.inl .x25519Base) ekSk
      have ht := (toQ_prim_le_sigDdh .x25519Base ekSk).trans (toQ_x25519Base_encode_len_le ekSk)
      show 0 + (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .x25519Base) ekSk ≤ 9000000
      omega
    · have hekPkSc : LeafAll ShcrCap (PB 32) ekPk :=
        compLeaf_of_opShcrCapB hw0 _ rfl rfl hρ3 ekPk hekPk
      have hρ4 := envLeaf_cons hekPkSc hρ3
      refine (kiPX_bind_le hw0 _ _ _ (B₁ := 112000000) (B₂ := 272000000) ?_ fun dh1 hdh1 => ?_).trans (by omega)
      · exact (kiPX_le_shcrCompW hw64 hw192 hw0 _ rfl rfl hρ4).trans (by decide)
      · have hdh1Sc : LeafAll ShcrCap (PB 32) dh1 :=
          compLeaf_of_opShcrCapB hw0 _ rfl rfl hρ4 dh1 hdh1
        have hρ5 := envLeaf_cons hdh1Sc hρ4
        refine (kiPX_bind_le hw0 _ _ _ (B₁ := 61000000) (B₂ := 211000000) ?_ fun dh2 hdh2 => ?_).trans (by omega)
        · have hq := hbase (.inl .x25519) (ekSk, pv.2.1.1)
          have ht := (toQ_prim_le_sigDdh .x25519 (ekSk, pv.2.1.1)).trans
            (toQ_x25519_encode_len_le ekSk pv.2.1.1)
          have hbIk : pv.2.1.1.length ≤ 116508 := hbu.1
          show (0 + 0) + (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .x25519) (ekSk, pv.2.1.1) ≤ 61000000
          omega
        · have hdh2Sc : LeafAll ShcrCap (PB 32) dh2 :=
            compLeaf_of_opShcrCapB hw0 _ rfl rfl hρ5 dh2 hdh2
          have hρ6 := envLeaf_cons hdh2Sc hρ5
          refine (kiPX_bind_le hw0 _ _ _ (B₁ := 61000000) (B₂ := 150000000) ?_ fun dh3 hdh3 => ?_).trans (by omega)
          · have hq := hbase (.inl .x25519) (ekSk, pv.2.1.2.2.1)
            have ht := (toQ_prim_le_sigDdh .x25519 (ekSk, pv.2.1.2.2.1)).trans
              (toQ_x25519_encode_len_le ekSk pv.2.1.2.2.1)
            have hbSpk : pv.2.1.2.2.1.length ≤ 116508 := hbu.2.2.1
            show (0 + 0) + (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .x25519) (ekSk, pv.2.1.2.2.1) ≤ 61000000
            omega
          · have hdh3Sc : LeafAll ShcrCap (PB 32) dh3 :=
              compLeaf_of_opShcrCapB hw0 _ rfl rfl hρ6 dh3 hdh3
            let Ctx7 : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT :=
              [_root_.SignalPqxdh.LegacyCosted.B 32,
               _root_.SignalPqxdh.LegacyCosted.B 32,
               _root_.SignalPqxdh.LegacyCosted.B 32,
               _root_.SignalPqxdh.LegacyCosted.B 32,
               _root_.SignalPqxdh.LegacyCosted.B 32,
               .prod .nat _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy,
               _root_.SignalPqxdh.LegacyCosted.bundleT,
               _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
               _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
               .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 1568)]
            let ρ7_env : Env (embedCtx Ctx7) :=
              .cons dh3 (.cons dh2 (.cons dh1 (.cons ekPk (.cons ekSk (.cons pv.2.2 (.cons pv.2.1 ρ))))))
            have hρ7 : EnvLeaf ShcrCap ρ7_env := envLeaf_cons hdh3Sc hρ6
            refine (kiPX_bind_le hw0 _ _ _ (B₁ := 61100000) (B₂ := 88900000) ?_ fun dh4r hdh4r => ?_).trans (by omega)
            · let e4 : Expr pqAtomicOps (embedCtx Ctx7) (.prod (PB 32) (PB 32)) :=
                mapExpr (Γ := Ctx7) (.pair (.var (.succ (.succ (.succ (.succ .zero)))))
                  (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.getDBytes
                    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.optSnd
                      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.buOpkB
                        (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
              obtain ⟨hx4, hl4⟩ := exprExtra_le_shcrExprW hw64 e4 rfl (ρ := ρ7_env) hρ7
              have hw4 : shcrExprW e4 ≤ 100000 := by decide
              have hev1 : (e4.eval ρ7_env).1 = ekSk := rfl
              have hl4_2 : (e4.eval ρ7_env).2.length ≤ 116508 := hl4.2
              have hq := hbase (.inl .x25519) (e4.eval ρ7_env)
              have ht := (toQ_prim_le_sigDdh .x25519 (e4.eval ρ7_env)).trans
                (toQ_x25519_encode_len_le (e4.eval ρ7_env).1 (e4.eval ρ7_env).2)
              rw [hev1] at ht
              show exprExtra (pqEMF w) e4 ρ7_env + (pqECNatAuthPrim w hw0 keyIndAnsCap).queryX (.inl .x25519) (e4.eval ρ7_env) ≤ 61100000
              omega
            · have hdh4Sc : LeafAll ShcrCap (PB 32) dh4r :=
                compLeaf_of_opShcrCapB hw0 _ rfl rfl hρ7 dh4r hdh4r
              exact (kiPX_le_shcrCompW hw64 hw192 hw0 _ rfl rfl (envLeaf_cons hdh4Sc hρ7)).trans
                (by decide)
  · simp [kiPX_ret, mapExpr, exprExtra]

private theorem coreAcceptPreRoCH_gsupp_len (S : Setup) (K : ℕ) (opk : Bool)
    (ρ : Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
              embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    {mid} (hmid : some mid ∈ gsupp pqPrimIface kiPrimA0
      (wireEval (mapComp tlPrimKeyInd (shcrAcceptPreRoCH S K opk)) ρ)) :
    mid.1.length ≤ 72847 := by
  have hwp : AtomicWP (mapComp tlPrimKeyInd (shcrAcceptPreRoCH S K opk)) ρ
      (fun o => match o with | none => True | some m => m.1.length ≤ 72847) := by
    unfold shcrAcceptPreRoCH coreAcceptPreRoCH
    cases opk <;> (
      dsimp only [Bool.false_eq_true, ↓reduceIte,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV, mapComp]
      refine atomicWP_let _ _ _ ⟨fun _ => trivial, fun _ => ⟨fun _ => trivial, fun _ =>
        atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun _ _ =>
        atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun _ _ =>
        ⟨fun _ => trivial, fun _ => ⟨fun _ => trivial, fun _ _ =>
        ⟨fun _ => trivial, fun _ _ => ?_⟩⟩⟩⟩⟩)
    on_goal 2 => refine ⟨fun _ => trivial, fun _ _ => ⟨fun _ => trivial, fun _ => ?_⟩⟩
    all_goals
      refine atomicWP_let _ _ _ (atomicWP_bind _ _ _ (atomicWP_of_forall _ _ fun _ => trivial) fun _ _ =>
        ⟨fun _ => trivial, fun _ _ =>
        atomicWP_bind _ _ _ (fun _ hy => hy) fun _ lss0 =>
        ⟨fun _ => trivial, fun ss hss => ?_⟩⟩)
      subst hss
      have lss : ss.length ≤ 14563 := lss0
      refine atomicWP_bind _ _ _ (fun _ hy => hy) fun dh1 (l1 : dh1.length ≤ 14563) =>
        atomicWP_bind _ _ _ (fun _ hy => hy) fun dh2 (l2 : dh2.length ≤ 14563) =>
        atomicWP_bind _ _ _ (fun _ hy => hy) fun dh3 (l3 : dh3.length ≤ 14563) => ?_
    · dsimp only [AtomicWP, mapExpr, Expr.eval]
      refine le_trans (buildSecretsE_eval_len_le _ _ _ _ _ _ l1 l2 l3 trivial) ?_
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk, mapExpr, embedVar, Expr.eval, Env.get]; omega
    · refine atomicWP_bind _ _ _ (fun _ hy => hy) fun dh4 (l4 : dh4.length ≤ 14563) => ?_
      dsimp only [AtomicWP, mapExpr, Expr.eval]
      refine le_trans (buildSecretsE_eval_len_le _ _ _ _ _ _ l1 l2 l3 l4) ?_
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk, mapExpr, embedVar, Expr.eval, Env.get]; omega
  exact atomicWP_sound _ ρ _ hwp (some mid) hmid

private theorem legCompW_koskSenderOkHC_le (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (ikP8 : Var Γ₂ (_root_.SignalPqxdh.LegacyCosted.B 32))
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ] :
    legCompW (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.koskSenderOkHC
      (Δ := Δ) S K st ikP8) ≤ 62000000 * K := by
  have hp : shcrOpW (.pbytesEq 32 32) ≤ 260000 := by decide
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.koskSenderOkHC
  refine legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 500000 * K)
    (legCompW_findHonestHC_le S K st _ (by exact legExprW_noOp)) ?_ (by omega)
  refine legExprW_ite_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 300000 * K)
    (by exact legExprW_noOp) (by exact legExprW_noOp) ?_ (by omega)
  exact legExprW_eAny_le K _ _ (B₀ := 0) (B₁ := 300000) (by exact legExprW_noOp)
    (by show (0 + 0) + shcrOpW (.pbytesEq 32 32) ≤ 300000; omega)
    (by omega)

private theorem legExprW_guardE
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {τ : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (c : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ .bool)
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.opt τ)) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.guardE c e) =
      legExprW c + legExprW e := by
  show legExprW c + max (legExprW e) 0 = _
  rw [Nat.max_zero]

private theorem legExprW_guardE_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    {τ : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (c : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ .bool)
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.opt τ))
    {B₁ B₂ B : ℕ} (hc : legExprW c ≤ B₁) (he : legExprW e ≤ B₂) (hB : B₁ + B₂ ≤ B) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.guardE c e) ≤ B := by
  rw [legExprW_guardE]; omega

private theorem legExprW_nonZero32_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (hb : legExprW b ≤ 0) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.nonZero32 b) ≤ 400000 := by
  have hl : shcrOpW (.pbytesLit 32 (List.replicate 32 0)) ≤ 100000 := by decide
  have hp : shcrOpW (.pbytesEq 32 32) ≤ 260000 := by decide
  show (legExprW b + (0 + shcrOpW (.pbytesLit 32 (List.replicate 32 0)))) +
    shcrOpW (.pbytesEq 32 32) ≤ 400000
  omega

private theorem legExprW_dhOptNZ_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (d : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (hd : legExprW d ≤ 0) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.dhOptNZ d) ≤ 400000 :=
  legExprW_eCaseOpt_le d _ _ (B₀ := 0) (B₁ := 0) (B₂ := 400000)
    hd legExprW_noOp (legExprW_nonZero32_le _ legExprW_noOp) (by omega)

private theorem legCompW_acceptKeysC_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (inp : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accInpTy)
    (hinp : legExprW inp ≤ 0) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.acceptKeysC inp) ≤ 1050000000 := by
  have hlen32 : shcrOpW (.pbytesLen 32) ≤ 20000 := by decide
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.acceptKeysC
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 1050000000) hinp ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 989000000)
    (by show 0 + 61000000 ≤ 61000000; omega) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 877000000)
    (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 765000000)
    (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 653000000)
    (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112100000) (B₂ := 540900000)
    (by exact (Nat.add_le_add_right
          (Nat.add_le_add_right (legExprW_getDBytes_le _ legExprW_noOp) 0) 112000000).trans
          (by omega)) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 428900000)
    (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 428900000)
    legExprW_noOp ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 410100000) (B₂ := 18800000) ?_ ?_ (by omega)
  · exact (Nat.add_le_add_right (legExprW_buildSecretsE_le _ _ _ _ _
      (B₅ := 100000) legExprW_noOp legExprW_noOp legExprW_noOp legExprW_noOp
      (legExprW_getDBytes_le _ legExprW_noOp)) 318000000).trans (by omega)
  · refine legExprW_guardE_le _ _ (B₁ := 0) (B₂ := 18800000) legExprW_noOp ?_ (by omega)
    refine legExprW_guardE_le _ _ (B₁ := 0) (B₂ := 18800000) legExprW_noOp ?_ (by omega)
    refine legExprW_guardE_le _ _ (B₁ := 20000) (B₂ := 18780000)
      (by show (0 + shcrOpW (.pbytesLen 32)) + 0 ≤ 20000; omega) ?_ (by omega)
    refine legExprW_guardE_le _ _ (B₁ := 20000) (B₂ := 18760000)
      (by show (0 + shcrOpW (.pbytesLen 32)) + 0 ≤ 20000; omega) ?_ (by omega)
    refine legExprW_guardE_le _ _ (B₁ := 0) (B₂ := 18760000) legExprW_noOp ?_ (by omega)
    refine legExprW_guardE_le _ _ (B₁ := 400000) (B₂ := 18360000)
      (legExprW_nonZero32_le _ legExprW_noOp) ?_ (by omega)
    refine legExprW_guardE_le _ _ (B₁ := 400000) (B₂ := 17960000)
      (legExprW_nonZero32_le _ legExprW_noOp) ?_ (by omega)
    refine legExprW_guardE_le _ _ (B₁ := 400000) (B₂ := 17560000)
      (legExprW_nonZero32_le _ legExprW_noOp) ?_ (by omega)
    refine legExprW_eCaseOpt_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 400000)
      legExprW_noOp legExprW_noOp ?_ (by omega)
    refine legExprW_guardE_le _ _ (B₁ := 400000) (B₂ := 0)
      (legExprW_dhOptNZ_le _ legExprW_noOp) ?_ (by omega)
    exact legExprW_eCaseOpt_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 0)
      legExprW_noOp legExprW_noOp legExprW_noOp (by omega)

private theorem legExprW_kyberCheckE_le (K : ℕ)
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (used : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ
      (.list (.prod .nat (.prod _root_.SignalPqxdh.LegacyCosted.U32
        (.prod _root_.SignalPqxdh.LegacyCosted.U32 (_root_.SignalPqxdh.LegacyCosted.B 32))))))
    (entry : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ
      (.prod .nat (.prod _root_.SignalPqxdh.LegacyCosted.U32
        (.prod _root_.SignalPqxdh.LegacyCosted.U32 (_root_.SignalPqxdh.LegacyCosted.B 32)))))
    (h1 : legExprW used ≤ 0) (h2 : legExprW entry ≤ 0) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.kyberCheckE K used entry) ≤ 300000 * K := by
  have hp : shcrOpW (.pbytesEq 32 32) ≤ 260000 := by decide
  have hu : shcrOpW .pu32Eq ≤ 10000 := by decide
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.kyberCheckE
  refine legExprW_eLet2_le used entry _ (B₁ := 0) (B₂ := 0) (B₃ := 300000 * K) h1 h2 ?_ (by omega)
  refine legExprW_ite_le _ _ _ (B₀ := 300000 * K) (B₁ := 0) (B₂ := 0) ?_
    legExprW_noOp legExprW_noOp (by omega)
  exact legExprW_eAny_le K _ _ (B₀ := 0) (B₁ := 300000) legExprW_noOp
    (by show (0 + 0) + (((0 + 0) + shcrOpW .pu32Eq) +
          (((0 + 0) + shcrOpW .pu32Eq) + ((0 + 0) + shcrOpW (.pbytesEq 32 32)))) ≤ 300000
        omega)
    (by omega)

private theorem shcrCompW_acceptPreRoCH_le (S : Setup) (K : ℕ) (opk : Bool) :
    shcrCompW (mapComp tlPrimKeyInd (shcrAcceptPreRoCH S K opk)) ≤
      1770000000 + 63000000 * K := by
  refine (shcrCompW_mapComp_le _).trans ?_
  unfold shcrAcceptPreRoCH coreAcceptPreRoCH; dsimp only
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 1770000000 + 63000000 * K) legExprW_noOp ?_ (by omega)
  cases opk <;> (
    refine legCompW_ite_le _ _ _ (B₀ := 1000000) (B₁ := 0) (B₂ := 1769000000 + 63000000 * K) (by decide) legCompW_ret_noOp ?_ (by omega)
    refine legCompW_ite_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 1769000000 + 63000000 * K) legExprW_noOp legCompW_ret_noOp ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 1708000000 + 63000000 * K) (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 62000000 * K) (B₂ := 1708000000 + 1000000 * K) (legCompW_koskSenderOkHC_le S K _ _) ?_ (by omega)
    refine legCompW_ite_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 1708000000 + 1000000 * K) legExprW_noOp legCompW_ret_noOp ?_ (by omega)
    refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 1708000000 + 1000000 * K) legExprW_noOp legCompW_ret_noOp ?_ (by omega)
    refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 1708000000 + 1000000 * K) legExprW_noOp legCompW_ret_noOp ?_ (by omega))
  on_goal 2 =>
    refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 1708000000 + 1000000 * K) legExprW_noOp legCompW_ret_noOp ?_ (by omega)
    refine legCompW_ite_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 1708000000 + 1000000 * K) legExprW_noOp legCompW_ret_noOp ?_ (by omega)
  all_goals
    refine legCompW_letV_le _ _ (B₁ := 300000 * K) (B₂ := 1708000000) (legExprW_kyberCheckE_le K _ _ legExprW_noOp legExprW_noOp) ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 1050000000) (B₂ := 658000000) (legCompW_acceptKeysC_le _ legExprW_noOp) ?_ (by omega)
    refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 658000000) legExprW_noOp legCompW_ret_noOp ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 546000000) (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
    refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 546000000) legExprW_noOp legCompW_ret_noOp ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 434000000) (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 322000000) (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 210000000) (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
  on_goal 2 =>
    refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 98000000) (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
  all_goals
    exact legExprW_pair_le _ _ (B₁ := 92000000) (B₂ := 0)
      (legExprW_buildSecretsE_le _ _ _ _ _ (B₅ := 0) legExprW_noOp legExprW_noOp legExprW_noOp legExprW_noOp legExprW_noOp)
      legExprW_noOp (by omega)

private theorem shcrCompW_acceptPostRoCH_le (S : Setup) (K : ℕ) (opk : Bool) :
    shcrCompW (mapComp tlPrimKeyInd (shcrAcceptPostRoCH S K opk)) ≤
      175000000 + 432000000 * K := by
  refine (shcrCompW_mapComp_le _).trans ?_
  unfold shcrAcceptPostRoCH
  dsimp only
  iterate 5 (
    refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 175000000 + 432000000 * K)
      legExprW_noOp ?_ (by omega)
  )
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 114000000 + 432000000 * K)
    (legCompW_qPow8_le _ legExprW_noOp le_rfl) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 114000000 + 370700000 * K)
    (legCompW_findHonestHC_le S K _ _ legExprW_noOp) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 308000000 * K + 40000) (B₂ := 113900000 + 62000000 * K)
    (legCompW_recordRespHC_le S K _ (by cases opk <;> exact legExprW_noOp)) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61300000 * K) (B₂ := 113900000)
    (legCompW_findHonestHC_le S K _ _ legExprW_noOp) ?_ (by omega)
  refine legCompW_letV_le _ _ (B₁ := 0) (B₂ := 113900000)
    legExprW_noOp ?_ (by omega)
  refine legCompW_ite_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 113900000)
    legExprW_noOp legCompW_ret_noOp ?_ (by omega)
  refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 113900000)
    legExprW_noOp legCompW_ret_noOp ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 0)
    (by show (0 + 0) + 112000000 ≤ 112000000; omega) ?_ (by omega)
  exact legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 0)
    legExprW_noOp legCompW_ret_noOp legCompW_ret_noOp (by omega)

private theorem legCompW_onBase_le
    {Γ₁ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (s : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    (br : Var (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy :: Δ)
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy →
          Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
            _root_.SignalPqxdh.LegacyCosted.pqPrimIface
            (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy :: Δ)
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.RS)
    {B : ℕ} (hbr : legCompW (br .zero) ≤ B) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase s br) ≤ B := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase
  refine legCompW_bindV_le _ _ (B₁ := B) (B₂ := 0) ?_ (by exact legCompW_ret_noOp) (by omega)
  exact legCompW_letV_le _ _ (B₁ := 0) (B₂ := B) (by exact legExprW_noOp) hbr (by omega)

private theorem legExprW_encEC_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (pk : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (hpk : legExprW pk ≤ 0) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.encEC pk) ≤ 4500000 :=
  Nat.add_le_add hpk (by decide : shcrOpW (.pbytesCons _root_.SignalPqxdh.TAG_EC_DJB 32) ≤ 4500000)

private theorem legExprW_encKEM_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (pk : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 1568))
    (hpk : legExprW pk ≤ 0) :
    legExprW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.encKEM pk) ≤ 4500000 :=
  Nat.add_le_add hpk (by decide : shcrOpW (.pbytesCons _root_.SignalPqxdh.TAG_KYBER_1024 1568) ≤ 4500000)

private theorem legCompW_qSigSign_le
    {Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT} (w : PNat)
    (sk : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (msg : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B w))
    (r : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 64))
    {B : ℕ} (hsk : legExprW sk ≤ 0) (hmsg : legExprW msg ≤ 4500000) (hr : legExprW r ≤ 0)
    (hB : 219500000 ≤ B) :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qSigSign w (.pair sk (.pair msg r))) ≤ B := by
  show (legExprW sk + (legExprW msg + legExprW r)) + 215000000 ≤ B
  omega

private theorem legCompW_genSpkB_le (K : ℕ)
    {Γ₁ Γ₂ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (x : Var Γ₂ (.prod .nat .nat))
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ₂ Δ] :
    legCompW (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.genSpkB (Δ := Δ) K st x) ≤ 715000000 := by
  have hu : shcrOpW .pu32OfNat ≤ 10000 := by decide
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.genSpkB
  refine legCompW_ite_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 715000000)
    (by exact legExprW_noOp) (by exact legCompW_ret_noOp) ?_ (by omega)
  refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 715000000)
    (by exact legExprW_noOp) (by exact legCompW_ret_noOp) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 11000) (B₂ := 714900000) legCompW_sBytes32_le ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 653900000)
    (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qX25519Base,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v, legCompW, legExprW, legPTagW]; omega) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 33000000) (B₂ := 620900000) legCompW_sRandom64_le ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 220000000) (B₂ := 400900000)
    (legCompW_qSigSign_le _ _ _ _ (by exact legExprW_noOp)
      (legExprW_encEC_le _ (by exact legExprW_noOp)) (by exact legExprW_noOp) (by omega))
    ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 33000000) (B₂ := 367900000) legCompW_sRandom64_le ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 112000000) (B₂ := 255900000)
    (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qKemKeyGen,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v, legCompW, legExprW, legPTagW]; omega) ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 33000000) (B₂ := 222900000) legCompW_sRandom64_le ?_ (by omega)
  refine legCompW_bindV_le _ _ (B₁ := 220000000) (B₂ := 100000)
    (legCompW_qSigSign_le _ _ _ _ (by exact legExprW_noOp)
      (legExprW_encKEM_le _ (by exact legExprW_noOp)) (by exact legExprW_noOp) (by omega))
    ?_ (by omega)
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.rs,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.rBundle,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.buMk,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.u32OfNat,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stUpd,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sbMk,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
    legCompW, legExprW, legOpW]
  omega

set_option linter.unusedSimpArgs false in
private theorem shcrCompW_nonSessionArms_le (S : Setup) (K : ℕ) :
    shcrCompW (mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg K)) ≤ 200000000 ∧
    shcrCompW (mapComp tlPrimKeyInd (shcrCorruptLeg K)) ≤ 20000000 ∧
    shcrCompW (mapComp tlPrimKeyInd (shcrActiveGenSpkLeg S K)) ≤ 900000000 ∧
    shcrCompW (mapComp tlPrimKeyInd (shcrGenOpkLeg K)) ≤ 100000000 ∧
    shcrCompW (mapComp tlPrimKeyInd (shcrTestLeg K)) ≤ 20000000 ∧
    shcrCompW (mapComp tlPrimKeyInd (shcrRevDhLeg K)) ≤ 20000000 ∧
    shcrCompW (mapComp tlPrimKeyInd (shcrRevSessLeg K)) ≤ 20000000 ∧
    shcrCompW (mapComp tlPrimKeyInd shcrRegKeyLeg) ≤ 200000000 ∧
    shcrCompW (mapComp tlPrimKeyInd (shcrRevSpkLeg K)) ≤ 20000000 := by
  refine ⟨(shcrCompW_mapComp_le _).trans ?_,
    (shcrCompW_mapComp_le _).trans (Nat.le_trans (by exact legCompW_noOp) (Nat.zero_le _)),
    (shcrCompW_mapComp_le _).trans ?_,
    (shcrCompW_mapComp_le _).trans ?_,
    (shcrCompW_mapComp_le _).trans (Nat.le_trans (by exact legCompW_noOp) (Nat.zero_le _)),
    (shcrCompW_mapComp_le _).trans (Nat.le_trans (by exact legCompW_noOp) (Nat.zero_le _)),
    (shcrCompW_mapComp_le _).trans (Nat.le_trans (by exact legCompW_noOp) (Nat.zero_le _)),
    (shcrCompW_mapComp_le _).trans (by decide),
    (shcrCompW_mapComp_le _).trans (Nat.le_trans (by exact legCompW_noOp) (Nat.zero_le _))⟩
  · unfold shcrInitPrin1KeyLeg
    refine legCompW_onBase_le _ _ ?_
    unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initPrin1KeyB
    refine legCompW_ite_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 200000000)
      (by exact legExprW_noOp) (by exact legCompW_ret_noOp) ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 11000) (B₂ := 61000000) legCompW_sBytes32_le ?_ (by omega)
    exact legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 0)
      (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qX25519Base,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v, legCompW, legExprW, legPTagW]; omega)
      (by exact legCompW_ret_noOp) (by omega)
  · have hu : shcrOpW .pu32OfNat ≤ 10000 := by decide
    unfold shcrActiveGenSpkLeg
    dsimp only
    refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 715000000) (B₂ := 900000000)
      (by exact legExprW_noOp) (legCompW_onBase_le _ _ (legCompW_genSpkB_le K .zero _)) ?_ (by omega)
    refine legCompW_ite_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 900000000)
      (by exact legExprW_noOp) (by exact legCompW_ret_noOp) ?_ (by omega)
    refine legCompW_caseOptV_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 900000000)
      (by exact legExprW_noOp) (by exact legCompW_ret_noOp) ?_ (by omega)
    refine legCompW_ite_le _ _ _ (B₀ := 0) (B₁ := 715000000) (B₂ := 900000000)
      (by exact legExprW_noOp) (legCompW_onBase_le _ _ (legCompW_genSpkB_le K .zero _)) ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 11000) (B₂ := 899000000) legCompW_sBytes32_le ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 838000000)
      (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qX25519Base,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v, legCompW, legExprW, legPTagW]; omega) ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 33000000) (B₂ := 805000000) legCompW_sRandom64_le ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 220000000) (B₂ := 585000000)
      (legCompW_qSigSign_le _ _ _ _ (by exact legExprW_noOp)
        (legExprW_encEC_le _ (by exact legExprW_noOp)) (by exact legExprW_noOp) (by omega))
      ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 33000000) (B₂ := 552000000) legCompW_sRandom64_le ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 220000000) (B₂ := 100000)
      (legCompW_qSigSign_le _ _ _ _ (by exact legExprW_noOp)
        (legExprW_encKEM_le _ (by exact legExprW_noOp)) (by exact legExprW_noOp) (by omega))
      ?_ (by omega)
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.rBundle,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.buMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.u32OfNat,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.scUpd,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stUpd,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sbMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      legCompW, legExprW, legOpW]
    omega
  · unfold shcrGenOpkLeg
    refine legCompW_onBase_le _ _ ?_
    unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.genOpkB
    refine legCompW_ite_le _ _ _ (B₀ := 0) (B₁ := 0) (B₂ := 100000000)
      (by exact legExprW_noOp) (by exact legCompW_ret_noOp) ?_ (by omega)
    refine legCompW_bindV_le _ _ (B₁ := 11000) (B₂ := 61000000) legCompW_sBytes32_le ?_ (by omega)
    exact legCompW_bindV_le _ _ (B₁ := 61000000) (B₂ := 0)
      (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qX25519Base,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v, legCompW, legExprW, legPTagW]; omega)
      (by exact legCompW_ret_noOp) (by omega)

/-! ## 3. Closed Phase `exactX` & Per-Kind `tB` / `stepFuel` Bounds for `canonKeyIndHeadlineFuels` -/

private theorem pair_bytes_sum_le_of_encode {x : Bytes × Bytes} {B : ℕ}
    (h : (BitCodec.encode x).length ≤ B) : x.1.length + x.2.length ≤ B / 9 := by
  change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length ≤ B at h
  rw [List.length_append, bytes_encode_length x.1, bytes_encode_length x.2] at h
  omega

/-- **1/6 (`init`): `exactX ≤ F.shcrXI`** for any `((shcrWire (keyIndGame S)).cIn₁.encode x).length ≤ keyIndNIO n`
(works at arbitrary `n`, including `n = 2 ^ 130`, with zero `n ≤ ramWireMax`!). -/
theorem kiShcr_exactX_init_headline_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hw64 : 64 ≤ w) {x : Bytes × Bytes}
    (hx : ((shcrWire (keyIndGame S)).cIn₁.encode x).length ≤ keyIndNIO n) :
    exactX (I := kiPrJ w (kiShcr_hw0 hw64))
      (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w (kiShcr_hw0 hw64) keyIndAnsCap)
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw64)).init (.cons x .nil) ≤
      (canonKeyIndHeadlineFuels S b n).shcrXI := by
  have h0 := kiShcr_exactX_init_le S b hw64 (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
    keyIndAnsCap x
  have hsum := pair_bytes_sum_le_of_encode hx
  dsimp only [canonKeyIndHeadlineFuels, PqCanonFuels.canonKeyIndNatFuels]
  omega

/-- **2/6 (`chDone`): `exactX = 0 ≤ F.shcrXC`.** -/
theorem kiShcr_exactX_cd_headline_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hw64 : 64 ≤ w) (s : (canonKiShcrHR2 S b w (kiShcr_hw0 hw64)).σ.denote) (c : Bool) :
    exactX (I := kiPrJ w (kiShcr_hw0 hw64))
      (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w (kiShcr_hw0 hw64) keyIndAnsCap)
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw64)).chDone (.cons s (.cons c .nil)) ≤
      (canonKeyIndHeadlineFuels S b n).shcrXC :=
  (kiShcr_exactX_cd_eq_zero S b (kiShcr_hw0 hw64) _ _ _ s c).le.trans (Nat.zero_le _)

private theorem clampPhase3_pair_kiPX_le {w : ℕ} (hw0 : 0 < w) {t₀ t₁ out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface [t₀, t₁, .prod (PB 32) (PB 1568)] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : Bytes × Bytes) {B : ℕ}
    (hc : kiPX w hw0 c (.cons v₀ (.cons v₁ (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil))) ≤ B) :
    kiPX w hw0 (clampPhase3 c) (.cons v₀ (.cons v₁ (.cons y .nil))) ≤
      (38 * y.1.length + 66) + (38 * y.2.length + 66) + B := by
  unfold clampPhase3
  have hn : needsClamp (.prod (PB 32) (PB 1568)) = true := rfl
  simp only [hn, ↓reduceIte]
  rw [kiPX_bind_ret]
  have hcl : exprExtra (pqEMF w) (clampFixedE (.prod (PB 32) (PB 1568)) (.var (.succ (.succ .zero))))
      (.cons v₀ (.cons v₁ (.cons y .nil))) = (38 * y.1.length + 66) + (38 * y.2.length + 66) := by
    simp only [clampFixedE, exprExtra, Expr.eval, Env.get, pqEMF_opX_pbytesTakeK, Nat.zero_add]
  rw [hcl, clampFixedE_eval]
  have hr := kiPX_compRename hw0 renClamp3 c
    (.cons v₀ (.cons v₁ (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))
    (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) (.cons v₀ (.cons v₁ (.cons y .nil))))
    (fun v => by
      cases v with
      | zero => rfl
      | succ v1 => cases v1 with
        | zero => rfl
        | succ v2 => cases v2 with | zero => rfl | succ v3 => nomatch v3)
  change (38 * y.1.length + 66) + (38 * y.2.length + 66) +
    kiPX w hw0 (compRename renClamp3 c)
      (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) (.cons v₀ (.cons v₁ (.cons y .nil)))) ≤ _
  rw [hr]
  exact Nat.add_le_add_left hc _

/-- **3/6 (`finish`): `exactX ≤ F.shcrXF`** under `ShcrCap s` and `cIn₂.encode y ≤ keyIndNIO n`
(works at arbitrary `n`, including `n = 2 ^ 130`!). -/
theorem kiShcr_exactX_fin_headline_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) {s : shcrKindStTy.denote}
    (hsSc : LeafAll ShcrCap shcrKindStTy s) (c : Bool) {y : Bytes × Bytes}
    (hy : ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n) :
    exactX (I := kiPrJ w (kiShcr_hw0 h.hw64))
      (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w (kiShcr_hw0 h.hw64) keyIndAnsCap)
      (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).finish (.cons s (.cons c (.cons y .nil))) ≤
      (canonKeyIndHeadlineFuels S b n).shcrXF := by
  let hw0 := kiShcr_hw0 h.hw64
  let mOn := (keyIndCoreFuels S b).M_on
  have hySum := pair_bytes_sum_le_of_encode hy
  have hySc := shcrCap_clampIn2 y
  let ρ_fin : Env [shcrKindStTy, .bool, .prod (PB 32) (PB 1568)] :=
    .cons s (.cons c (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil))
  have hRaw : kiPX w hw0 (shcrKindFinishC mOn) ρ_fin ≤ 115000000 * mOn + 1000 := by
    unfold shcrKindFinishC
    rw [kiPX_runAt3]
    have h0 : exprExtra (pqEMF w) (.fst .v0 : Expr pqAtomicOps [shcrKindStTy, .bool, .prod (PB 32) (PB 1568)] _) ρ_fin = 0 := rfl
    have h1 : exprExtra (pqEMF w) (.v1 : Expr pqAtomicOps [shcrKindStTy, .bool, .prod (PB 32) (PB 1568)] _) ρ_fin = 0 := rfl
    have h2 : exprExtra (pqEMF w) (.v2 : Expr pqAtomicOps [shcrKindStTy, .bool, .prod (PB 32) (PB 1568)] _) ρ_fin = 0 := rfl
    simp only [h0, h1, h2, Nat.zero_add]
    exact (kiPX_mapComp_le h.hw64 h.hw192 hw0 (shcrExtractLeg mOn)
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
      (envLeaf_cons hsSc.1 (envLeaf_cons (trivial : LeafAll (S := pqAtomicSig) ShcrCap .bool c)
        (envLeaf_cons hySc envLeaf_nil)))).trans
      (shcrCompW_extractLeg_le mOn)
  have hCl := clampPhase3_pair_kiPX_le hw0 (shcrKindFinishC mOn) s c y hRaw
  have hmEq : mOn = keyIndKindCounts b 0 := rfl
  have hBound : (38 * y.1.length + 66) + (38 * y.2.length + 66) + (115000000 * mOn + 1000) ≤
      (canonKeyIndHeadlineFuels S b n).shcrXF := by
    rw [hmEq]; dsimp only [canonKeyIndHeadlineFuels, PqCanonFuels.canonKeyIndNatFuels]
    have := Nat.mul_le_mul_right (keyIndKindCounts b 0) (by decide : 115000000 ≤ 200000000)
    have hmn : keyIndNIO n ≤ n + 262144 := by unfold keyIndNIO; omega
    have hn1 : 1 * (n + 1) ≤ (keyIndKindCounts b 0 + 1) * (n + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
    omega
  rw [canonKiShcrHR2_fin_eq]
  exact hCl.trans hBound

/-- **4a/6 (`resume` tight): `exactX ≤ 5 * (keyIndNIO n + 1) + 1_800_000_200 + 620_000_000 * mOn`**
under `ShcrCap s`, `ShcrCap pv`, and `cIn₂.encode y ≤ keyIndNIO n` (zero `hmOnPos` or `n ≤ ramWireMax`!). -/
theorem kiShcr_exactX_res_tight_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n)
    {s : shcrKindStTy.denote}
    {pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote}
    (hsSc : LeafAll ShcrCap shcrKindStTy s)
    (hpSc : LeafAll ShcrCap (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) pv)
    {y : Bytes × Bytes}
    (hy : ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n) :
    exactX (I := kiPrJ w (kiShcr_hw0 h.hw64))
      (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w (kiShcr_hw0 h.hw64) keyIndAnsCap)
      (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).resume (.cons s (.cons pv (.cons y .nil))) ≤
      5 * (keyIndNIO n + 1) + 1800000200 + 620000000 * keyIndKindCounts b 0 := by
  let hw0 := kiShcr_hw0 h.hw64
  let f := keyIndCoreFuels S b
  have hbBits : bits f.roCap ≤ 165 := h.bits_roCap_le_165
  have hySum := pair_bytes_sum_le_of_encode hy
  have hRaw : ∀ (y' : (Ty.prod (PB 32) (PB 1568)).denote),
      LeafAll ShcrCap (.prod (PB 32) (PB 1568)) y' → y'.1.length ≤ 32 →
      kiPX w hw0 (shcr1KeyKindResumeCH S b) (.cons s (.cons pv (.cons y' .nil))) ≤
        1800000000 + 620000000 * f.M_on := by
    intro y' hySc hy1Len
    let ρ0 : Env [shcrKindStTy, embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
                  .prod (PB 32) (PB 1568)] := .cons s (.cons pv (.cons y' .nil))
    have hρ0 : EnvLeaf ShcrCap ρ0 :=
      envLeaf_cons hsSc (envLeaf_cons hpSc (envLeaf_cons hySc envLeaf_nil))
    change kiPX w hw0 (shcrKindResumeCH S f.M_on f.roCap) ρ0 ≤ _
    unfold shcrKindResumeCH
    refine (kiPX_bind_le hw0 _ _ ρ0
      (B₁ := 395000000) (B₂ := 1405000000 + 620000000 * f.M_on) ?_ fun preOut hpre => ?_).trans
      (by omega)
    · rw [kiPX_runAt3]
      have z0 : exprExtra (pqEMF w) (.fst .v0 : Expr pqAtomicOps _ _) ρ0 = 0 := rfl
      have z1 : exprExtra (pqEMF w) (.v1 : Expr pqAtomicOps _ _) ρ0 = 0 := rfl
      have z2 : exprExtra (pqEMF w) (.v2 : Expr pqAtomicOps _ _) ρ0 = 0 := rfl
      simp only [z0, z1, z2, Nat.zero_add]
      exact kiPX_resumePreRoC_tight_le h.hw64 h.hw192 hw0
        (envLeaf_cons hsSc.1 (envLeaf_cons hpSc (envLeaf_cons hySc envLeaf_nil)))
    · have hpre0 := kiPSupp_subset hw0
        (runAt3 (.fst .v0) .v1 .v2 (mapComp tlPrimKeyInd shcrResumePreRoC))
        (queriesIn_authRange_of_shcrPTagB _
          (by unfold runAt3; simp only [queriesInB, Bool.true_and, queriesInB_rename]
              exact queriesInB_mapComp_shcrPTagB shcrResumePreRoC (by as_aux_lemma => kernel_rfl)))
        ρ0 hpre
      have hpreSc : LeafAll ShcrCap
          (embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
            (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                   (_root_.SignalPqxdh.LegacyCosted.B 32)))) preOut :=
        compLeaf_of_shcrOpB
          (runAt3 (.fst .v0) .v1 .v2 (mapComp tlPrimKeyInd shcrResumePreRoC))
          (by unfold runAt3
              exact compOpsB_bind rfl (compOpsB_bind rfl (compOpsB_bind rfl
                ((compOpsB_rename _ _ ren3).trans
                  (compOpsB_mapComp_shcrOpB shcrResumePreRoC
                    (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl))))))
          hρ0 preOut hpre0
      have hsec : preOut.1.length ≤ 58316 := by
        have hb := (shcrResumePreRoC_gsupp_bounds _ (gsupp_runAt3_sub _ _ _ _ ρ0 hpre0)).1
        have he2 : (Expr.v2 : Expr pqAtomicOps _ _).eval ρ0 = y' := rfl
        rw [he2] at hb
        change preOut.1.length ≤ 58284 + y'.1.length at hb
        omega
      refine (kiPX_bind_le hw0 _ _ (.cons preOut ρ0)
        (B₁ := 1215000000) (B₂ := 190000000 + 620000000 * f.M_on) ?_ fun roOut hro => ?_).trans
        (by omega)
      · have hRo := kiPX_roShadowQueryC_le h.hw64 hw0 f.roCap
          (shcrRoListAtomicE (.fst .v1)) (.snd .v1) (.fst .v0)
          (.cons preOut ρ0)
          (shcrRoListAtomicE_exprExtra_zero (.fst .v1) rfl _) rfl rfl
        have hkey : (Expr.fst .v0 : Expr pqAtomicOps _ (PB 192)).eval
            (.cons preOut ρ0) = preOut.1 := rfl
        rw [hkey] at hRo
        have hm1 : 63 * preOut.1.length + 86 ≤ 3673994 := by omega
        have hm2 : (2 * bits f.roCap) * (63 * preOut.1.length + 86) ≤
            330 * 3673994 := Nat.mul_le_mul (by omega) hm1
        exact hRo.trans (by omega)
      · have hroSc := roShadowQueryC_gsupp_shcrCap hro
          (exprOpsB_shcrRoListAtomicE_sc _ rfl) rfl rfl
          (envLeaf_cons hpreSc hρ0)
        refine (kiPX_bind_le hw0 _ _ (.cons roOut (.cons preOut ρ0))
          (B₁ := 190000000 + 620000000 * f.M_on) (B₂ := 0) ?_ fun _ _ => ?_).trans (by omega)
        · rw [kiPX_runAt6]
          have z1 : exprExtra (pqEMF w) (.fst .v0 : Expr pqAtomicOps _ _) (.cons roOut (.cons preOut ρ0)) = 0 := rfl
          have z2 : exprExtra (pqEMF w) (.fst (.snd .v0) : Expr pqAtomicOps _ _) (.cons roOut (.cons preOut ρ0)) = 0 := rfl
          have z3 : exprExtra (pqEMF w) (.snd .v1 : Expr pqAtomicOps _ _) (.cons roOut (.cons preOut ρ0)) = 0 := rfl
          have z4 : exprExtra (pqEMF w) (.fst .v2 : Expr pqAtomicOps _ _) (.cons roOut (.cons preOut ρ0)) = 0 := rfl
          have z5 : exprExtra (pqEMF w) (.v3 : Expr pqAtomicOps _ _) (.cons roOut (.cons preOut ρ0)) = 0 := rfl
          have z6 : exprExtra (pqEMF w) (.v4 : Expr pqAtomicOps _ _) (.cons roOut (.cons preOut ρ0)) = 0 := rfl
          simp only [z1, z2, z3, z4, z5, z6, Nat.zero_add]
          exact (kiPX_mapComp_le h.hw64 h.hw192 hw0 (shcrResumePostRoCH S (keyIndCoreFuels S b).M_on)
            (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
            (envLeaf_cons hroSc.1 (envLeaf_cons hroSc.2.1 (envLeaf_cons hpreSc.2
              (envLeaf_cons hsSc.1 (envLeaf_cons hpSc (envLeaf_cons hySc envLeaf_nil))))))).trans
            (shcrCompW_resumePostRoCH_le S (keyIndCoreFuels S b).M_on)
        · simp [kiPX_ret, exprExtra, Expr.v0, Expr.v1]
  have hCl := clampPhase3_pair_kiPX_le hw0 (shcr1KeyKindResumeCH S b) s pv y
    (hRaw (clampFixedVal (.prod (PB 32) (PB 1568)) y) (shcrCap_clampIn2 y) (List.length_take_le 32 y.1))
  have hmEq : f.M_on = keyIndKindCounts b 0 := rfl
  have hBound : (38 * y.1.length + 66) + (38 * y.2.length + 66) + (1800000000 + 620000000 * f.M_on) ≤
      5 * (keyIndNIO n + 1) + 1800000200 + 620000000 * keyIndKindCounts b 0 := by
    rw [hmEq]; omega
  rw [canonKiShcrHR2_res_eq]
  exact hCl.trans hBound

private theorem shcrXR_eq (S : Setup) (b : QueryBudget) (n : ℕ) :
    (canonKeyIndHeadlineFuels S b n).shcrXR =
      50 * (keyIndNIO n + 1) + 1700000000 + 800000000 * keyIndKindCounts b 0 := rfl

/-! ### `handlePre` & `handlePost` Per-Kind `exactX` and `tB` Bounds -/

/-- Per-kind body time budgets `tB` for `KeyInd.shcr` `handlePre` and `handlePost`:
`8120 * N.shcr.cOn + 3_760_000_000 + 1_120_000_000 * mOn` on kind `0` (giving `> 480M` headroom
inside `pqCanonKindList[0]` for `2 * tS`), and `8120 * N.shcr.cOff + 5_000_000` on kind `1`. -/
@[expose] def kiShcrBodyTB (S : Setup) (b : QueryBudget) (kk : Fin 2) : ℕ :=
  let N := canonKeyIndSplitNums S b
  if kk.val = 0 then
    8120 * N.shcr.cOn + 3760000000 + 1120000000 * keyIndKindCounts b 0
  else
    8120 * N.shcr.cOff + 5000000

private theorem kiPX_shcrLiftLeg_le {S : Setup} {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hw0 : 0 < w) (_hS : SetupFits32 S) {A : Ty pqAtomicSig}
    {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (hpayOp : exprOpsB shcrOpB payE = true)
    (hpayW : shcrExprW payE ≤ 100000)
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS)
    (ho : compOpsB legacyShcrOpB leg = true)
    (hq : legacyQueriesInB leg = true) {B : ℕ}
    (hB : shcrCompW (mapComp tlPrimKeyInd leg) ≤ B)
    {ρ : Env [A, shcrKindStTy, (pqKeyIndCodec S).Q]} (hρ : EnvLeaf ShcrCap ρ) :
    kiPX w hw0 (shcrLiftLegArmK S payE leg) ρ ≤ B + 100000 := by
  unfold shcrLiftLegArmK
  refine (kiPX_bind_le hw0 _ _ ρ (B₁ := B + 100000) (B₂ := 0) ?_ fun _ _ => ?_).trans (by omega)
  · rw [kiPX_runAt2]
    obtain ⟨hpX, hpSc⟩ := exprExtra_le_shcrExprW hw64 payE hpayOp hρ
    have hf0 : exprExtra (pqEMF w) (.fst .v1 : Expr pqAtomicOps _ _) ρ = 0 := rfl
    have hs1 : LeafAll ShcrCap shcrKindStTy (ρ.get (.succ .zero)) :=
      LeafAllWalk.envLeaf_get ShcrCap ρ (.succ .zero) hρ
    have hsSc : LeafAll ShcrCap _ ((Expr.fst .v1 : Expr pqAtomicOps _ _).eval ρ) := hs1.1
    have hleg := (kiPX_mapComp_le hw64 hw192 hw0 leg ho hq
      (envLeaf_cons hsSc (envLeaf_cons hpSc envLeaf_nil))).trans hB
    omega
  · simp [kiPX_ret, exprExtra, Expr.v0, Expr.v2]

private theorem queriesInB_runAt2 {Γ : List (Ty pqAtomicSig)} {t0 t1 r : Ty pqAtomicSig}
    (p : PTag → Bool) (e0 : Expr pqAtomicOps Γ t0) (e1 : Expr pqAtomicOps Γ t1)
    (c : Comp pqAtomicOps pqPrimIface [t0, t1] r)
    (hc : queriesInB p c = true) :
    queriesInB p (runAt2 e0 e1 c) = true := by
  unfold runAt2
  simp only [queriesInB, Bool.true_and, queriesInB_rename]
  exact hc

private theorem compOpsB_runAt2 {Γ : List (Ty pqAtomicSig)} {t0 t1 r : Ty pqAtomicSig}
    (p : pqAtomicOps.Op → Bool) (e0 : Expr pqAtomicOps Γ t0) (e1 : Expr pqAtomicOps Γ t1)
    (c : Comp pqAtomicOps pqPrimIface [t0, t1] r)
    (he0 : exprOpsB p e0 = true)
    (he1 : exprOpsB p e1 = true)
    (hc : compOpsB p c = true) :
    compOpsB p (runAt2 e0 e1 c) = true := by
  unfold runAt2
  exact compOpsB_bind he1 (compOpsB_bind ((exprOpsB_rename _ _ _).trans he0)
    ((compOpsB_rename _ _ ren2).trans hc))

private theorem kiPSupp_runAt2_mapComp_sub {w : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty pqAtomicSig)}
    {A B R : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface [A, B] R)
    (hq : legacyQueriesInB leg = true)
    {e0 : Expr pqAtomicOps Γ (embedTy A)}
    {e1 : Expr pqAtomicOps Γ (embedTy B)}
    {ρ : Env Γ} {v : (embedTy R).denote}
    (hv : KiPMem w hw0 (runAt2 e0 e1 (mapComp tlPrimKeyInd leg)) ρ v) :
    v ∈ gsupp pqPrimIface kiPrimA0 (wireEval (runAt2 e0 e1 (mapComp tlPrimKeyInd leg)) ρ) :=
  kiPSupp_subset hw0
    (runAt2 e0 e1 (mapComp tlPrimKeyInd leg))
    (queriesIn_authRange_of_shcrPTagB _
      (queriesInB_runAt2 shcrPTagB e0 e1 (mapComp tlPrimKeyInd leg)
        (queriesInB_mapComp_shcrPTagB leg hq)))
    ρ hv

private theorem kiPSupp_runAt2_mapComp_leaf_and_gsupp {w : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty pqAtomicSig)}
    {A B R : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface [A, B] R)
    (ho : compOpsB legacyShcrOpB leg = true)
    (hq : legacyQueriesInB leg = true)
    {e0 : Expr pqAtomicOps Γ (embedTy A)}
    {e1 : Expr pqAtomicOps Γ (embedTy B)}
    (he0 : exprOpsB shcrOpB e0 = true)
    (he1 : exprOpsB shcrOpB e1 = true)
    {ρ : Env Γ} (hρ : EnvLeaf ShcrCap ρ) {v : (embedTy R).denote}
    (hv : KiPMem w hw0 (runAt2 e0 e1 (mapComp tlPrimKeyInd leg)) ρ v) :
    LeafAll ShcrCap (embedTy R) v ∧
    v ∈ gsupp pqPrimIface kiPrimA0
      (wireEval (Γ := embedCtx [A, B]) (mapComp tlPrimKeyInd leg)
        (.cons (e0.eval ρ) (.cons (e1.eval ρ) .nil))) := by
  have h0 := kiPSupp_runAt2_mapComp_sub leg hq hv
  exact ⟨compLeaf_of_shcrOpB _
    (compOpsB_runAt2 _ _ _ _ he0 he1 (compOpsB_mapComp_shcrOpB leg ho hq))
    hρ v h0,
    gsupp_runAt2_sub e0 e1 (mapComp tlPrimKeyInd leg) ρ h0⟩

private theorem kiPX_caseSum_le {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {α β t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum α β))
    (l : Comp pqAtomicOps pqPrimIface (α :: Γ) t)
    (r : Comp pqAtomicOps pqPrimIface (β :: Γ) t) (ρ : Env Γ) {B : ℕ}
    (he : exprExtra (pqEMF w) e ρ = 0)
    (hl : ∀ a, e.eval ρ = .inl a → kiPX w hw0 l (.cons a ρ) ≤ B)
    (hr : ∀ b, e.eval ρ = .inr b → kiPX w hw0 r (.cons b ρ) ≤ B) :
    kiPX w hw0 (.caseSum e l r) ρ ≤ B := by
  rw [kiPX_caseSum, he, Nat.zero_add]
  cases h : e.eval ρ with
  | inl a => exact hl a h
  | inr b => exact hr b h

private theorem kiPX_caseOpt_le {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {α t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt α))
    (n : Comp pqAtomicOps pqPrimIface Γ t)
    (s : Comp pqAtomicOps pqPrimIface (α :: Γ) t) (ρ : Env Γ) {B : ℕ}
    (he : exprExtra (pqEMF w) e ρ = 0)
    (hn : e.eval ρ = none → kiPX w hw0 n ρ ≤ B)
    (hs : ∀ a, e.eval ρ = some a → kiPX w hw0 s (.cons a ρ) ≤ B) :
    kiPX w hw0 (.caseOpt e n s) ρ ≤ B := by
  rw [kiPX_caseOpt, he, Nat.zero_add]
  cases h : e.eval ρ with
  | none => exact hn h
  | some a => exact hs a h

private theorem kiPX_runAt2_mapComp_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)}
    {A B R : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (aE : Expr pqAtomicOps Γ (embedTy A)) (bE : Expr pqAtomicOps Γ (embedTy B))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface [A, B] R)
    (ho : compOpsB legacyShcrOpB leg = true)
    (hq : legacyQueriesInB leg = true)
    {ρ : Env Γ} {B_a B_b B_leg B_tot : ℕ}
    (ha : exprExtra (pqEMF w) aE ρ ≤ B_a) (hb : exprExtra (pqEMF w) bE ρ ≤ B_b)
    (hEnv : EnvLeaf ShcrCap (Γ := embedCtx [A, B]) (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)))
    (hW : shcrCompW (mapComp tlPrimKeyInd leg) ≤ B_leg)
    (hsum : B_b + B_a + B_leg ≤ B_tot) :
    kiPX w hw0 (runAt2 aE bE (mapComp tlPrimKeyInd leg)) ρ ≤ B_tot := by
  rw [kiPX_runAt2]
  have hleg := (kiPX_mapComp_le hw64 hw192 hw0 leg ho hq hEnv).trans hW
  omega

private theorem kiPX_runAt4_mapComp_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)}
    {A B C D R : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (ρ : Env Γ)
    (aE : Expr pqAtomicOps Γ (embedTy A)) (bE : Expr pqAtomicOps Γ (embedTy B))
    (cE : Expr pqAtomicOps Γ (embedTy C)) (dE : Expr pqAtomicOps Γ (embedTy D))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface [A, B, C, D] R)
    (ho : compOpsB legacyShcrOpB leg = true)
    (hq : legacyQueriesInB leg = true)
    (ha : exprExtra (pqEMF w) aE ρ = 0) (hb : exprExtra (pqEMF w) bE ρ = 0)
    (hc : exprExtra (pqEMF w) cE ρ = 0) (hd : exprExtra (pqEMF w) dE ρ = 0)
    (hEnv : EnvLeaf ShcrCap (Γ := embedCtx [A, B, C, D])
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil)))))
    {B_tot : ℕ} (hW : shcrCompW (mapComp tlPrimKeyInd leg) ≤ B_tot) :
    kiPX w hw0 (runAt4 aE bE cE dE (mapComp tlPrimKeyInd leg)) ρ ≤ B_tot := by
  rw [kiPX_runAt4, ha, hb, hc, hd]
  simp only [Nat.zero_add]
  exact (kiPX_mapComp_le hw64 hw192 hw0 leg ho hq hEnv).trans hW

private theorem kiPX_runAt5_mapComp_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)}
    {A B C D E R : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (ρ : Env Γ)
    (aE : Expr pqAtomicOps Γ (embedTy A)) (bE : Expr pqAtomicOps Γ (embedTy B))
    (cE : Expr pqAtomicOps Γ (embedTy C)) (dE : Expr pqAtomicOps Γ (embedTy D))
    (eE : Expr pqAtomicOps Γ (embedTy E))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface [A, B, C, D, E] R)
    (ho : compOpsB legacyShcrOpB leg = true)
    (hq : legacyQueriesInB leg = true)
    {B_e B_leg B_tot : ℕ}
    (ha : exprExtra (pqEMF w) aE ρ = 0) (hb : exprExtra (pqEMF w) bE ρ = 0)
    (hc : exprExtra (pqEMF w) cE ρ = 0) (hd : exprExtra (pqEMF w) dE ρ = 0)
    (he : exprExtra (pqEMF w) eE ρ ≤ B_e)
    (hEnv : EnvLeaf ShcrCap (Γ := embedCtx [A, B, C, D, E])
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ)
        (.cons (dE.eval ρ) (.cons (eE.eval ρ) .nil))))))
    (hW : shcrCompW (mapComp tlPrimKeyInd leg) ≤ B_leg)
    (hsum : B_e + B_leg ≤ B_tot) :
    kiPX w hw0 (runAt5 aE bE cE dE eE (mapComp tlPrimKeyInd leg)) ρ ≤ B_tot := by
  rw [kiPX_runAt5, ha, hb, hc, hd]
  have hleg := (kiPX_mapComp_le hw64 hw192 hw0 leg ho hq hEnv).trans hW
  omega

private theorem mem_set_of_eq {α : Type} {s : Set α} {x y : α} (h : x = y) (hx : x ∈ s) :
    y ∈ s :=
  h ▸ hx

private theorem legacyShcrOpB_shcrInitiatePreRoCH (S : Setup) (K : ℕ) (opk : Bool) :
    compOpsB legacyShcrOpB (shcrInitiatePreRoCH S K opk) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem legacyQueriesInB_shcrInitiatePreRoCH (S : Setup) (K : ℕ) (opk : Bool) :
    legacyQueriesInB (shcrInitiatePreRoCH S K opk) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem legacyShcrOpB_shcrInitiatePostRoCH (S : Setup) (K : ℕ) :
    compOpsB legacyShcrOpB (shcrInitiatePostRoCH S K) = true := by
  as_aux_lemma => kernel_rfl

private theorem legacyQueriesInB_shcrInitiatePostRoCH (S : Setup) (K : ℕ) :
    legacyQueriesInB (shcrInitiatePostRoCH S K) = true := by
  as_aux_lemma => kernel_rfl

private theorem legacyShcrOpB_tryPauseHC (S : Setup) (K : ℕ) (opk : Bool) :
    compOpsB legacyShcrOpB
      (tryPauseHC S K opk
        (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
                _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
        (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
        (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
               _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem legacyQueriesInB_tryPauseHC (S : Setup) (K : ℕ) (opk : Bool) :
    legacyQueriesInB
      (tryPauseHC S K opk
        (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
                _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
        (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
        (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
               _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem legacyShcrOpB_shcrAcceptPreRoCH (S : Setup) (K : ℕ) (opk : Bool) :
    compOpsB legacyShcrOpB (shcrAcceptPreRoCH S K opk) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem legacyQueriesInB_shcrAcceptPreRoCH (S : Setup) (K : ℕ) (opk : Bool) :
    legacyQueriesInB (shcrAcceptPreRoCH S K opk) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem legacyShcrOpB_shcrAcceptPostRoCH (S : Setup) (K : ℕ) (opk : Bool) :
    compOpsB legacyShcrOpB (shcrAcceptPostRoCH S K opk) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem legacyQueriesInB_shcrAcceptPostRoCH (S : Setup) (K : ℕ) (opk : Bool) :
    legacyQueriesInB (shcrAcceptPostRoCH S K opk) = true := by
  cases opk <;> as_aux_lemma => kernel_rfl

private theorem kiPX_shcrInitArmPostKH_inr_le {S : Setup} {b : QueryBudget} {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (hbBits : bits (keyIndCoreFuels S b).roCap ≤ 165)
    {N_s : ℕ}
    {ρ : Env (S := pqAtomicSig) [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))),
              shcrKindStTy, (pqKeyIndCodec S).Q]}
    (hρ : EnvLeaf ShcrCap ρ)
    (preOut : (embedTy (.sum _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrInitMidTy)).denote)
    (hpreSc : LeafAll ShcrCap
      (embedTy (.sum _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrInitMidTy)) preOut)
    (mid : (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrInitMidTy).denote)
    (hmidSc : LeafAll ShcrCap
      (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrInitMidTy) mid)
    (hsec : mid.1.length ≤ 72847) :
    kiPX w hw0
      (.bind (roShadowQueryC tlPrimKeyInd (keyIndCoreFuels S b).roCap
          (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
        (.bind (runAt4 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4)
          (mapComp tlPrimKeyInd (shcrInitiatePostRoCH S (keyIndCoreFuels S b).M_on)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1)))))))
      (.cons mid (.cons preOut ρ)) ≤
      1710000000 + 620000000 * (keyIndCoreFuels S b).M_on := by
  have hs1 : LeafAll ShcrCap shcrKindStTy (ρ.get (.succ .zero)) :=
    LeafAllWalk.envLeaf_get ShcrCap ρ (.succ .zero) hρ
  refine (kiPX_bind_le hw0 _ _ (.cons mid (.cons preOut ρ))
    (B₁ := 1520000000) (B₂ := 190000000 + 620000000 * (keyIndCoreFuels S b).M_on)
    ?_ fun roOut hro => ?_).trans (by omega)
  · have hRo := kiPX_roShadowQueryC_le hw64 hw0 (keyIndCoreFuels S b).roCap
      (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0) (.cons mid (.cons preOut ρ))
      (shcrRoListAtomicE_exprExtra_zero (.fst .v3) rfl _) rfl rfl
    have hkey : (Expr.fst .v0 : Expr pqAtomicOps _ (PB 192)).eval
        (.cons mid (.cons preOut ρ)) = mid.1 := rfl
    rw [hkey] at hRo
    have hm1 : 63 * mid.1.length + 86 ≤ 4589447 := by omega
    have hm2 : (2 * bits (keyIndCoreFuels S b).roCap) * (63 * mid.1.length + 86) ≤ 330 * 4589447 :=
      Nat.mul_le_mul (by omega) hm1
    exact hRo.trans (by omega)
  · have hroSc := roShadowQueryC_gsupp_shcrCap hro
      (exprOpsB_shcrRoListAtomicE_sc _ rfl) rfl rfl
      (envLeaf_cons hmidSc (envLeaf_cons hpreSc hρ))
    refine (kiPX_bind_le hw0 _ _ (.cons roOut (.cons mid (.cons preOut ρ)))
      (B₁ := 190000000 + 620000000 * (keyIndCoreFuels S b).M_on) (B₂ := 0)
      ?_ fun _ _ => ?_).trans (by omega)
    · refine kiPX_runAt4_mapComp_le hw64 hw192 hw0
        (.cons roOut (.cons mid (.cons preOut ρ)))
        (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4)
        (shcrInitiatePostRoCH S (keyIndCoreFuels S b).M_on)
        (legacyShcrOpB_shcrInitiatePostRoCH S (keyIndCoreFuels S b).M_on)
        (legacyQueriesInB_shcrInitiatePostRoCH S (keyIndCoreFuels S b).M_on)
        rfl rfl rfl rfl ?_
        (shcrCompW_initiatePostRoCH_le S (keyIndCoreFuels S b).M_on)
      exact envLeaf_cons hroSc.1 (envLeaf_cons hroSc.2.1
        (envLeaf_cons hmidSc (envLeaf_cons hs1.1 envLeaf_nil)))
    · simp [kiPX_ret, exprExtra, Expr.v0, Expr.v1]

set_option linter.unusedSimpArgs false in
private theorem kiPX_shcrInitArmPostKH_le {S : Setup} {b : QueryBudget} {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (hbBits : bits (keyIndCoreFuels S b).roCap ≤ 165)
    {N_s : ℕ} (hNs : N_s ≤ 2 ^ 32) (hId : S.N_id ≤ 2 ^ 32) (opk : Bool)
    {ρ : Env (S := pqAtomicSig) [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))),
              shcrKindStTy, (pqKeyIndCodec S).Q]}
    (hρ : EnvLeaf ShcrCap ρ) :
    kiPX w hw0 (shcrInitArmPostKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap N_s opk) ρ ≤
      3090000000 + 870000000 * (keyIndCoreFuels S b).M_on := by
  let f := keyIndCoreFuels S b
  let PayCtx : List (Ty pqAtomicSig) :=
    [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))),
     shcrKindStTy, (pqKeyIndCodec S).Q]
  have hs1 : LeafAll ShcrCap shcrKindStTy (ρ.get (.succ .zero)) :=
    LeafAllWalk.envLeaf_get ShcrCap ρ (.succ .zero) hρ
  have hpayOp : exprOpsB shcrOpB (initPayToNatE N_s S (.v0 : Expr pqAtomicOps PayCtx _)) = true := by
    simp [initPayToNatE, aop, exprOpsB, shcrOpB, Expr.v0]; omega
  obtain ⟨hpX, hpSc⟩ := exprExtra_le_shcrExprW hw64
    (initPayToNatE N_s S (.v0 : Expr pqAtomicOps PayCtx _)) hpayOp hρ
  have hpW : shcrExprW (initPayToNatE N_s S (.v0 : Expr pqAtomicOps PayCtx _)) ≤ 20000 := by
    simp [initPayToNatE, aop, shcrExprW, shcrOpW, Expr.v0]
  unfold shcrInitArmPostKH
  refine (kiPX_bind_le hw0 _ _ ρ
    (B₁ := 1370020000 + 250000000 * f.M_on)
    (B₂ := 1710000000 + 620000000 * f.M_on) ?_ fun preOut hpre => ?_).trans
    (by dsimp only [f]; omega)
  · exact kiPX_runAt2_mapComp_le hw64 hw192 hw0
      (.fst .v1) (initPayToNatE N_s S .v0)
      (shcrInitiatePreRoCH S (keyIndCoreFuels S b).M_on opk)
      (legacyShcrOpB_shcrInitiatePreRoCH S (keyIndCoreFuels S b).M_on opk)
      (legacyQueriesInB_shcrInitiatePreRoCH S (keyIndCoreFuels S b).M_on opk)
      (B_a := 0) (B_b := 20000) (B_leg := 1370000000 + 250000000 * (keyIndCoreFuels S b).M_on)
      (by rfl) (hpX.trans hpW)
      (envLeaf_cons hs1.1 (envLeaf_cons hpSc envLeaf_nil))
      (shcrCompW_initiatePreRoCH_le S (keyIndCoreFuels S b).M_on opk)
      (by dsimp only [f]; omega)
  · obtain ⟨hpreSc, hpreGs⟩ := kiPSupp_runAt2_mapComp_leaf_and_gsupp
      (shcrInitiatePreRoCH S (keyIndCoreFuels S b).M_on opk)
      (legacyShcrOpB_shcrInitiatePreRoCH S (keyIndCoreFuels S b).M_on opk)
      (legacyQueriesInB_shcrInitiatePreRoCH S (keyIndCoreFuels S b).M_on opk)
      rfl hpayOp hρ hpre
    refine kiPX_caseSum_le hw0 _ _ _ (.cons preOut ρ) rfl
      (fun u _ => by simp [kiPX_ret, exprExtra, Expr.v0, Expr.v3])
      (fun mid hmid => ?_)
    have heq : preOut = .inr mid := hmid
    have hmidSc : LeafAll ShcrCap
        (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrInitMidTy) mid := by
      rw [heq] at hpreSc; exact hpreSc
    have hpreB := shcrInitiatePreRoCH_gsupp_bounds S (keyIndCoreFuels S b).M_on opk _
      (mem_set_of_eq heq hpreGs)
    exact kiPX_shcrInitArmPostKH_inr_le hw64 hw192 hw0 hbBits hρ preOut hpreSc mid hmidSc hpreB.1

set_option linter.unusedSimpArgs false in
private theorem kiPX_shcrInitArmPreKH_le {S : Setup} {b : QueryBudget} {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (hbBits : bits (keyIndCoreFuels S b).roCap ≤ 165)
    {N_s : ℕ} (hNs : N_s ≤ 2 ^ 32) (hId : S.N_id ≤ 2 ^ 32) (opk : Bool)
    {ρ : Env (S := pqAtomicSig) [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))),
              shcrKindStTy, (pqKeyIndCodec S).Q]}
    (hρ : EnvLeaf ShcrCap ρ) :
    kiPX w hw0 (shcrInitArmPreKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap N_s opk) ρ ≤
      3750000000 + 1120000000 * (keyIndCoreFuels S b).M_on := by
  let f := keyIndCoreFuels S b
  let PayCtx : List (Ty pqAtomicSig) :=
    [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))),
     shcrKindStTy, (pqKeyIndCodec S).Q]
  have hs1 : LeafAll ShcrCap shcrKindStTy (ρ.get (.succ .zero)) :=
    LeafAllWalk.envLeaf_get ShcrCap ρ (.succ .zero) hρ
  have hpayOp : exprOpsB shcrOpB (initPayToNatE N_s S (.v0 : Expr pqAtomicOps PayCtx _)) = true := by
    simp [initPayToNatE, aop, exprOpsB, shcrOpB, Expr.v0]; omega
  obtain ⟨hpX, hpSc⟩ := exprExtra_le_shcrExprW hw64
    (initPayToNatE N_s S (.v0 : Expr pqAtomicOps PayCtx _)) hpayOp hρ
  have hpW : shcrExprW (initPayToNatE N_s S (.v0 : Expr pqAtomicOps PayCtx _)) ≤ 20000 := by
    simp [initPayToNatE, aop, shcrExprW, shcrOpW, Expr.v0]
  unfold shcrInitArmPreKH
  refine (kiPX_bind_le hw0 _ _ ρ
    (B₁ := 650020000 + 250000000 * f.M_on)
    (B₂ := 3090000000 + 870000000 * f.M_on) ?_ fun po _ => ?_).trans
    (by dsimp only [f]; omega)
  · exact kiPX_runAt2_mapComp_le hw64 hw192 hw0
      (.fst .v1) (initPayToNatE N_s S .v0)
      (tryPauseHC S (keyIndCoreFuels S b).M_on opk (Γ₁ := [_, _]) (Γ₂ := [_]) (Δ := [_, _]) .zero .zero)
      (legacyShcrOpB_tryPauseHC S (keyIndCoreFuels S b).M_on opk)
      (legacyQueriesInB_tryPauseHC S (keyIndCoreFuels S b).M_on opk)
      (B_a := 0) (B_b := 20000) (B_leg := 650000000 + 250000000 * (keyIndCoreFuels S b).M_on)
      (by rfl) (hpX.trans hpW)
      (envLeaf_cons hs1.1 (envLeaf_cons hpSc envLeaf_nil))
      (shcrCompW_tryPauseHC_le S (keyIndCoreFuels S b).M_on opk)
      (by dsimp only [f]; omega)
  · refine kiPX_caseOpt_le hw0 _ _ _ (.cons po ρ) rfl
      (fun _ => ?_)
      (fun _ _ => by simp [kiPX_ret, exprExtra, Expr.v0, Expr.v3])
    refine (kiPX_bind_le hw0 _ _ _
      (B₁ := 3090000000 + 870000000 * f.M_on) (B₂ := 0) ?_ fun _ _ => ?_).trans (by omega)
    · let ρ1 : Env (.opt (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) :: PayCtx) :=
        .cons po ρ
      rw [kiPX_compRename hw0 (Γ := PayCtx)
        (Δ := .opt (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) :: PayCtx)
        wkTop3 (shcrInitArmPostKH S f.M_on f.roCap N_s opk) ρ ρ1
        (fun v => by
          dsimp only [PayCtx] at v
          cases v with
          | zero => rfl
          | succ v => cases v with
            | zero => rfl
            | succ v => cases v with
              | zero => rfl
              | succ v => nomatch v)]
      exact kiPX_shcrInitArmPostKH_le hw64 hw192 hw0 hbBits hNs hId opk hρ
    · simp [kiPX_ret, exprExtra, Expr.v0]

private theorem kiPX_shcrAccArmPostKH_some_le {S : Setup} {b : QueryBudget} {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (hbBits : bits (keyIndCoreFuels S b).roCap ≤ 165)
    {N_o : ℕ} (hNo : N_o ≤ 2 ^ 32) (hId : S.N_id ≤ 2 ^ 32) (hRecv : S.N_recv ≤ 2 ^ 32)
    (opk : Bool)
    {ρ : Env (S := pqAtomicSig) [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
                (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty)))),
              shcrKindStTy, (pqKeyIndCodec S).Q]}
    (hρ : EnvLeaf ShcrCap ρ)
    (preOut : (embedTy (.opt Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy)).denote)
    (hpreSc : LeafAll ShcrCap
      (embedTy (.opt Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy)) preOut)
    (mid : (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy).denote)
    (hmidSc : LeafAll ShcrCap
      (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy) mid)
    (hsec : mid.1.length ≤ 72847) :
    kiPX w hw0
      (.bind (roShadowQueryC tlPrimKeyInd (keyIndCoreFuels S b).roCap
          (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
        (.bind (runAt5 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) (accPayToNatE N_o S .v3)
          (mapComp tlPrimKeyInd (shcrAcceptPostRoCH S (keyIndCoreFuels S b).M_on opk)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1)))))))
      (.cons mid (.cons preOut ρ)) ≤
      1695030000 + 432000000 * (keyIndCoreFuels S b).M_on := by
  let AccCtx : List (Ty pqAtomicSig) :=
    [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty)))),
     shcrKindStTy, (pqKeyIndCodec S).Q]
  have hs1 : LeafAll ShcrCap shcrKindStTy (ρ.get (.succ .zero)) :=
    LeafAllWalk.envLeaf_get ShcrCap ρ (.succ .zero) hρ
  refine (kiPX_bind_le hw0 _ _ (.cons mid (.cons preOut ρ))
    (B₁ := 1520000000) (B₂ := 175030000 + 432000000 * (keyIndCoreFuels S b).M_on)
    ?_ fun roOut hro => ?_).trans (by omega)
  · have hRo := kiPX_roShadowQueryC_le hw64 hw0 (keyIndCoreFuels S b).roCap
      (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0) (.cons mid (.cons preOut ρ))
      (shcrRoListAtomicE_exprExtra_zero (.fst .v3) rfl _) rfl rfl
    have hkey : (Expr.fst .v0 : Expr pqAtomicOps _ (PB 192)).eval
        (.cons mid (.cons preOut ρ)) = mid.1 := rfl
    rw [hkey] at hRo
    have hm1 : 63 * mid.1.length + 86 ≤ 4589447 := by omega
    have hm2 : (2 * bits (keyIndCoreFuels S b).roCap) * (63 * mid.1.length + 86) ≤ 330 * 4589447 :=
      Nat.mul_le_mul (by omega) hm1
    exact hRo.trans (by omega)
  · have hroSc := roShadowQueryC_gsupp_shcrCap hro
      (exprOpsB_shcrRoListAtomicE_sc _ rfl) rfl rfl
      (envLeaf_cons hmidSc (envLeaf_cons hpreSc hρ))
    let RoCtx : List (Ty pqAtomicSig) :=
      Ty.prod (drKeyT (ℓ := 0) (Pt := Empty)) (Ty.prod roListAtomicTy roAvlTy) ::
      embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy ::
      embedTy (.opt Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy) ::
      AccCtx
    let ρ_ro : Env RoCtx := Env.cons roOut (.cons mid (.cons preOut ρ))
    have hρ_ro : EnvLeaf ShcrCap ρ_ro :=
      envLeaf_cons hroSc (envLeaf_cons hmidSc (envLeaf_cons hpreSc hρ))
    let pay3 : Expr pqAtomicOps RoCtx _ := accPayToNatE N_o S .v3
    have hpX2 := exprExtra_le_shcrExprW hw64 pay3
      (by simp [pay3, accPayToNatE, aop, exprOpsB, shcrOpB, Expr.v3]; omega)
      hρ_ro
    have hpW2 : shcrExprW pay3 ≤ 30000 := by
      simp [pay3, accPayToNatE, aop, shcrExprW, shcrOpW, Expr.v3]
    refine (kiPX_bind_le hw0 _ _ ρ_ro
      (B₁ := 175030000 + 432000000 * (keyIndCoreFuels S b).M_on) (B₂ := 0)
      ?_ fun _ _ => ?_).trans (by omega)
    · exact kiPX_runAt5_mapComp_le hw64 hw192 hw0 ρ_ro
        (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) pay3
        (shcrAcceptPostRoCH S (keyIndCoreFuels S b).M_on opk)
        (legacyShcrOpB_shcrAcceptPostRoCH S (keyIndCoreFuels S b).M_on opk)
        (legacyQueriesInB_shcrAcceptPostRoCH S (keyIndCoreFuels S b).M_on opk)
        (B_e := 30000) (B_leg := 175000000 + 432000000 * (keyIndCoreFuels S b).M_on)
        rfl rfl rfl rfl (hpX2.1.trans hpW2)
        (envLeaf_cons hroSc.1 (envLeaf_cons hroSc.2.1
          (envLeaf_cons hmidSc (envLeaf_cons hs1.1 (envLeaf_cons hpX2.2 envLeaf_nil)))))
        (shcrCompW_acceptPostRoCH_le S (keyIndCoreFuels S b).M_on opk)
        (by omega)
    · simp [kiPX_ret, exprExtra, Expr.v0, Expr.v1]

set_option linter.unusedSimpArgs false in
private theorem kiPX_shcrAccArmPostKH_le {S : Setup} {b : QueryBudget} {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (hbBits : bits (keyIndCoreFuels S b).roCap ≤ 165)
    {N_o : ℕ} (hNo : N_o ≤ 2 ^ 32) (hId : S.N_id ≤ 2 ^ 32) (hRecv : S.N_recv ≤ 2 ^ 32)
    (opk : Bool)
    {ρ : Env (S := pqAtomicSig) [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
                (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty)))),
              shcrKindStTy, (pqKeyIndCodec S).Q]}
    (hρ : EnvLeaf ShcrCap ρ) :
    kiPX w hw0 (shcrAccArmPostKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap N_o opk) ρ ≤
      3470000000 + 500000000 * (keyIndCoreFuels S b).M_on := by
  let f := keyIndCoreFuels S b
  let AccCtx : List (Ty pqAtomicSig) :=
    [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty)))),
     shcrKindStTy, (pqKeyIndCodec S).Q]
  have hs1 : LeafAll ShcrCap shcrKindStTy (ρ.get (.succ .zero)) :=
    LeafAllWalk.envLeaf_get ShcrCap ρ (.succ .zero) hρ
  have hpayOp : exprOpsB shcrOpB (accPayToNatE N_o S (.v0 : Expr pqAtomicOps AccCtx _)) = true := by
    simp [accPayToNatE, aop, exprOpsB, shcrOpB, Expr.v0]; omega
  obtain ⟨hpX, hpSc⟩ := exprExtra_le_shcrExprW hw64
    (accPayToNatE N_o S (.v0 : Expr pqAtomicOps AccCtx _)) hpayOp hρ
  have hpW : shcrExprW (accPayToNatE N_o S (.v0 : Expr pqAtomicOps AccCtx _)) ≤ 30000 := by
    simp [accPayToNatE, aop, shcrExprW, shcrOpW, Expr.v0]
  unfold shcrAccArmPostKH
  refine (kiPX_bind_le hw0 _ _ ρ
    (B₁ := 1770030000 + 63000000 * f.M_on)
    (B₂ := 1695030000 + 432000000 * f.M_on) ?_ fun preOut hpre => ?_).trans
    (by dsimp only [f]; omega)
  · exact kiPX_runAt2_mapComp_le hw64 hw192 hw0
      (.fst .v1) (accPayToNatE N_o S .v0)
      (shcrAcceptPreRoCH S (keyIndCoreFuels S b).M_on opk)
      (legacyShcrOpB_shcrAcceptPreRoCH S (keyIndCoreFuels S b).M_on opk)
      (legacyQueriesInB_shcrAcceptPreRoCH S (keyIndCoreFuels S b).M_on opk)
      (B_a := 0) (B_b := 30000) (B_leg := 1770000000 + 63000000 * (keyIndCoreFuels S b).M_on)
      (by rfl) (hpX.trans hpW)
      (envLeaf_cons hs1.1 (envLeaf_cons hpSc envLeaf_nil))
      (shcrCompW_acceptPreRoCH_le S (keyIndCoreFuels S b).M_on opk)
      (by dsimp only [f]; omega)
  · obtain ⟨hpreSc, hpreGs⟩ := kiPSupp_runAt2_mapComp_leaf_and_gsupp
      (shcrAcceptPreRoCH S (keyIndCoreFuels S b).M_on opk)
      (legacyShcrOpB_shcrAcceptPreRoCH S (keyIndCoreFuels S b).M_on opk)
      (legacyQueriesInB_shcrAcceptPreRoCH S (keyIndCoreFuels S b).M_on opk)
      rfl hpayOp hρ hpre
    refine kiPX_caseOpt_le hw0 _ _ _ (.cons preOut ρ) rfl
      (fun _ => by
        rw [kiPX_ret]
        exact (exprExtra_sitesNoOp _ rfl _).le.trans (Nat.zero_le _))
      (fun mid hmid => ?_)
    have heq : preOut = some mid := hmid
    have hmidSc : LeafAll ShcrCap
        (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrAccMidTy) mid := by
      rw [heq] at hpreSc; exact hpreSc
    have hsec : mid.1.length ≤ 72847 :=
      coreAcceptPreRoCH_gsupp_len S (keyIndCoreFuels S b).M_on opk _ (mem_set_of_eq heq hpreGs)
    exact kiPX_shcrAccArmPostKH_some_le hw64 hw192 hw0 hbBits hNo hId hRecv opk hρ preOut hpreSc mid hmidSc hsec

set_option linter.unusedSimpArgs false in
private theorem kiPX_shcrRoArmK_le {S : Setup} {w : ℕ} (hw64 : 64 ≤ w) (hw0 : 0 < w)
    (capRo : ℕ) {sec : Bytes} (hsec : sec.length ≤ 116508)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    kiPX w hw0 (shcrRoArmK S capRo) (.cons sec (.cons s (.cons q .nil))) ≤
      14680180 * bits capRo + 5000000 := by
  unfold shcrRoArmK
  refine (kiPX_bind_le hw0 _ _ _
    (B₁ := 14680180 * bits capRo + 5000000) (B₂ := 0) ?_ fun _ _ => ?_).trans (by omega)
  · have hRo := kiPX_roShadowQueryC_le hw64 hw0 capRo
      (shcrRoListAtomicE (.fst .v1)) (.snd .v1) .v0 (.cons sec (.cons s (.cons q .nil)))
      (shcrRoListAtomicE_exprExtra_zero (.fst .v1) rfl _) rfl rfl
    have hkey : (Expr.v0 : Expr pqAtomicOps _ (PB 192)).eval
        (.cons sec (.cons s (.cons q .nil))) = sec := rfl
    rw [hkey] at hRo
    have hm1 : 63 * sec.length + 86 ≤ 7340090 := by omega
    have hm2 : (2 * bits capRo) * (63 * sec.length + 86) ≤ (2 * bits capRo) * 7340090 :=
      Nat.mul_le_mul_left _ hm1
    have hdiv : sec.length / 64 ≤ 1821 := by omega
    exact hRo.trans (by omega)
  · refine (kiPX_bind_le hw0 _ _ _ (B₁ := 0) (B₂ := 0) ?_ fun _ _ => ?_).trans (by omega)
    · rw [kiPX_runAt3]
      simp only [exprExtra, Expr.v0, Expr.v1, Expr.v2, Nat.zero_add]
      exact (exprExtra_sitesNoOp _ rfl _).le
    · simp [kiPX_ret, exprExtra, Expr.v0, Expr.v1]

set_option linter.unusedSimpArgs false in
private theorem finSidToNatExpr_shcrOpB_and_W {S : Setup} (hS : SetupFits32 S) :
    exprOpsB shcrOpB
      (finSidToNatExpr S
        (.v0 : Expr pqAtomicOps [sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] _)) = true ∧
    shcrExprW
      (finSidToNatExpr S
        (.v0 : Expr pqAtomicOps [sidT (ℓ := 0) (Pt := Empty) S, shcrKindStTy, (pqKeyIndCodec S).Q] _)) ≤
      100000 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hS
  refine ⟨?_, ?_⟩
  · simp [finSidToNatExpr, finPairToNatE, finTripleToNatE, aop, exprOpsB, shcrOpB, Expr.v0]; omega
  · simp [finSidToNatExpr, finPairToNatE, finTripleToNatE, aop, shcrExprW, shcrOpW, Expr.v0]

/-- Polymorphic `kiPX` reducer for `dispatchKeyIndQ` keeping all 14 arms abstract so `rw` never touches concrete arm bodies! -/
private theorem kiPX_dispatchKeyIndQ_le {S : Setup} {w : ℕ} (hw0 : 0 < w) {R : Ty pqAtomicSig}
    (s : shcrKindStTy.denote) (t : KeyIndQuery S) (B0 B1 : ℕ)
    (a1 a2 : Comp pqAtomicOps pqPrimIface (.base (.fin S.N_id) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a3 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a4 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a5 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a6 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a7 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a8 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a9 : Comp pqAtomicOps pqPrimIface (sidT (ℓ := 0) (Pt := Empty) S :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a10 : Comp pqAtomicOps pqPrimIface (PB 192 :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a11 : Comp pqAtomicOps pqPrimIface (.unit :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a12 : Comp pqAtomicOps pqPrimIface (sidT (ℓ := 0) (Pt := Empty) S :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a13 : Comp pqAtomicOps pqPrimIface (PB 32 :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (a14 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [shcrKindStTy, (pqKeyIndCodec S).Q]) R)
    (h1 : ∀ u, t = .initPrin u → kiPX w hw0 a1 (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h2 : ∀ u, t = .corruptIK u → kiPX w hw0 a2 (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h3 : ∀ u j, t = .genSPK u j → kiPX w hw0 a3 (.cons (u, j) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h4 : ∀ u j o, t = .genOPK u j o → kiPX w hw0 a4 (.cons (u, (j, o)) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h5 : ∀ u i bu, t = .initiateOPK u i bu → kiPX w hw0 a5 (.cons (u, (i, _root_.ReductionDsl.bundleV bu)) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h6 : ∀ u i bu, t = .initiateNoOPK u i bu → kiPX w hw0 a6 (.cons (u, (i, _root_.ReductionDsl.bundleV bu)) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h7 : ∀ k j o hd, t = .acceptOPK k j o hd → kiPX w hw0 a7 (.cons (k, (j, (o, _root_.ReductionDsl.hdrV hd))) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h8 : ∀ k j l hd, t = .acceptNoOPK k j l hd → kiPX w hw0 a8 (.cons (k, (j, (l, _root_.ReductionDsl.hdrV hd))) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h9 : ∀ sid, t = .testSession sid → kiPX w hw0 a9 (.cons (_root_.ReductionDsl.sidV sid) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h10 : ∀ sec, t = .roQuery sec → kiPX w hw0 a10 (.cons sec (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B1)
    (h11 : t = .revealDhSecrets → kiPX w hw0 a11 (.cons () (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h12 : ∀ sid, t = .revealSessionKey sid → kiPX w hw0 a12 (.cons (_root_.ReductionDsl.sidV sid) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h13 : ∀ sk, t = .registerKey sk → kiPX w hw0 a13 (.cons sk (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0)
    (h14 : ∀ u j, t = .revealSpkSk u j → kiPX w hw0 a14 (.cons (u, j) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ B0) :
    ((keyIndGame S).kind t = 0 →
      kiPX w hw0 (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ B0) ∧
    ((keyIndGame S).kind t = 1 →
      kiPX w hw0 (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ B1) := by
  let wk1_px {Γ' : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface (A :: Γ') R) (a : A.denote) (b0 : B.denote) (ρ' : Env Γ') :
      kiPX w hw0 (compRename wkRen1 c) (.cons a (.cons b0 ρ')) = kiPX w hw0 c (.cons a ρ') :=
    kiPX_compRename hw0 wkRen1 c (.cons a ρ') (.cons a (.cons b0 ρ')) (fun v => by cases v <;> rfl)
  dsimp only [dispatchKeyIndQ]
  cases t <;> (
    first
    | (have ht := h10 _ rfl; refine ⟨(fun hk => by nomatch hk), fun _ => ?_⟩)
    | ((first
        | have ht := h1 _ rfl | have ht := h2 _ rfl | have ht := h3 _ _ rfl
        | have ht := h4 _ _ _ rfl | have ht := h5 _ _ _ rfl | have ht := h6 _ _ _ rfl
        | have ht := h7 _ _ _ _ rfl | have ht := h8 _ _ _ _ rfl | have ht := h9 _ rfl
        | have ht := h11 rfl | have ht := h12 _ rfl | have ht := h13 _ rfl
        | have ht := h14 _ _ rfl);
       refine ⟨fun _ => ?_, fun hk => by nomatch hk⟩)
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc] at ht ⊢
    repeat (rw [kiPX_caseSum]; simp only [exprExtra, Expr.v1, Expr.v0, Expr.eval, Env.get, Sum.elim, Nat.zero_add])
    repeat rw [wk1_px]
    exact ht)

private theorem wrap0_inl_kiPX_le {S : Setup} {w : ℕ} (hw0 : 0 < w)
    {Γ' : List (Ty pqAtomicSig)} {B0 : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ' (.prod ((pqKeyIndCodec S).R) shcrKindStTy))
    (ρ' : Env Γ') {B : ℕ} (hc : kiPX w hw0 c ρ' ≤ B) :
    kiPX w hw0 (.bind c (.ret (.inl .v0 : Expr pqAtomicOps _ (.sum _ B0)))) ρ' ≤ B :=
  (kiPX_bind_le hw0 c _ ρ' (B₁ := B) (B₂ := 0) hc
    (fun _ _ => by simp [kiPX_ret, exprExtra, Expr.v0])).trans (Nat.add_zero B).le

set_option linter.unusedSimpArgs false in
private theorem kiPX_handle_raw_bounds_both {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w) (hnQ : nQ ≤ ramWireMax)
    {s : shcrKindStTy.denote} (hsSc : LeafAll ShcrCap shcrKindStTy s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ nQ) :
    (((keyIndGame S).kind t = 0 →
      kiPX w hw0 (shcr1KeyKindHandlePostCH S b) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        3760000000 + 1120000000 * (keyIndCoreFuels S b).M_on) ∧
     ((keyIndGame S).kind t = 1 →
      kiPX w hw0 (shcr1KeyKindHandlePostCH S b) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        14680180 * bits (keyIndCoreFuels S b).roCap + 5000000)) ∧
    (((keyIndGame S).kind t = 0 →
      kiPX w hw0 (shcr1KeyKindHandlePreCH S b) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        3760000000 + 1120000000 * (keyIndCoreFuels S b).M_on) ∧
     ((keyIndGame S).kind t = 1 →
      kiPX w hw0 (shcr1KeyKindHandlePreCH S b) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        14680180 * bits (keyIndCoreFuels S b).roCap + 5000000)) := by
  let f := keyIndCoreFuels S b
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.setup32
  obtain ⟨hSidOp, hSidW⟩ := finSidToNatExpr_shcrOpB_and_W h.setup32
  rcases shcrCompW_nonSessionArms_le S f.M_on with ⟨w1, w2, w3, w4, w9, w11, w12, w13, w14⟩
  have hqSc := shcrCap_keyIndQ hnQ ht
  have hρ : EnvLeaf ShcrCap (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) :=
    envLeaf_cons hsSc (envLeaf_cons hqSc envLeaf_nil)
  have h1 : ∀ u, t = .initPrin u → kiPX w hw0 (shcrLiftLegArmK S (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on)) (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 3760000000 + 1120000000 * f.M_on :=
    fun _ _ => (kiPX_shcrLiftLeg_le h.hw64 h.hw192 hw0 h.setup32 _ (by simp [aop, exprOpsB, shcrOpB, Expr.v0]; omega) (by simp [aop, shcrExprW, shcrOpW, Expr.v0]) _ (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) w1 (envLeaf_cons (t := .base (.fin S.N_id)) trivial hρ)).trans (by omega)
  have h2 : ∀ u, t = .corruptIK u → kiPX w hw0 (shcrLiftLegArmK S (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on)) (.cons u (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 3760000000 + 1120000000 * f.M_on :=
    fun _ _ => (kiPX_shcrLiftLeg_le h.hw64 h.hw192 hw0 h.setup32 _ (by simp [aop, exprOpsB, shcrOpB, Expr.v0]; omega) (by simp [aop, shcrExprW, shcrOpW, Expr.v0]) _ (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) w2 (envLeaf_cons (t := .base (.fin S.N_id)) trivial hρ)).trans (by omega)
  have h3 : ∀ u j, t = .genSPK u j → kiPX w hw0 (shcrLiftLegArmK S (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S f.M_on)) (.cons (u, j) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 3760000000 + 1120000000 * f.M_on :=
    fun _ _ _ => (kiPX_shcrLiftLeg_le h.hw64 h.hw192 hw0 h.setup32 _ (by simp [finPairToNatE, aop, exprOpsB, shcrOpB, Expr.v0]; omega) (by simp [finPairToNatE, aop, shcrExprW, shcrOpW, Expr.v0]) _ (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) w3 (envLeaf_cons (t := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv))) ⟨trivial, trivial⟩ hρ)).trans (by omega)
  have h4 : ∀ u j o, t = .genOPK u j o → kiPX w hw0 (shcrLiftLegArmK S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on)) (.cons (u, (j, o)) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 3760000000 + 1120000000 * f.M_on :=
    fun _ _ _ _ => (kiPX_shcrLiftLeg_le h.hw64 h.hw192 hw0 h.setup32 _ (by simp [finTripleToNatE, aop, exprOpsB, shcrOpB, Expr.v0]; omega) (by simp [finTripleToNatE, aop, shcrExprW, shcrOpW, Expr.v0]) _ (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) w4 (envLeaf_cons (t := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk)))) ⟨trivial, trivial, trivial⟩ hρ)).trans (by omega)
  have h7 : ∀ k j o hd, t = .acceptOPK k j o hd → kiPX w hw0 (shcrAccArmPostKH S f.M_on f.roCap S.N_opk true) (.cons (k, (j, (o, _root_.ReductionDsl.hdrV hd))) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 3760000000 + 1120000000 * f.M_on :=
    fun _ _ _ hd heq => by
      have hhSc : LeafAll ShcrCap (hdrT (ℓ := 0) (Pt := Empty)) (_root_.ReductionDsl.hdrV hd) := by subst heq; exact hqSc.2.2.2
      exact (kiPX_shcrAccArmPostKH_le h.hw64 h.hw192 hw0 h.bits_roCap_le_165 f3 f1 f2 true (envLeaf_cons (t := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty))))) ⟨trivial, trivial, trivial, hhSc⟩ hρ)).trans (by dsimp only [f]; omega)
  have h8 : ∀ k j l hd, t = .acceptNoOPK k j l hd → kiPX w hw0 (shcrAccArmPostKH S f.M_on f.roCap S.N_no_opk false) (.cons (k, (j, (l, _root_.ReductionDsl.hdrV hd))) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 3760000000 + 1120000000 * f.M_on :=
    fun _ _ _ hd heq => by
      have hhSc : LeafAll ShcrCap (hdrT (ℓ := 0) (Pt := Empty)) (_root_.ReductionDsl.hdrV hd) := by subst heq; exact hqSc.2.2.2
      exact (kiPX_shcrAccArmPostKH_le h.hw64 h.hw192 hw0 h.bits_roCap_le_165 f4 f1 f2 false (envLeaf_cons (t := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty))))) ⟨trivial, trivial, trivial, hhSc⟩ hρ)).trans (by dsimp only [f]; omega)
  have h9 : ∀ sid, t = .testSession sid → kiPX w hw0 (shcrLiftLegArmK S (finSidToNatExpr S .v0) (shcrTestLeg f.M_on)) (.cons (_root_.ReductionDsl.sidV sid) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 3760000000 + 1120000000 * f.M_on :=
    fun sid _ => (kiPX_shcrLiftLeg_le h.hw64 h.hw192 hw0 h.setup32 _ hSidOp hSidW _ (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) w9 (envLeaf_cons (t := sidT (ℓ := 0) (Pt := Empty) S) (by cases sid <;> trivial) hρ)).trans (by omega)
  have h10 : ∀ sec, t = .roQuery sec → kiPX w hw0 (shcrRoArmK S f.roCap) (.cons sec (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 14680180 * bits f.roCap + 5000000 :=
    fun sec heq => kiPX_shcrRoArmK_le h.hw64 hw0 f.roCap (by subst heq; exact keyIndGame_roQuery_len_le_wireMax hnQ ht) s _
  have h11 : t = .revealDhSecrets → kiPX w hw0 (shcrLiftLegArmK S .unit (shcrRevDhLeg f.M_on)) (.cons () (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 3760000000 + 1120000000 * f.M_on :=
    fun _ => (kiPX_shcrLiftLeg_le h.hw64 h.hw192 hw0 h.setup32 _ rfl (by simp [shcrExprW]) _ (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) w11 (envLeaf_cons (t := .unit) trivial hρ)).trans (by omega)
  have h12 : ∀ sid, t = .revealSessionKey sid → kiPX w hw0 (shcrLiftLegArmK S (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on)) (.cons (_root_.ReductionDsl.sidV sid) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 3760000000 + 1120000000 * f.M_on :=
    fun sid _ => (kiPX_shcrLiftLeg_le h.hw64 h.hw192 hw0 h.setup32 _ hSidOp hSidW _ (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) w12 (envLeaf_cons (t := sidT (ℓ := 0) (Pt := Empty) S) (by cases sid <;> trivial) hρ)).trans (by omega)
  have h13 : ∀ sk, t = .registerKey sk → kiPX w hw0 (shcrLiftLegArmK S .v0 shcrRegKeyLeg) (.cons sk (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 3760000000 + 1120000000 * f.M_on :=
    fun sk heq => (kiPX_shcrLiftLeg_le h.hw64 h.hw192 hw0 h.setup32 _ rfl (by simp [shcrExprW, Expr.v0]) _ (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) w13 (envLeaf_cons (t := PB 32) (by subst heq; exact hqSc) hρ)).trans (by omega)
  have h14 : ∀ u j, t = .revealSpkSk u j → kiPX w hw0 (shcrLiftLegArmK S (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on)) (.cons (u, j) (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ≤ 3760000000 + 1120000000 * f.M_on :=
    fun _ _ _ => (kiPX_shcrLiftLeg_le h.hw64 h.hw192 hw0 h.setup32 _ (by simp [finPairToNatE, aop, exprOpsB, shcrOpB, Expr.v0]; omega) (by simp [finPairToNatE, aop, shcrExprW, shcrOpW, Expr.v0]) _ (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) w14 (envLeaf_cons (t := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv))) ⟨trivial, trivial⟩ hρ)).trans (by omega)
  refine ⟨?_, ?_⟩
  · unfold shcr1KeyKindHandlePostCH shcrKindHandlePostCH; dsimp only [↓reduceIte]
    exact kiPX_dispatchKeyIndQ_le hw0 s t (3760000000 + 1120000000 * f.M_on) (14680180 * bits f.roCap + 5000000)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4
      (fun _ _ bu heq => (kiPX_shcrInitArmPostKH_le h.hw64 h.hw192 hw0 h.bits_roCap_le_165 f5 f1 true
        (envLeaf_cons (t := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty)))) ⟨trivial, trivial, by subst heq; exact hqSc.2.2⟩ hρ)).trans (by dsimp only [f]; omega))
      (fun _ _ bu heq => (kiPX_shcrInitArmPostKH_le h.hw64 h.hw192 hw0 h.bits_roCap_le_165 f6 f1 false
        (envLeaf_cons (t := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty)))) ⟨trivial, trivial, by subst heq; exact hqSc.2.2⟩ hρ)).trans (by dsimp only [f]; omega))
      h7 h8 h9 h10 h11 h12 h13 h14
  · unfold shcr1KeyKindHandlePreCH shcrKindHandlePreCH; dsimp only [↓reduceIte]
    exact kiPX_dispatchKeyIndQ_le hw0 s t (3760000000 + 1120000000 * f.M_on) (14680180 * bits f.roCap + 5000000)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun u hq => wrap0_inl_kiPX_le hw0 _ _ (h1 u hq)) (fun u hq => wrap0_inl_kiPX_le hw0 _ _ (h2 u hq))
      (fun u j hq => wrap0_inl_kiPX_le hw0 _ _ (h3 u j hq)) (fun u j o hq => wrap0_inl_kiPX_le hw0 _ _ (h4 u j o hq))
      (fun _ _ bu heq => (kiPX_shcrInitArmPreKH_le h.hw64 h.hw192 hw0 h.bits_roCap_le_165 f5 f1 true
        (envLeaf_cons (t := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty)))) ⟨trivial, trivial, by subst heq; exact hqSc.2.2⟩ hρ)).trans (by dsimp only [f]; omega))
      (fun _ _ bu heq => (kiPX_shcrInitArmPreKH_le h.hw64 h.hw192 hw0 h.bits_roCap_le_165 f6 f1 false
        (envLeaf_cons (t := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty)))) ⟨trivial, trivial, by subst heq; exact hqSc.2.2⟩ hρ)).trans (by dsimp only [f]; omega))
      (fun k j o hd hq => wrap0_inl_kiPX_le hw0 _ _ (h7 k j o hd hq)) (fun k j l hd hq => wrap0_inl_kiPX_le hw0 _ _ (h8 k j l hd hq))
      (fun sid hq => wrap0_inl_kiPX_le hw0 _ _ (h9 sid hq)) (fun sec hq => wrap0_inl_kiPX_le hw0 _ _ (h10 sec hq))
      (fun hq => wrap0_inl_kiPX_le hw0 _ _ (h11 hq)) (fun sid hq => wrap0_inl_kiPX_le hw0 _ _ (h12 sid hq))
      (fun sk hq => wrap0_inl_kiPX_le hw0 _ _ (h13 sk hq)) (fun u j hq => wrap0_inl_kiPX_le hw0 _ _ (h14 u j hq))

private theorem costAtS_wkRen1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ' : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I (A :: Γ') R) (x : A.denote) (y : B.denote) (ρ : Env Γ') :
    costAtS (compRename (fun {a} => @Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1 Γ' A B a) c)
      (.cons x (.cons y ρ)) = costAtS c (.cons x ρ) :=
  AutoPqCanonMiscRen.compRename_costAtS _ c (.cons x ρ) (.cons x (.cons y ρ))
    (fun v => by cases v <;> rfl)

private theorem dispatchKeyIndQ_ro_costAtS_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {A R : Ty pqAtomicSig} (st : A.denote) (sec : List UInt8)
    (onInitPrin  : Comp pqAtomicOps I (.base (.fin S.N_id) :: [A, (pqKeyIndCodec S).Q]) R)
    (onCorrupt   : Comp pqAtomicOps I (.base (.fin S.N_id) :: [A, (pqKeyIndCodec S).Q]) R)
    (onGenSpk    : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [A, (pqKeyIndCodec S).Q]) R)
    (onGenOpk    : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: [A, (pqKeyIndCodec S).Q]) R)
    (onInitOpk   : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: [A, (pqKeyIndCodec S).Q]) R)
    (onInitNoOpk : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: [A, (pqKeyIndCodec S).Q]) R)
    (onAccOpk    : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: [A, (pqKeyIndCodec S).Q]) R)
    (onAccNoOpk  : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: [A, (pqKeyIndCodec S).Q]) R)
    (onTest      : Comp pqAtomicOps I (sidT (ℓ := 0) (Pt := Empty) S :: [A, (pqKeyIndCodec S).Q]) R)
    (onRo        : Comp pqAtomicOps I (PB 192 :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevDh     : Comp pqAtomicOps I (.unit :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevSess   : Comp pqAtomicOps I (sidT (ℓ := 0) (Pt := Empty) S :: [A, (pqKeyIndCodec S).Q]) R)
    (onRegKey    : Comp pqAtomicOps I (PB 32 :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevSpk    : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [A, (pqKeyIndCodec S).Q]) R) :
    costAtS onRo (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) ≤
      costAtS (dispatchKeyIndQ S .v1 onInitPrin onCorrupt onGenSpk onGenOpk onInitOpk onInitNoOpk
        onAccOpk onAccNoOpk onTest onRo onRevDh onRevSess onRegKey onRevSpk)
          (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) := by
  have hDisp : Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS
      (dispatchKeyIndQ S .v1 onInitPrin onCorrupt onGenSpk onGenOpk onInitOpk onInitNoOpk
        onAccOpk onAccNoOpk onTest onRo onRevDh onRevSess onRegKey onRevSpk)
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) 20 _ _ :=
    Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS.caseSum_inr rfl <|
    Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS.caseSum_inr rfl <|
    Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS.caseSum_inr rfl <|
    Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS.caseSum_inr rfl <|
    Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS.caseSum_inr rfl <|
    Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS.caseSum_inr rfl <|
    Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS.caseSum_inr rfl <|
    Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS.caseSum_inr rfl <|
    Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS.caseSum_inr rfl <|
    Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS.caseSum_inl rfl
      (Computational.Proofs.WordRAM.Form1.GenOKCAt.DispatchesToS.refl _ _)
  rw [Computational.Proofs.WordRAM.Form1.GenOKCAt.costAtS_eq_of_dispatchesToS hDisp]
  simp only [costAtS_wkRen1]
  exact Nat.le_add_right _ 20

private theorem costAtS_bind_none_ge {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ a) (k : Comp pqAtomicOps I (a :: Γ) b) (ρ : Env Γ)
    (h : c.pureEval? ρ = none) :
    k.cost ≤ costAtS (.bind c k) ρ := by
  dsimp only [costAtS]; rw [h]; dsimp only; omega

private theorem roShadowQueryC_costAtS_ge (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) :
    3000 * bits cap ≤ costAtS (roShadowQueryC tlPrimKeyInd cap roListE tblE secE) ρ := by
  have hNone : ∀ {Γ1 : List (Ty pqAtomicSig)} (tE : Expr pqAtomicOps Γ1 roAvlTy)
      (kE : Expr pqAtomicOps Γ1 (B 192)) (ρ1 : Env Γ1),
      (avlSearchB192C (I := pqPrimIface) cap tE kE).pureEval? ρ1 = none := fun _ _ _ => rfl
  have hOpt : ∀ {Γ' a b} (e : Expr pqAtomicOps Γ' (.opt a)) (n : Comp pqAtomicOps pqPrimIface Γ' b) (s : Comp pqAtomicOps pqPrimIface (a :: Γ') b), n.cost ≤ (Comp.caseOpt e n s).cost := fun _ _ _ => by dsimp only [Comp.cost]; omega
  have hBR : ∀ {Γ' a b} (c : Comp pqAtomicOps pqPrimIface Γ' a) (k : Comp pqAtomicOps pqPrimIface (a :: Γ') b), k.cost ≤ (Comp.bind c k).cost := fun _ _ => by dsimp only [Comp.cost]; omega
  have hBL : ∀ {Γ' a b} (c : Comp pqAtomicOps pqPrimIface Γ' a) (k : Comp pqAtomicOps pqPrimIface (a :: Γ') b), c.cost ≤ (Comp.bind c k).cost := fun _ _ => by dsimp only [Comp.cost]; omega
  have hFM : ∀ {Γ' a b} (n : ℕ) (l : Expr pqAtomicOps Γ' (.list a)) (z : Expr pqAtomicOps Γ' b) (e : Expr pqAtomicOps (a :: b :: Γ') b), n * e.cost ≤ (Comp.foldM (I := pqPrimIface) n l z (.ret e)).cost := fun n _ _ e => by
    dsimp only [Comp.cost]; have := Nat.mul_le_mul_left n (show e.cost ≤ e.cost + 1 + 1 by omega); omega
  dsimp only [roShadowQueryC]
  refine le_trans ?_ (AutoPqCanonMiscRen.costAtS_bind_ret_ge _ _ _)
  refine le_trans ?_ (costAtS_bind_none_ge _ _ _ (hNone _ _ _))
  refine le_trans ?_ (hOpt _ _ _)
  refine le_trans ?_ (hBR _ _)
  refine le_trans ?_ (hBL _ _)
  unfold avlInsertAtPathC avlHeightCap
  refine le_trans ?_ (hBR _ _)
  refine le_trans ?_ (hBR _ _)
  refine le_trans ?_ (hBL _ _)
  refine le_trans ?_ (hFM _ _ _ _)
  generalize hC : (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlRebalanceStepE Expr.v0 Expr.v1).cost = C
  have hCge : 1500 ≤ C := by
    rw [← hC]
    simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlRebalanceStepE,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.nodeHeightE,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.mkShapeNodeE,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.joinHeightE,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.maxNatE,
      Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    omega
  have hm := Nat.mul_le_mul_left (2 * bits cap) hCge
  omega

private theorem cOff_ge_roCap (S : Setup) (b : QueryBudget) (s : shcrKindStTy.denote) :
    3000 * bits (keyIndCoreFuels S b).roCap ≤ (canonKeyIndSplitNums S b).shcr.cOff := by
  have heq : (canonKeyIndSplitNums S b).shcr.cOff =
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts.shcrKeyInd1KeyKindAtomicProgH_splitCert S b).cOff := rfl
  have hcert := (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts.shcrKeyInd1KeyKindAtomicProgH_splitCert S b).post_off_le
    s (.roQuery []) rfl
  rw [← heq] at hcert
  dsimp only [shcrKeyInd1KeyKindAtomicProgH] at hcert
  unfold shcr1KeyKindHandlePostCH shcrKindHandlePostCH at hcert
  dsimp only at hcert
  refine le_trans ?_ (le_trans (dispatchKeyIndQ_ro_costAtS_ge S s [] _ _ _ _ _ _ _ _ _ _ _ _ _ _) hcert)
  have hbind : costAtS (roShadowQueryC tlPrimKeyInd (keyIndCoreFuels S b).roCap
        (shcrRoListAtomicE (.fst .v1)) (.snd .v1) .v0)
      (.cons [] (.cons s (.cons ((pqKeyIndCodec S).qenc (.roQuery [])) .nil))) ≤
      costAtS (shcrRoArmK S (keyIndCoreFuels S b).roCap)
      (.cons [] (.cons s (.cons ((pqKeyIndCodec S).qenc (.roQuery [])) .nil))) := by
    dsimp only [shcrRoArmK, costAtS]; omega
  exact le_trans (roShadowQueryC_costAtS_ge _ _ _ _ _) hbind

private theorem kiShcr_exactX_and_tB_gen {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) {R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (kiPrJ w (kiShcr_hw0 h.hw64)) [shcrKindStTy, (pqKeyIndCodec S).Q] R)
    {s : shcrKindStTy.denote} {t : KeyIndQuery S} (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) {B : ℕ}
    (hB : B = 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hraw : ((keyIndGame S).kind t = 0 →
      exactX (I := kiPrJ w (kiShcr_hw0 h.hw64)) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
        (pqECNatAuthPrim w (kiShcr_hw0 h.hw64) keyIndAnsCap) c (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        3760000000 + 1120000000 * (keyIndCoreFuels S b).M_on) ∧
      ((keyIndGame S).kind t = 1 →
      exactX (I := kiPrJ w (kiShcr_hw0 h.hw64)) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
        (pqECNatAuthPrim w (kiShcr_hw0 h.hw64) keyIndAnsCap) c (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        14680180 * bits (keyIndCoreFuels S b).roCap + 5000000))
    (hc0 : keyIndQueryKind t = 0 → 35 * costAtS c (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ 1925 * (canonKeyIndSplitNums S b).shcr.cOn)
    (hc1 : keyIndQueryKind t = 1 → 35 * costAtS c (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ 1925 * (canonKeyIndSplitNums S b).shcr.cOff) :
    exactX (I := kiPrJ w (kiShcr_hw0 h.hw64)) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w (kiShcr_hw0 h.hw64) keyIndAnsCap) c (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ B ∧
    35 * costAtS c (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := kiPrJ w (kiShcr_hw0 h.hw64)) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
        (pqECNatAuthPrim w (kiShcr_hw0 h.hw64) keyIndAnsCap) c (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      kiShcrBodyTB S b kk := by
  have hbBits := h.bits_roCap_le_165
  have hmLe : (keyIndCoreFuels S b).M_on ≤ b.q_total := Nat.min_le_right _ _
  have hmEq : (keyIndCoreFuels S b).M_on = keyIndKindCounts b 0 := rfl
  fin_cases kk
  · have hk0 : (keyIndGame S).kind t = 0 := hkind
    have hx0 := hraw.1 hk0
    have h0 := hc0 (Fin.ext hk0)
    refine ⟨hx0.trans (by omega), (Nat.add_le_add h0 hx0).trans ?_⟩
    simp only [kiShcrBodyTB, ↓reduceIte]; rw [hmEq]; omega
  · have hk1 : (keyIndGame S).kind t = 1 := hkind
    have hx1 := hraw.2 hk1
    have h1 := hc1 (Fin.ext hk1)
    have hOff := cOff_ge_roCap S b s
    refine ⟨hx1.trans (by omega), (Nat.add_le_add h1 hx1).trans ?_⟩
    dsimp only [kiShcrBodyTB]; simp only [Nat.one_ne_zero, ↓reduceIte]; omega

/-- **5/6 (`handlePre`): `exactX ≤ F.shcrXP` AND `35 * costAtS + exactX ≤ kiShcrBodyTB S b kk`.** -/
theorem kiShcr_exactX_and_tB_pre {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ ramWireMax)
    {s : shcrKindStTy.denote} (hsSc : LeafAll ShcrCap shcrKindStTy s)
    {t : KeyIndQuery S} (kk : Fin 2) (hkind : (keyIndGame S).kind t = kk.val)
    (ht : ((keyIndGame S).encQ t).length ≤ nQ) :
    exactX (I := kiPrJ w (kiShcr_hw0 h.hw64)) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w (kiShcr_hw0 h.hw64) keyIndAnsCap)
      (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).handlePre
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        (canonKeyIndHeadlineFuels S b n).shcrXP ∧
    35 * costAtS (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).handlePre
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := kiPrJ w (kiShcr_hw0 h.hw64)) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
        (pqECNatAuthPrim w (kiShcr_hw0 h.hw64) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).handlePre
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      kiShcrBodyTB S b kk := by
  have hraw := (kiPX_handle_raw_bounds_both h (kiShcr_hw0 h.hw64) hnQ hsSc ht).2
  have hcost := canonKiShcrHR2_costAtS_le S b w (kiShcr_hw0 h.hw64) s t
  exact kiShcr_exactX_and_tB_gen h (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).handlePre kk hkind rfl
    ⟨fun hk => by rw [canonKiShcrHR2_pre_eq]; exact hraw.1 hk,
     fun hk => by rw [canonKiShcrHR2_pre_eq]; exact hraw.2 hk⟩
    (fun hk => (hcost.1 hk).1) (fun hk => (hcost.2 hk).1)

/-- **6/6 (`handlePost`): `exactX ≤ F.shcrXO` AND `35 * costAtS + exactX ≤ kiShcrBodyTB S b kk`.** -/
theorem kiShcr_exactX_and_tB_post {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ ramWireMax)
    {s : shcrKindStTy.denote} (hsSc : LeafAll ShcrCap shcrKindStTy s)
    {t : KeyIndQuery S} (kk : Fin 2) (hkind : (keyIndGame S).kind t = kk.val)
    (ht : ((keyIndGame S).encQ t).length ≤ nQ) :
    exactX (I := kiPrJ w (kiShcr_hw0 h.hw64)) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w (kiShcr_hw0 h.hw64) keyIndAnsCap)
      (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).handlePost
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        (canonKeyIndHeadlineFuels S b n).shcrXO ∧
    35 * costAtS (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).handlePost
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := kiPrJ w (kiShcr_hw0 h.hw64)) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
        (pqECNatAuthPrim w (kiShcr_hw0 h.hw64) keyIndAnsCap)
        (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).handlePost
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      kiShcrBodyTB S b kk := by
  have hraw := (kiPX_handle_raw_bounds_both h (kiShcr_hw0 h.hw64) hnQ hsSc ht).1
  have hcost := canonKiShcrHR2_costAtS_le S b w (kiShcr_hw0 h.hw64) s t
  exact kiShcr_exactX_and_tB_gen h (canonKiShcrHR2 S b w (kiShcr_hw0 h.hw64)).handlePost kk hkind rfl
    ⟨fun hk => by rw [canonKiShcrHR2_post_eq]; exact hraw.1 hk,
     fun hk => by rw [canonKiShcrHR2_post_eq]; exact hraw.2 hk⟩
    (fun hk => (hcost.1 hk).2) (fun hk => (hcost.2 hk).2)

end ExactXEngine

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrExactXPhases
