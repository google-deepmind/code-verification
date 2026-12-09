/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostAlg.CompSites
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSendH
import Computational.Proofs.WordRAM.Form1.PqTagCapAuth
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhSend
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightLink
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosedD
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhFitsSide
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonNoDh
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReachN
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespStep
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMid
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidNq
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidQFit
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidStepFin
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepNK1Asm
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhDX
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Session.LiftCompile

/-!
# Closed Audit-M5 Word-RAM Certificate for `Auth.gdhSend` (`AuthM5GdhSendCert`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Closes **Arm 3 / 10 (`gdhSend`)**: `authM5GdhSendCert_closed (S : Setup) : AuthM5GdhSendCert S`.

Because `a1g2SendKindProgH` shares `σ`, `handle`, and `finish` definitionally (`rfl`) with
`a1g2KindProgH` and has `(a1g2SendKindInit S b).cost ≤ (a1g2KindInit S b).cost`, every `handle`
and `finish` theorem (`auTGdh_step_core`, `auTGdh_fin_core`, `AuTGdhReach2`, `AuTGdhHonestSt`,
`AuTGdhPosCanon32`, `auTGdhXStepN_holds`, `auTGdhHonestReachN`, `localCanonAuTGdh_{handle,finish}_*`)
is reused verbatim; this module proves only the 0-query `a1g2SendKindInit` counterparts and
assembles `AuthM5GdhSendCert S`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhSendCert

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit Fits OracleRAMTransducer RAMCfg RAMKindBudget
  RAMMacros RAMSnapshot ShortAnsAt ramRunPhase)
open _root_.ReductionDsl (Comp CostedReduction Env Expr PB Ty Var isGameQuery onGame pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes PrimBaseSpec QueryBudget Setup
  authSpec gdhPrimQueryBudget isDdhChalQuery isPrimQuery isSigChalQuery primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authChalIfacePrimQueryWeight authGdhQueryBudget authKindCounts
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin gdhWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (a1g2SendInitDsl authAdv_gameBound
  authAdv_sessionBound_on bernoulliRatioC fgInitSend2Dsl isAuthSessionQ sampleRoleSend2C
  sampleSpkPair2C)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (exprWork_le_opCharge opCharge)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy mapComp mapExpr tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
  (a1g2KindHandleH_eval_NS a1g2KindHandleH_primQueries_le a1g2KindHandleNS_primQueries_le
   pqAuthSigAndDdhIface_fwdU_primBound pqAuthSigAndDdhIface_primW_hw split_arith_kind)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (a1g_split_prim_eq_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
  (a1g2KindHandleH_of_init_ddhBounded a1g2KindHandleH_of_init_sigBounded)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
  (pqxdhAuth1KeyKind_gdhSend_bounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2KindInit a1g2ShadowStTy emptyFgAuthShadowAuxE fgAuthShadowAuxTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
  (a1g2KindFinish_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindHandleH a1g2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
  (a1g2SendKindInit a1g2SendKindInit_cost_le_kindInit a1g2SendKindInit_ddh_eq
   a1g2SendKindInit_prim_eq a1g2SendKindInit_sig_eq a1g2SendKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSendH
  (a1g2SendKindProgH a1g2SendKindProgH_elim)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB compOps_of_compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit compileRedB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX exprExtra_eq_exprWork)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp numRegs
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (compFitsW_rename wireEval_rename)
open Computational.Proofs.WordRAM.Compile.Phase (InOK fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_opTableOKSize_opB
  pqAuthMFOpB pqAuthMFOpB_of_pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhSend (a1g2SendH_inRange authM5GdhSendRedOf
  auth_gdhSend_rawStats canonAuTGdhSendNatRCG canonAuTGdhSendR)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (unitSer_t)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosedD (auTGdhDynReachN fits_drop_zero_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuTGdhStOK AuTruncArgLen auGdhInShp
  auGdhStShp auTGdhAns auTGdhD auTGdhN0 auTGdhShortAns compFitsW_canonKiTruncReSamp_authG
  exists_bigW gsupp_canonKiTruncReSamp_authG pqBaseSampFn_support_subsetG valLev_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhFitsSide (auTGdh_fits_of_side)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth pbSer)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonest (AuTGdhHonestSt auGdhHonStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (auTGdh_honPres_side_hon
  hw0_of_side le_authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReachN (auTGdh_honRespLenN)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit (PostOK auGdh_envLevCapOk_init
  auGdh_envLev_init gdhA postOK_bernBlock postOK_bind postOK_letExpr postOK_of_gen
  wireEval_clampPhase1_clamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound (compDelta_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2 (AuTGdhReach2 forall_and_of)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespStep (auGdhTightStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (AuthGdhSideNoWireMax
  localCanonAuTGdhR_eq_canonAuTGdhR unboundedAuthSide_toNoWireMax wireEval_isQueryBoundP_nq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCaps (au_tgdh_queryCaps_of_ans_of)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost (canonKiTrunc_pqAuthEMFG_redGenOK1HT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp (AuSigDdhShortDom auTGdhDelta0
  auTGdhDelta1 auTGdhDeltaInit auTGdhHm auTGdh_compXB_exactX auTGdh_hp2Kind_add_fin_le_hm
  auTGdh_layoutOK authSigDdhDomShort_of_not_var auSigDdhShortDom_of_not_var
  canonAuTGdhR_finish_compQFit_of canonAuTGdhR_handle_kind1_compQFit_of gsupp_mem_pure
  inOK_pqCanonHB_of_len_le pbPairLay_ndesSlopeTD_le phaseOKG_mono_rel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit (gdhInHonest_cIn_len_le
  gdhWire_cIn_bytes_le local_opX_pbytesTakeK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidNq (localCanonAuTGdh_finish_nq_le
  localCanonAuTGdh_handle_noDhSecrets localCanonAuTGdh_handle_nq_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidQFit (auSigDdh_hAns_shortDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidStepFin (auTGdh_fin_core
  auTGdh_step_core)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimRes (advGameBounded_to_kindBounds
  answersIn_implA_mono arm1HonestLeaves_cast_tr arm1PhaseLeaves_cast_tr auTGdhHonestLeaves_of_R_rc
  auTGdhPhaseLeaves_of_R_rc canonDom1_auTGdh_of_R canonDom1_congr compileRedB_congr_hw
  kernelSim1_congr_hw noDh_cast_R nq_fin_cast_R nq_step_cast_R pqBaseSampFn_proof_irrel
  primShortAns_to_auTGdhShortAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepNK1Asm (auTGdhXStepN_holds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase (authM5_gdh_adv_eq
  kernel_eq_phasesR_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5GdhSendCert authM5_res1_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigQArgInv BLen CheckPostGen
  EnvLevShp NatLN TyLev ValLev auAuthSigDdhCapG_canon_eq checkCompPost compDelta compLNOk
  sumCapsComp tyLevConst)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhDX (AuTGdhPosCanon32 cShpOK_emptyAux
  cShpOK_emptySim_mapExpr gsupp_canonAuTruncC_bind gsupp_canonAuTruncC_clampPhase1
  gsupp_canonAuTruncC_ret)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX (CShpOK auSigDdhRawAns
  gsupp_reSampC_sigDdh)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk (auxShp gdhStShp simShp)
open Computational.Proofs.WordRAM.Form1.PqTagCapAuth (a1g2H_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuKiTruncC_cost_le canonAuTGdhR
  canonAuTruncC canonAuTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (canonAuthHeadlineRedsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp pqAuthSigDdhWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (exactX_bind_ret exactX_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (exprFitsW_truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds isGameKind0B
  isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded clampFixedBounded_gdh
  clampFixedE clampFixedE_eval clampFixedVal clampFixedVal_bounded clampFixedVal_eq_self clampIn1
  clampPhase1 needsClamp reSampC_compRename redOpsB_pqAuthMFOpB_clampIn1 redQueriesIn_clampIn1
  renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (a1g2H_handleCost_le_RAM authNIO_ge_n
  canonAuthNatFuels natRC_all_fuels_ok_offOn stepCostBudgetRAM_floor)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums canonAuthSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1HonestLeaves Arm1PhaseLeaves
  arm1ChainHonest_of_leaves canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (compOpsB_reSampC compSum_reSampC_eq
  exactX_le_compSum_noQ kiCw kiLitOpB kiLitOpB_pqMFOpB mapQueryComp_eq_self_of_noQB noQB
  noQB_reSampC pqSz_le_kiLitSz queriesIn_false_of_noQB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (a1g2H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (authKindCounts_le_q_total pqCanonQFix
  pqCanonQKind pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (natInit_phaseOKG_and_touched_at
  pqCanonFB pqCanonHB pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK pqCanonTSMax
  wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auAuthSigDdhCapG_le
  nativeAnsAG pqECNatAuthSigDdhCapG pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  GdhInHonest SigDdhAnsHonest UnboundedAuthSide authNIO gdhChalPreds pqChalAnsBudget)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_pbPair unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind hp2Kind_zero)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (pbPairLay pbPair_layEnc pbPair_layOK
  unitSer valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)

/-! ## §1. Transducer Definition -/

/-- Canonical Audit-M5 Arm 3 (`gdhSend`) macro-free Word-RAM transducer. -/
private def authM5GdhSendRed (S : Setup) (b : QueryBudget) (w n : ℕ) : OracleRAMTransducer :=
  if hw : 64 ≤ w then
    authM5GdhSendRedOf S b hw n (canonAuthHeadlineFuels S b n)
  else
    (canonAuthHeadlineRedsT S b w n).gdh

private theorem authM5GdhSendRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    authM5GdhSendRed S b w n = authM5GdhSendRedOf S b hw n (canonAuthHeadlineFuels S b n) := by
  simp only [authM5GdhSendRed, hw, ↓reduceDIte]

private theorem authM5GdhSendRed_at_hw0 (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw0 : 0 < w) (n : ℕ) :
    authM5GdhSendRed S b w n =
      withKindFuels
        (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
          (canonAuTGdhSendR S b w hw0)
          (canonAuTGdhSendNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)))
        (canonAuthHeadlineFuels S b n).gdhKs := by
  rw [authM5GdhSendRed_of_ge64 S b hw64 n]
  exact compileRedB_congr_hw
    (fun h => pqECNatAuthSigDdhCapG w h authAnsCap)
    (fun h => canonAuTGdhSendR S b w h)
    (canonAuTGdhSendNatRCG S b hw64 n (canonAuthHeadlineFuels S b n))
    (canonAuthHeadlineFuels S b n).gdhKs
    _ hw0

/-! ## §2. `a1g2SendKindInit` Static Certs (`noQB`, `kiLitOpB`, `compSum`, `pqAuthMFOpB`, Fuels) -/

private def sendAuW (w : ℕ) (hw : 0 < w) : SiteW pqAtomicOps (kiSdJ w hw) :=
  ⟨fun e => opCharge kiCw e, fun _ => 6, fun _ => 0⟩

private def sendAuW0 : SiteW pqAtomicOps pqAuthSigAndDdhIface :=
  ⟨fun e => opCharge kiCw e, fun _ => 6, fun _ => 0⟩

private theorem sendAuW_hec (w : ℕ) (hw : 64 ≤ w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) (he : ExprOps (fun o => kiLitOpB o = true) e) :
    exprExtra (pqAuthEMF w) e ρ ≤ (sendAuW w (by omega)).e e := by
  rw [exprExtra_eq_exprWork]
  refine exprWork_le_opCharge e ρ ?_
  refine Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp (fun o x ho => ?_) e ρ
    (exprCalls_of_exprOps e he ρ)
  have h1 := pqAuthEMF_opTableOKSize_opB w hw o
    (pqAuthMFOpB_of_pqMFOpB (kiLitOpB_pqMFOpB o ho)) x
  have h2 := pqSz_le_kiLitSz w o ho x
  simp only [kiCw]
  exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)

private theorem sendAuExactX_le_of_sampX (w : ℕ) (hw : 64 ≤ w) (hw0 : 0 < w)
    (A : AnsPred (kiSdJ w hw0)) (EC : ExtCodeC pqAtomicOps (kiSdJ w hw0))
    (hEC : ∀ s x, EC.sampX s x ≤ 6)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiSdJ w hw0) Γ t)
    (hq : noQB cm = true) (hO : compOpsB kiLitOpB cm = true) (ρ : Env Γ) :
    exactX A (pqAuthEMF w) EC cm ρ ≤ compSum (sendAuW w hw0) cm := by
  cases Subsingleton.elim hw0 (by omega)
  exact exactX_le_compSum_noQ _ _ _ _ (fun e _ => ExprOps (fun o => kiLitOpB o = true) e)
    (fun e ρ he => sendAuW_hec w hw e ρ he)
    (fun s _ _ _ _ => hEC s _)
    cm (queriesIn_false_of_noQB cm hq) ρ (sitesOK_of_compOps _ cm (compOps_of_compOpsB _ cm hO) ρ)

private theorem noQB_compRename_local {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    noQB (compRename ξ c) = noQB c := by
  induction c generalizing Δ <;> simp [compRename, noQB, *]

section SendInitCerts

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh
  Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx
  Computational.Proofs.SignalPqxdh.AtomicLift.embedTy

private theorem sampleRoleSend2C_certs (S : Setup) :
    let c := mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (sampleRoleSend2C S
          (Δ := [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])))
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum sendAuW0 c ≤ 100 := by
  dsimp only
  simp only [sampleRoleSend2C, bernoulliRatioC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals refine ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
    Nat.le_of_ble_eq_true (by as_aux_lemma => kernel_rfl)⟩

private theorem sampleSpkPair2C_certs' (S : Setup) :
    let c := mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (sampleSpkPair2C S
          (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty,
            .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])))
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum sendAuW0 c ≤ 30 := by
  dsimp only
  simp only [sampleSpkPair2C, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  split <;> refine ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
    Nat.le_of_ble_eq_true (by as_aux_lemma => kernel_rfl)⟩

private theorem auxRet_certs' :
    let c : Comp pqAtomicOps pqAuthSigAndDdhIface
      [.prod .unit (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2StTy),
       .prod (PB 32) (PB 32)]
      (.prod .unit a1g2ShadowStTy) :=
      .ret (.pair (.fst .v0) (.pair (.snd .v0) emptyFgAuthShadowAuxE))
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum sendAuW0 c ≤ 1900000 := by
  refine ⟨rfl, by as_aux_lemma => kernel_rfl, Nat.le_of_ble_eq_true (by as_aux_lemma => kernel_rfl)⟩

private theorem fgInitTail_certs' :
    let roleV : Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty,
        .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty := .vz
    let spkV : Var [.opt (.prod .nat .nat),
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty,
        .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]
      (.opt (.prod .nat .nat)) := .vz
    let c := mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
          (_root_.ReductionDsl.Comp.sampleBoolC (Γ := [
            .opt (.prod .nat .nat),
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty,
            .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]))
          fun secb =>
            .ret (.pair .litUnit (.pair
              (.pair (.fst (.var (.vs (.vs (.vs .vz)))))
                (.pair (.snd (.var (.vs (.vs (.vs .vz)))))
                  (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v roleV)
                    (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v spkV))))
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptySimE
                (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v secb))))))
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum sendAuW0 c ≤ 50000 := by
  refine ⟨rfl, by as_aux_lemma => kernel_rfl, Nat.le_of_ble_eq_true (by as_aux_lemma => kernel_rfl)⟩

private theorem liftGdhComp_bind' {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {τ₁ τ₂ : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (a : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ τ₁)
    (b : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (τ₁ :: Γ) τ₂) :
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp (.bind a b) =
      .bind (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp a)
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp b) := rfl

private theorem mapComp_bind' {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {τ₁ τ₂ : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (a : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ₁)
    (b : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂) :
    mapComp tlAuthSigDdh (.bind a b) =
      .bind (mapComp tlAuthSigDdh a) (mapComp tlAuthSigDdh b) := rfl

private theorem a1g2SendKindInit_certs (S : Setup) (b : QueryBudget) :
    noQB (a1g2SendKindInit S b) = true ∧
    compOpsB kiLitOpB (a1g2SendKindInit S b) = true ∧
    compSum sendAuW0 (a1g2SendKindInit S b) ≤ 2000000 := by
  have ⟨hr1, hr2, hr3⟩ := sampleRoleSend2C_certs S
  have ⟨hs1, hs2, hs3⟩ := sampleSpkPair2C_certs' S
  have ⟨ha1, ha2, ha3⟩ := auxRet_certs'
  have ⟨ht1, ht2, ht3⟩ := fgInitTail_certs'
  unfold a1g2SendKindInit a1g2SendInitDsl fgInitSend2Dsl
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  rw [liftGdhComp_bind', liftGdhComp_bind', mapComp_bind', mapComp_bind', mapComp_bind']
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV] at ht1 ht2 ht3
  have hMid : ∀ K : Nat,
      let mid := mapComp tlAuthSigDdh
        (.ret (.pair .unit (.pair (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v
          (.vz : Var [.prod .unit _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gs2Ty,
            .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)] _)))
          (.litNat K))) :
          Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
            _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
            [.prod .unit _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gs2Ty,
              .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)] _)
      noQB mid = true ∧ compOpsB kiLitOpB mid = true ∧ compSum sendAuW0 mid = 0 :=
    fun _ => ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
      by as_aux_lemma => kernel_rfl⟩
  have ⟨hm1, hm2, hm3⟩ := hMid (min b.q_total (min S.N_spk_tot S.N_recv))
  have hNB : ∀ {Γ : List (Ty pqAtomicSig)} {τ₁ τ₂ : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ τ₁)
      (k : Comp pqAtomicOps pqAuthSigAndDdhIface (τ₁ :: Γ) τ₂),
      noQB (.bind c k) = (noQB c && noQB k) := fun _ _ => rfl
  have hOB : ∀ {Γ : List (Ty pqAtomicSig)} {τ₁ τ₂ : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ τ₁)
      (k : Comp pqAtomicOps pqAuthSigAndDdhIface (τ₁ :: Γ) τ₂),
      compOpsB kiLitOpB (.bind c k) = (compOpsB kiLitOpB c && compOpsB kiLitOpB k) := fun _ _ => rfl
  have hSB : ∀ {Γ : List (Ty pqAtomicSig)} {τ₁ τ₂ : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ τ₁)
      (k : Comp pqAtomicOps pqAuthSigAndDdhIface (τ₁ :: Γ) τ₂),
      compSum sendAuW0 (.bind c k) = compSum sendAuW0 c + compSum sendAuW0 k :=
    fun _ _ => by as_aux_lemma => kernel_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hNB, hNB, hNB, hNB, hr1, hs1, ht1, hm1, ha1]; rfl
  · rw [hOB, hOB, hOB, hOB, hr2, hs2, ht2, hm2, ha2]; rfl
  · rw [hSB, hSB, hSB, hSB]; omega

end SendInitCerts

private theorem compOpsB_mono {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {p q : _root_.ReductionDsl.AtomicPureOp → Bool}
    (hpq : ∀ o, p o = true → q o = true) :
    ∀ (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      compOpsB p c = true → compOpsB q c = true := by
  have he : ∀ {Δ u} (e : Expr pqAtomicOps Δ u),
      Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB p e = true →
      Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB q e = true := by
    intro Δ u e
    induction e with
    | op o a ih =>
        simp only [Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB, Bool.and_eq_true]
        intro ⟨ho, ha⟩; exact ⟨hpq o ho, ih ha⟩
    | _ =>
        simp only [Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.exprOpsB, Bool.and_eq_true]
        all_goals tauto
  intro c
  induction c with
  | ret e => exact he e
  | sample _ e | query _ e => exact he e
  | bind _ _ ih1 ih2 =>
      simp only [compOpsB, Bool.and_eq_true]; intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
      simp only [compOpsB, Bool.and_eq_true]; tauto
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      simp only [compOpsB, Bool.and_eq_true]; tauto
  | consumeFirstM _ e _ mk ih =>
      simp only [compOpsB, Bool.and_eq_true]; intro h
      have h1 := he e h.1; have h2 := ih h.2.1; have h3 := he mk h.2.2; exact ⟨h1, h2, h3⟩
  | foldM _ e z _ ih =>
      simp only [compOpsB, Bool.and_eq_true]; intro h
      have h1 := he e h.1; have h2 := he z h.2.1; have h3 := ih h.2.2; exact ⟨h1, h2, h3⟩

private theorem a1g2SendH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (a1g2SendKindProgH S b) = true := by
  have hI : compOpsB pqAuthMFOpB (a1g2SendKindInit S b) = true :=
    compOpsB_mono (fun o ho => pqAuthMFOpB_of_pqMFOpB (kiLitOpB_pqMFOpB o ho))
      (a1g2SendKindInit S b) (a1g2SendKindInit_certs S b).2.1
  have hG := a1g2H_pqAuthMFOpB S b
  simp only [redOpsB, a1g2KindProgH, a1g2SendKindProgH, Bool.and_eq_true] at hG ⊢
  exact ⟨hI, hG.2.1, hG.2.2⟩

private theorem canonAuTGdhSendR_init_body_eq_clamp (S : Setup) (b : QueryBudget) (w : ℕ)
    (hw0 : 0 < w) :
    reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2SendKindInit S b))) =
      .bind (.ret (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)))
        (compRename renClamp1 (reSampC (pqBaseSampFn w hw0) (a1g2SendKindInit S b))) := by
  have hc : needsClamp (.prod (PB 32) (PB 32)) = true := rfl
  dsimp only [clampPhase1, canonAuTruncC]
  rw [hc]
  simp only [↓reduceIte, mapQueryComp, reSampC]
  rw [mapQueryComp_eq_self_of_noQB _ _
    ((noQB_compRename_local renClamp1 (a1g2SendKindInit S b)).trans (a1g2SendKindInit_certs S b).1),
    reSampC_compRename]

private theorem comp_cost_compRename_local {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    (compRename ξ c).cost = c.cost := by
  have he : ∀ {Γ' Δ' u} (ξ' : ∀ {a}, Var Γ' a → Var Δ' a) (e : Expr pqAtomicOps Γ' u),
      (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ' e).cost = e.cost := by
    intro Γ' Δ' u ξ' e
    induction e generalizing Δ' <;>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, Expr.cost, *]
  induction c generalizing Δ <;> simp only [compRename, Comp.cost, *]

section KindInitNoQB

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh
  Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx
  Computational.Proofs.SignalPqxdh.AtomicLift.embedTy

private theorem a1g2KindInit_noQB (S : Setup) (b : QueryBudget) :
    noQB (a1g2KindInit S b) = true := by
  have hR : noQB (mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C S
          (Δ := [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])))) = true := by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
    repeat' split
    all_goals as_aux_lemma => kernel_rfl
  have hS := sampleSpkPair2C_certs' S
  have hA := auxRet_certs'
  have hT := fgInitTail_certs'
  unfold a1g2KindInit _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  rw [liftGdhComp_bind', liftGdhComp_bind', mapComp_bind', mapComp_bind',
    mapComp_bind']
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV] at hT
  have hMid : noQB (mapComp tlAuthSigDdh
      (.ret (.pair .unit (.pair (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v
        (.vz : Var [.prod .unit _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gs2Ty,
          .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)] _)))
        (.litNat (min b.q_total (min S.N_spk_tot S.N_recv))))) :
        Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
          _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
          [.prod .unit _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gs2Ty,
            .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)] _)) = true := by
    as_aux_lemma => kernel_rfl
  have hNB : ∀ {Γ : List (Ty pqAtomicSig)} {τ₁ τ₂ : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ τ₁)
      (k : Comp pqAtomicOps pqAuthSigAndDdhIface (τ₁ :: Γ) τ₂),
      noQB (.bind c k) = (noQB c && noQB k) := fun _ _ => rfl
  rw [hNB, hNB, hNB, hNB, hR, hS.1, hT.1, hMid, hA.1]; rfl

end KindInitNoQB

private theorem canonAuTGdhR_init_body_eq_clamp (S : Setup) (b : QueryBudget) (w : ℕ)
    (hw0 : 0 < w) :
    reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2KindInit S b))) =
      .bind (.ret (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)))
        (compRename renClamp1 (reSampC (pqBaseSampFn w hw0) (a1g2KindInit S b))) := by
  have hc : needsClamp (.prod (PB 32) (PB 32)) = true := rfl
  dsimp only [clampPhase1, canonAuTruncC]
  rw [hc]
  simp only [↓reduceIte, mapQueryComp, reSampC]
  rw [mapQueryComp_eq_self_of_noQB _ _
    ((noQB_compRename_local renClamp1 (a1g2KindInit S b)).trans (a1g2KindInit_noQB S b)),
    reSampC_compRename]

private theorem canonAuTGdhSendR_init_cost_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    (canonAuTGdhSendR S b w hw0).init.cost ≤ (canonAuTGdhR S b w hw0).init.cost := by
  let clE : Expr pqAtomicOps [.prod (PB 32) (PB 32)] (.prod (PB 32) (PB 32)) :=
    clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)
  have hS : (canonAuTGdhSendR S b w hw0).init.cost =
      clE.cost + 1 + (a1g2SendKindInit S b).cost + 1 := by
    change (reSampC (pqBaseSampFn w hw0)
      (canonAuTruncC tightWidths (clampPhase1 (a1g2SendKindInit S b)))).cost = _
    rw [canonAuTGdhSendR_init_body_eq_clamp S b w hw0]
    simp only [Comp.cost, comp_cost_compRename_local, cost_reSampC, clE]
  have hG : (canonAuTGdhR S b w hw0).init.cost =
      clE.cost + 1 + (a1g2KindInit S b).cost + 1 := by
    change (reSampC (pqBaseSampFn w hw0)
      (canonAuTruncC tightWidths (clampPhase1 (a1g2KindInit S b)))).cost = _
    rw [canonAuTGdhR_init_body_eq_clamp S b w hw0]
    simp only [Comp.cost, comp_cost_compRename_local, cost_reSampC, clE]
  have hle := a1g2SendKindInit_cost_le_kindInit S b
  omega

private theorem canonAuTGdhSendR_handle_eq (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    (canonAuTGdhSendR S b w hw0).handle = (canonAuTGdhR S b w hw0).handle := by
  dsimp only [canonAuTGdhSendR, canonAuTGdhR, reSampR, canonAuTruncR, CanonComp.mapQueryRed,
    clampIn1, a1g2SendKindProgH, a1g2KindProgH]

private theorem canonAuTGdhSendR_finish_eq (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    (canonAuTGdhSendR S b w hw0).finish = (canonAuTGdhR S b w hw0).finish := by
  dsimp only [canonAuTGdhSendR, canonAuTGdhR, reSampR, canonAuTruncR, CanonComp.mapQueryRed,
    clampIn1, a1g2SendKindProgH, a1g2KindProgH]

private theorem canonAuTGdhSendNatRCG_step_eq (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ) (F : PqCanonSimHoles.AuthNatFuels) :
    (canonAuTGdhSendNatRCG S b hw64 n F).step =
      (CanonAuFuelsT.canonAuTGdhNatRCG S b hw64 n F).step := by
  dsimp only [canonAuTGdhSendNatRCG, CanonAuFuelsT.canonAuTGdhNatRCG,
    Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC]
  rw [canonAuTGdhSendR_handle_eq]
  rfl

private theorem canonAuTGdhSendNatRCG_fin_eq (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ) (F : PqCanonSimHoles.AuthNatFuels) :
    (canonAuTGdhSendNatRCG S b hw64 n F).fin =
      (CanonAuFuelsT.canonAuTGdhNatRCG S b hw64 n F).fin := by
  dsimp only [canonAuTGdhSendNatRCG, CanonAuFuelsT.canonAuTGdhNatRCG,
    Computational.Proofs.WordRAM.Native.PqPhaseCodec.natRC]
  rw [canonAuTGdhSendR_finish_eq]
  rfl

private theorem compileRedB_finishP_auth {S : Setup} {k w : ℕ} {hw0 : 0 < w}
    (R : CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (rc : RedCode) :
    (compileRedB k w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc).finishP =
      compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.fin R.finish := rfl

private theorem compileRedB_tFin_auth {S : Setup} {k w : ℕ} {hw0 : 0 < w}
    (R : CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (rc : RedCode) :
    (compileRedB k w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R rc).tFin =
      phaseFuel k rc.fin R.finish := rfl

private theorem compilePhase_fin_congr {w : ℕ} {hw0 : 0 < w}
    {p₁ p₂ : Computational.Proofs.WordRAM.Compile.CompileRed.PhaseCode}
    {c₁ c₂ : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      [a1g2ShadowStTy, .bool] (PB 32)}
    (hp : p₁ = p₂) (hc : c₁ = c₂) :
    compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) p₁ c₁ =
      compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) p₂ c₂ := by
  subst hp; subst hc; rfl

private theorem phaseFuel_fin_congr {k w : ℕ} {hw0 : 0 < w}
    {p₁ p₂ : Computational.Proofs.WordRAM.Compile.CompileRed.PhaseCode}
    {c₁ c₂ : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      [a1g2ShadowStTy, .bool] (PB 32)}
    (hp : p₁ = p₂) (hc : c₁ = c₂) :
    phaseFuel k p₁ c₁ = phaseFuel k p₂ c₂ := by
  subst hp; subst hc; rfl

private theorem auTGdhSend_init_compReq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    compReq (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (canonAuTGdhSendR S b w hw0).init ≤ 2000000 := by
  intro hw0
  let f := pqBaseSampFn w hw0
  let c0 := clampPhase1 (a1g2SendKindInit S b)
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  let EC0 := KernelSimCompile.pqECNatReSamp w hw0 f rfl (pqAuthSigDdhQuerySer (w := w) hw0) authAnsCap
  obtain ⟨_, _, pQ⟩ := Computational.Proofs.WordRAM.Compile.PqMFTightAuth.of_authPhaseB
    (Computational.Proofs.WordRAM.Compile.PqMFTightAuth.authPhaseB_clampPhase1
      (Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhSend.a1g2SendH_init_pb S b))
  have mN := Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNodes_le_of_nb
    (Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compNB_clampPhase1
      (Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhSend.a1g2SendH_init_nb S b))
  obtain ⟨_, _, _, hN, _⟩ :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT.canonKiTruncC_auth_stats tightWidths c0
  have hReqEq : compReq (pqAuthEMF w) EC (reSampC f (canonAuTruncC tightWidths c0)) =
      compReq (pqAuthEMF w) EC0 (reSampC f (canonAuTruncC tightWidths c0)) :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase.compReq_pqECNatReSampG_eq
      (I := pqAuthSigAndDdhIface) (pqAuthEMF w) w hw0 f rfl (pqAuthSigDdhQuerySer (w := w) hw0)
      (auAuthSigDdhCapG authAnsCap) authAnsCap _
  have cR : compReq (pqAuthEMF w) EC0 (reSampC f (canonAuTruncC tightWidths c0)) ≤
      7 * Computational.Proofs.WordRAM.Compile.CodeSize.compNodes
        (reSampC f (canonAuTruncC tightWidths c0)) :=
    Computational.Proofs.WordRAM.Compile.CodeSizeReq.compReq_le_nodes (pqAuthEMF w) EC0 (by decide)
      (Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthEMF_extR w hw64)
      (KernelSimCompile.pqECNatReSamp_extRC w hw0 f rfl (pqAuthSigDdhQuerySer (w := w) hw0) authAnsCap) _
  simp only [Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compNodes_reSampC] at cR
  change compReq (pqAuthEMF w) EC (reSampC f (canonAuTruncC tightWidths c0)) ≤ 2000000
  rw [hReqEq]
  have h2 : Computational.Proofs.WordRAM.Compile.CodeSize.compNodes
      (canonAuTruncC tightWidths c0) ≤
      (2000 + PqCanonClampIn.clampExprSize 1 (.prod (PB 32) (PB 32)) + 2) + 40 * 30 :=
    le_trans hN (Nat.add_le_add mN (Nat.mul_le_mul_left 40 pQ))
  have hcs : PqCanonClampIn.clampExprSize 1 (.prod (PB 32) (PB 32)) ≤ 1000 := by decide
  omega

private theorem au_gdhSend_fuels_okT (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let R := authM5GdhSendRedOf S b hs.1.1 n (canonAuthHeadlineFuels S b n)
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hI := a1g2SendKindInit_cost_le_kindInit S b
  have hSp := (canonAuthSplitOK S b).gdh
  have hFl := stepCostBudgetRAM_floor S b
  have hHdl0 := a1g2H_handleCost_le_RAM S b
  have hTot0 : (a1g2SendKindProgH S b).totalCost b.q_total ≤
      _root_.SignalPqxdh.Security.stepCostBudgetRAM S b := by
    have hG := a1g2H_totalCost_le_RAM S b
    dsimp only [CostedReduction.totalCost, a1g2SendKindProgH, a1g2KindProgH] at hG ⊢
    omega
  have hFix0 : (a1g2SendKindProgH S b).init.cost + (a1g2SendKindProgH S b).finish.cost ≤
      (canonAuthSplitNums S b).gdh.cFix := by
    have hF := hSp.fix_le
    dsimp only [a1g2SendKindProgH, a1g2KindProgH] at hF ⊢
    omega
  have hT := a1g2SendH_inRange S b
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (a1g2SendKindProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost (.prod (PB 32) (PB 32)) ≤ 10000 := by decide
  have hi := canonAuKiTruncC_cost_le _ hTc.init
  have hh := canonAuKiTruncC_cost_le _ hT.handle
  have hf := canonAuKiTruncC_cost_le _ hT.finish
  have hm := Nat.mul_le_mul_left b.q_total hh
  rw [Nat.mul_left_comm] at hm
  have hs0 : (a1g2SendKindProgH S b).init.cost + b.q_total * (a1g2SendKindProgH S b).handle.cost +
      (a1g2SendKindProgH S b).finish.cost ≤ (a1g2SendKindProgH S b).totalCost b.q_total := by
    have hle_m : b.q_total * (a1g2SendKindProgH S b).handle.cost ≤
        b.q_total * max pqAuthSigAndDdhIface.uCost
          ((a1g2SendKindProgH S b).handle.cost + (authCodec S).codecCost) :=
      Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
    unfold CostedReduction.totalCost; omega
  have hHdl : 35 * (canonAuTGdhSendR S b w hw0).handle.cost ≤
      12000 * _root_.SignalPqxdh.Security.stepCostBudgetRAM S b := by
    dsimp only [canonAuTGdhSendR, reSampR, canonAuTruncR, CanonComp.mapQueryRed, clampIn1]
    rw [cost_reSampC]
    exact le_trans (Nat.mul_le_mul_left 35 (le_trans hh (Nat.mul_le_mul_left 310 hHdl0))) (by omega)
  have hTot : 35 * ((canonAuTGdhSendR S b w hw0).init.cost +
      b.q_total * (canonAuTGdhSendR S b w hw0).handle.cost +
      (canonAuTGdhSendR S b w hw0).finish.cost) ≤
      12000 * _root_.SignalPqxdh.Security.stepCostBudgetRAM S b := by
    dsimp only [canonAuTGdhSendR, reSampR, canonAuTruncR, CanonComp.mapQueryRed, clampIn1]
    rw [cost_reSampC, cost_reSampC, cost_reSampC]
    dsimp only [canonAuTruncC] at hi hh hf hm
    omega
  have hFix : 35 * ((canonAuTGdhSendR S b w hw0).init.cost +
      (canonAuTGdhSendR S b w hw0).finish.cost) ≤
      10850 * (canonAuthSplitNums S b).gdh.cFix + 200000000 := by
    dsimp only [canonAuTGdhSendR, reSampR, canonAuTruncR, CanonComp.mapQueryRed, clampIn1]
    rw [cost_reSampC, cost_reSampC]
    dsimp only [canonAuTruncC] at hi hf
    omega
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  dsimp only [authM5GdhSendRedOf, canonAuTGdhSendNatRCG, canonAuthHeadlineFuels, canonAuthNatFuels]
  exact natRC_all_fuels_ok_offOn S b hs.1.1 (le_trans (by unfold authWireMin; decide) hs.2.1)
    (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
    (canonAuthSplitNums S b).gdh hHdl hTot hFix hSp.split_le

/-! ## §3. `a1g2SendKindInit` `PostOK` (`auGdhStShp`, `auGdhTightStShp`, `auGdhHonStShp`) & `PosCanon32` -/

private theorem sumCapsComp_compRename_local {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    sumCapsComp (compRename ξ c) = sumCapsComp c := by
  have he : ∀ {Γ' Δ' u} (ξ' : ∀ {a}, Var Γ' a → Var Δ' a) (e : Expr pqAtomicOps Γ' u),
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sumCapsExpr
        (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ' e) =
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sumCapsExpr e := by
    intro Γ' Δ' u ξ' e
    induction e generalizing Δ' <;>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
        Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sumCapsExpr, *]
  induction c generalizing Δ <;> simp only [compRename, sumCapsComp, *]

section SampleRoleSumCapsDelta

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh
  Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx
  Computational.Proofs.SignalPqxdh.AtomicLift.embedTy

private theorem sampleRoleSend_sumCaps_le (S : Setup) :
    let Δ := [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]
    sumCapsComp (mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (sampleRoleSend2C S (Δ := Δ)))) ≤
    sumCapsComp (mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C S (Δ := Δ)))) := by
  dsimp only
  have hBern : ∀ {Δ₁ Δ₂} (A B : ℕ),
      sumCapsComp (mapComp tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (bernoulliRatioC (Δ := Δ₁) A B))) =
      sumCapsComp (mapComp tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (bernoulliRatioC (Δ := Δ₂) A B))) := by
    intro Δ₁ Δ₂ A B; unfold bernoulliRatioC; split_ifs <;> rfl
  unfold sampleRoleSend2C _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C
  by_cases hId : S.N_id = 0
  · simp [hId]
  · simp only [hId, ↓reduceIte]
    by_cases hOpk : S.N_send_opk_tot = 0 <;> by_cases hNoOpk : S.N_send_no_opk_tot = 0
    · simp only [hOpk, hNoOpk, ↓reduceIte]
      pq_gdh_unfold [sumCapsComp, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sumCapsExpr,
        Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sampIdxCap]
      omega
    · simp only [hOpk, hNoOpk, ↓reduceIte]
      pq_gdh_unfold [sumCapsComp, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sumCapsExpr,
        Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sampIdxCap]
      omega
    · simp only [hOpk, hNoOpk, ↓reduceIte]
      pq_gdh_unfold [sumCapsComp, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sumCapsExpr,
        Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sampIdxCap]
      omega
    · simp only [hOpk, hNoOpk, ↓reduceIte, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, mapComp,
        _root_.ReductionDsl.Comp.iteC, sumCapsComp]
      have hB := hBern (Δ₁ := .nat :: [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])
        (Δ₂ := .nat :: .nat :: [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])
        S.N_send_opk S.N_send_no_opk
      have hS1 : ∀ {Δ} (N : ℕ),
          sumCapsComp (mapComp tlAuthSigDdh
            (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
              (_root_.ReductionDsl.Comp.sampleIndexC (Γ := Δ) N))) = N := fun _ => rfl
      rw [hB, hS1, hS1, hS1, hS1, hS1, hS1]
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.natEq,
        Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sumCapsExpr,
        Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr]
      omega

private theorem sampleRoleSend_compDelta_le (S : Setup) :
    let Δ := [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]
    compDelta (mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (sampleRoleSend2C S (Δ := Δ)))) ≤
    compDelta (mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C S (Δ := Δ)))) := by
  dsimp only
  have hBern : ∀ {Δ₁ Δ₂} (A B : ℕ),
      compDelta (mapComp tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (bernoulliRatioC (Δ := Δ₁) A B))) =
      compDelta (mapComp tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
          (bernoulliRatioC (Δ := Δ₂) A B))) := by
    intro Δ₁ Δ₂ A B; unfold bernoulliRatioC; split_ifs <;> rfl
  unfold sampleRoleSend2C _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C
  by_cases hId : S.N_id = 0
  · simp [hId]
  · simp only [hId, ↓reduceIte]
    by_cases hOpk : S.N_send_opk_tot = 0 <;> by_cases hNoOpk : S.N_send_no_opk_tot = 0
    · simp only [hOpk, hNoOpk, ↓reduceIte]
      pq_gdh_unfold [compDelta, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.exprDelta,
        Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.isNatLit?]
      omega
    · simp only [hOpk, hNoOpk, ↓reduceIte]
      pq_gdh_unfold [compDelta, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.exprDelta,
        Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.isNatLit?]
      omega
    · simp only [hOpk, hNoOpk, ↓reduceIte]
      pq_gdh_unfold [compDelta, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.exprDelta,
        Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.isNatLit?]
      omega
    · simp only [hOpk, hNoOpk, ↓reduceIte, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, mapComp,
        _root_.ReductionDsl.Comp.iteC, compDelta]
      have hB := hBern (Δ₁ := .nat :: [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])
        (Δ₂ := .nat :: .nat :: [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])
        S.N_send_opk S.N_send_no_opk
      have hS1 : ∀ {Δ} (N : ℕ),
          compDelta (mapComp tlAuthSigDdh
            (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
              (_root_.ReductionDsl.Comp.sampleIndexC (Γ := Δ) N))) = 0 := fun _ => rfl
      rw [hB, hS1, hS1, hS1, hS1, hS1, hS1]
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.natEq,
        Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.exprDelta,
        Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr]
      omega

end SampleRoleSumCapsDelta

private theorem sendInit_sumCaps_le_kindInit (S : Setup) (b : QueryBudget) :
    sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init ≤
      sumCapsComp (clampIn1 (a1g2KindProgH S b)).init := by
  have hcl : ∀ (c : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32)]
      (.prod .unit a1g2ShadowStTy)),
      sumCapsComp (clampPhase1 c) = sumCapsComp c := by
    intro c
    change sumCapsComp (.bind (.ret (clampFixedE _ (.var .zero))) (compRename renClamp1 c)) = _
    rw [sumCapsComp, sumCapsComp_compRename_local]
    simp only [sumCapsComp, clampFixedE,
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.sumCapsExpr, Nat.zero_add]
  dsimp only [clampIn1, a1g2SendKindProgH, a1g2KindProgH]
  rw [hcl, hcl]
  have hR := sampleRoleSend_sumCaps_le S
  simp only [a1g2SendKindInit, a1g2KindInit, a1g2SendInitDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl, fgInitSend2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, mapComp,
    sumCapsComp] at hR ⊢
  omega

private theorem sendInit_compDelta_le_kindInit (S : Setup) (b : QueryBudget) :
    compDelta (clampIn1 (a1g2SendKindProgH S b)).init ≤
      compDelta (clampIn1 (a1g2KindProgH S b)).init := by
  have hcl : ∀ (c : Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32)]
      (.prod .unit a1g2ShadowStTy)),
      compDelta (clampPhase1 c) = compDelta c := by
    intro c
    change compDelta (.bind (.ret (clampFixedE _ (.var .zero))) (compRename renClamp1 c)) = _
    rw [compDelta, compDelta_compRename]
    simp only [compDelta, clampFixedE,
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.exprDelta, Nat.zero_add]
  dsimp only [clampIn1, a1g2SendKindProgH, a1g2KindProgH]
  rw [hcl, hcl]
  have hR := sampleRoleSend_compDelta_le S
  simp only [a1g2SendKindInit, a1g2KindInit, a1g2SendInitDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl, fgInitSend2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, mapComp,
    compDelta] at hR ⊢
  omega

set_option maxRecDepth 8000 in
private theorem auGdhSend_init_postOK {w L : ℕ} (S : Setup) (b : QueryBudget) (hL : L ≤ 2 ^ 192)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1))) :
    PostOK w L auGdhInShp (clampIn1 (a1g2SendKindProgH S b)).init ((), auGdhStShp) := by
  have lf := fun {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
      (h : checkCompPost 932068 false sh c post = true) (hok : compLNOk c = true) =>
    postOK_of_gen (w := w) hL hbFits hioFits (CheckPostGen.leaf h) hok
  have leafCase : ∀ (_ : S.N_id = 0 ∨ S.N_send_opk = 0 ∨ S.N_send_no_opk = 0),
      PostOK w L auGdhInShp (clampIn1 (a1g2SendKindProgH S b)).init ((), auGdhStShp) := by
    intro h0
    by_cases h1 : S.N_id = 0 <;> by_cases h2 : S.N_recv = 0 <;>
      by_cases h3 : S.N_send_opk = 0 <;> by_cases h4 : S.N_send_no_opk = 0 <;>
      first
      | (exfalso; omega)
      | (simp only [clampIn1, a1g2SendKindProgH, a1g2SendKindInit, a1g2SendInitDsl, fgInitSend2Dsl,
          sampleRoleSend2C, sampleSpkPair2C, bernoulliRatioC, Setup.N_spk_tot, Setup.N_send_opk_tot,
          Setup.N_send_no_opk_tot, Nat.mul_eq_zero, h1, h2, h3, h4, or_self, or_false,
          or_true, ↓reduceIte]
         exact lf (by kernel_rfl) (by kernel_rfl))
  by_cases h0 : S.N_id = 0 ∨ S.N_send_opk = 0 ∨ S.N_send_no_opk = 0
  · exact leafCase h0
  obtain ⟨h1, h3, h4⟩ : ¬S.N_id = 0 ∧ ¬S.N_send_opk = 0 ∧ ¬S.N_send_no_opk = 0 := by omega
  by_cases h2 : S.N_recv = 0 <;> by_cases h5 : S.N_send_opk ≤ S.N_send_no_opk <;>
    simp only [clampIn1, a1g2SendKindProgH, a1g2SendKindInit, a1g2SendInitDsl, fgInitSend2Dsl,
      sampleRoleSend2C, sampleSpkPair2C, bernoulliRatioC, Setup.N_spk_tot, Setup.N_send_opk_tot,
      Setup.N_send_no_opk_tot, Nat.mul_eq_zero, h1, h2, h3, h4, h5, or_self, or_true,
      ↓reduceIte] <;>
    first
    | refine postOK_letExpr (se := tyLevConst (BLen.const 32) _) hL hbFits hioFits
        (by kernel_rfl) (by kernel_rfl) ?_
      refine postOK_bind (mid := ((), auGdhStShp.1)) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := ((), auGdhStShp.1.1)) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := tyLevConst (BLen.const 0) _) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := false) hbFits rfl (lf (by kernel_rfl) (by kernel_rfl)) ?_
      refine postOK_bind (mid := ()) hbFits rfl ?_ (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bernBlock hbFits _ _ _ fun ρ x y1 y2 hy1 hy2 hF => ?_
      have hs1 := fits_mono (show y1 + y2 ≤ _ by omega) hF
      have hs2 := fits_mono (show 1 ≤ _ by omega) hF
      have hs3 := fits_mono (show y1 + y2 + 1 ≤ _ by omega) hF
      exact ⟨trivial, ⟨⟨trivial, trivial, hs1⟩, hs2, hs3⟩⟩

set_option maxRecDepth 8000 in
private theorem auGdhSendTight_init_postOK {w L : ℕ} (S : Setup) (b : QueryBudget) (hL : L ≤ 2 ^ 192)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1))) :
    PostOK w L auGdhInShp (clampIn1 (a1g2SendKindProgH S b)).init ((), auGdhTightStShp) := by
  have lf := fun {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
      (h : checkCompPost 932068 false sh c post = true) (hok : compLNOk c = true) =>
    postOK_of_gen (w := w) hL hbFits hioFits (CheckPostGen.leaf h) hok
  have leafCase : ∀ (_ : S.N_id = 0 ∨ S.N_send_opk = 0 ∨ S.N_send_no_opk = 0),
      PostOK w L auGdhInShp (clampIn1 (a1g2SendKindProgH S b)).init ((), auGdhTightStShp) := by
    intro h0
    by_cases h1 : S.N_id = 0 <;> by_cases h2 : S.N_recv = 0 <;>
      by_cases h3 : S.N_send_opk = 0 <;> by_cases h4 : S.N_send_no_opk = 0 <;>
      first
      | (exfalso; omega)
      | (simp only [clampIn1, a1g2SendKindProgH, a1g2SendKindInit, a1g2SendInitDsl, fgInitSend2Dsl,
          sampleRoleSend2C, sampleSpkPair2C, bernoulliRatioC, Setup.N_spk_tot, Setup.N_send_opk_tot,
          Setup.N_send_no_opk_tot, Nat.mul_eq_zero, h1, h2, h3, h4, or_self, or_false,
          or_true, ↓reduceIte]
         exact lf (by kernel_rfl) (by kernel_rfl))
  by_cases h0 : S.N_id = 0 ∨ S.N_send_opk = 0 ∨ S.N_send_no_opk = 0
  · exact leafCase h0
  obtain ⟨h1, h3, h4⟩ : ¬S.N_id = 0 ∧ ¬S.N_send_opk = 0 ∧ ¬S.N_send_no_opk = 0 := by omega
  by_cases h2 : S.N_recv = 0 <;> by_cases h5 : S.N_send_opk ≤ S.N_send_no_opk <;>
    simp only [clampIn1, a1g2SendKindProgH, a1g2SendKindInit, a1g2SendInitDsl, fgInitSend2Dsl,
      sampleRoleSend2C, sampleSpkPair2C, bernoulliRatioC, Setup.N_spk_tot, Setup.N_send_opk_tot,
      Setup.N_send_no_opk_tot, Nat.mul_eq_zero, h1, h2, h3, h4, h5, or_self, or_true,
      ↓reduceIte] <;>
    first
    | refine postOK_letExpr (se := tyLevConst (BLen.const 32) _) hL hbFits hioFits
        (by kernel_rfl) (by kernel_rfl) ?_
      refine postOK_bind (mid := ((), auGdhTightStShp.1)) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := ((), auGdhTightStShp.1.1)) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := tyLevConst (BLen.const 0) _) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := false) hbFits rfl (lf (by kernel_rfl) (by kernel_rfl)) ?_
      refine postOK_bind (mid := ()) hbFits rfl ?_ (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bernBlock hbFits _ _ _ fun ρ x y1 y2 hy1 hy2 hF => ?_
      have hs1 := fits_mono (show y1 + y2 ≤ _ by omega) hF
      have hs2 := fits_mono (show 1 ≤ _ by omega) hF
      have hs3 := fits_mono (show y1 + y2 + 1 ≤ _ by omega) hF
      exact ⟨trivial, ⟨⟨trivial, trivial, hs1⟩, hs2, hs3⟩⟩

set_option maxRecDepth 8000 in
private theorem auGdhSendHon_init_postOK {w L : ℕ} (S : Setup) (b : QueryBudget) (hL : L ≤ 2 ^ 192)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1))) :
    PostOK w L auGdhInShp (clampIn1 (a1g2SendKindProgH S b)).init ((), auGdhHonStShp) := by
  have lf := fun {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
      (h : checkCompPost 932068 false sh c post = true) (hok : compLNOk c = true) =>
    postOK_of_gen (w := w) hL hbFits hioFits (CheckPostGen.leaf h) hok
  have leafCase : ∀ (_ : S.N_id = 0 ∨ S.N_send_opk = 0 ∨ S.N_send_no_opk = 0),
      PostOK w L auGdhInShp (clampIn1 (a1g2SendKindProgH S b)).init ((), auGdhHonStShp) := by
    intro h0
    by_cases h1 : S.N_id = 0 <;> by_cases h2 : S.N_recv = 0 <;>
      by_cases h3 : S.N_send_opk = 0 <;> by_cases h4 : S.N_send_no_opk = 0 <;>
      first
      | (exfalso; omega)
      | (simp only [clampIn1, a1g2SendKindProgH, a1g2SendKindInit, a1g2SendInitDsl, fgInitSend2Dsl,
          sampleRoleSend2C, sampleSpkPair2C, bernoulliRatioC, Setup.N_spk_tot, Setup.N_send_opk_tot,
          Setup.N_send_no_opk_tot, Nat.mul_eq_zero, h1, h2, h3, h4, or_self, or_false,
          or_true, ↓reduceIte]
         exact lf (by kernel_rfl) (by kernel_rfl))
  by_cases h0 : S.N_id = 0 ∨ S.N_send_opk = 0 ∨ S.N_send_no_opk = 0
  · exact leafCase h0
  obtain ⟨h1, h3, h4⟩ : ¬S.N_id = 0 ∧ ¬S.N_send_opk = 0 ∧ ¬S.N_send_no_opk = 0 := by omega
  by_cases h2 : S.N_recv = 0 <;> by_cases h5 : S.N_send_opk ≤ S.N_send_no_opk <;>
    simp only [clampIn1, a1g2SendKindProgH, a1g2SendKindInit, a1g2SendInitDsl, fgInitSend2Dsl,
      sampleRoleSend2C, sampleSpkPair2C, bernoulliRatioC, Setup.N_spk_tot, Setup.N_send_opk_tot,
      Setup.N_send_no_opk_tot, Nat.mul_eq_zero, h1, h2, h3, h4, h5, or_self, or_true,
      ↓reduceIte] <;>
    first
    | refine postOK_letExpr (se := tyLevConst (BLen.const 32) _) hL hbFits hioFits
        (by kernel_rfl) (by kernel_rfl) ?_
      refine postOK_bind (mid := ((), auGdhHonStShp.1)) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := ((), auGdhHonStShp.1.1)) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := tyLevConst (BLen.const 0) _) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := false) hbFits rfl (lf (by kernel_rfl) (by kernel_rfl)) ?_
      refine postOK_bind (mid := ()) hbFits rfl ?_ (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bernBlock hbFits _ _ _ fun ρ x y1 y2 hy1 hy2 hF => ?_
      have hs1 := fits_mono (show y1 + y2 ≤ _ by omega) hF
      have hs2 := fits_mono (show 1 ≤ _ by omega) hF
      have hs3 := fits_mono (show y1 + y2 + 1 ≤ _ by omega) hF
      exact ⟨trivial, ⟨⟨trivial, trivial, hs1⟩, hs2, hs3⟩⟩

private theorem auTGdhSend_init_gsupp_raw (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhSendR S b w hw0).init (.cons uv .nil)) ⊆
      gsupp pqAuthSigAndDdhIface gdhA
        (wireEval (clampIn1 (a1g2SendKindProgH S b)).init (.cons uv .nil)) :=
  gsupp_canonKiTruncReSamp_authG tightWidths _ (pqBaseSampFn w hw0)
    (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) _
    (redQueriesIn_clampIn1 _ _ (a1g2SendH_inRange S b)).init _

private theorem auGdhSend_init_gsupp_clamp (S : Setup) (b : QueryBudget) (uv : Bytes × Bytes)
    {v : (Ty.unit.prod a1g2ShadowStTy).denote}
    (hv : v ∈ gsupp pqAuthSigAndDdhIface gdhA
      (wireEval (clampIn1 (a1g2SendKindProgH S b)).init (.cons uv .nil))) :
    v ∈ gsupp pqAuthSigAndDdhIface gdhA
      (wireEval (clampIn1 (a1g2SendKindProgH S b)).init
        (.cons (clampFixedVal (.prod (PB 32) (PB 32)) uv) .nil)) := by
  change v ∈ gsupp pqAuthSigAndDdhIface gdhA
    (wireEval (clampPhase1 (a1g2SendKindProgH S b).init) (.cons uv .nil)) at hv
  change v ∈ gsupp pqAuthSigAndDdhIface gdhA
    (wireEval (clampPhase1 (a1g2SendKindProgH S b).init)
      (.cons (clampFixedVal (.prod (PB 32) (PB 32)) uv) .nil))
  rw [wireEval_clampPhase1_clamp] at hv ⊢
  rwa [clampFixedVal_eq_self (clampFixedVal_bounded (.prod (PB 32) (PB 32)) uv)]

private theorem auGdhSend_init_core (S : Setup) (b : QueryBudget) {w L : ℕ} (hL : L ≤ 2 ^ 192)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    {x : (Ty.prod (PB 32) (PB 32)).denote}
    (hx : clampFixedBounded (.prod (PB 32) (PB 32)) x)
    (hNF : Fits w (9000000000 + 10 * L + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
      compDelta (clampIn1 (a1g2SendKindProgH S b)).init + 1)) :
    (∀ v ∈ gsupp pqAuthSigAndDdhIface gdhA
        (wireEval (clampIn1 (a1g2SendKindProgH S b)).init (.cons x .nil)),
      ValLev 0 0 0 L _ ((), auGdhStShp) v ∧
        NatLN (9000000000 + 10 * L + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
          compDelta (clampIn1 (a1g2SendKindProgH S b)).init) _ v) ∧
      compQFit gdhA (AuSigQArgInv L false) (clampIn1 (a1g2SendKindProgH S b)).init (.cons x .nil) ∧
      compFitsW w sEnc gdhA (clampIn1 (a1g2SendKindProgH S b)).init (.cons x .nil) :=
  auGdhSend_init_postOK S b hL hbFits hioFits (.cons x .nil) _ le_rfl hNF
    auGdh_envLevCapOk_init (auGdh_envLev_init L hx) ⟨⟨trivial, trivial⟩, trivial⟩

private theorem auGdhSendTight_init_core (S : Setup) (b : QueryBudget) {w L : ℕ} (hL : L ≤ 2 ^ 192)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    {x : (Ty.prod (PB 32) (PB 32)).denote}
    (hx : clampFixedBounded (.prod (PB 32) (PB 32)) x)
    (hNF : Fits w (9000000000 + 10 * L + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
      compDelta (clampIn1 (a1g2SendKindProgH S b)).init + 1)) :
    (∀ v ∈ gsupp pqAuthSigAndDdhIface gdhA
        (wireEval (clampIn1 (a1g2SendKindProgH S b)).init (.cons x .nil)),
      ValLev 0 0 0 L _ ((), auGdhTightStShp) v ∧
        NatLN (9000000000 + 10 * L + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
          compDelta (clampIn1 (a1g2SendKindProgH S b)).init) _ v) ∧
      compQFit gdhA (AuSigQArgInv L false) (clampIn1 (a1g2SendKindProgH S b)).init (.cons x .nil) ∧
      compFitsW w sEnc gdhA (clampIn1 (a1g2SendKindProgH S b)).init (.cons x .nil) :=
  auGdhSendTight_init_postOK S b hL hbFits hioFits (.cons x .nil) _ le_rfl hNF
    auGdh_envLevCapOk_init (auGdh_envLev_init L hx) ⟨⟨trivial, trivial⟩, trivial⟩

private theorem auGdhSendHon_init_core (S : Setup) (b : QueryBudget) {w L : ℕ} (hL : L ≤ 2 ^ 192)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    {x : (Ty.prod (PB 32) (PB 32)).denote}
    (hx : clampFixedBounded (.prod (PB 32) (PB 32)) x)
    (hNF : Fits w (9000000000 + 10 * L + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
      compDelta (clampIn1 (a1g2SendKindProgH S b)).init + 1)) :
    (∀ v ∈ gsupp pqAuthSigAndDdhIface gdhA
        (wireEval (clampIn1 (a1g2SendKindProgH S b)).init (.cons x .nil)),
      ValLev 0 0 0 L _ ((), auGdhHonStShp) v ∧
        NatLN (9000000000 + 10 * L + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
          compDelta (clampIn1 (a1g2SendKindProgH S b)).init) _ v) ∧
      compQFit gdhA (AuSigQArgInv L false) (clampIn1 (a1g2SendKindProgH S b)).init (.cons x .nil) ∧
      compFitsW w sEnc gdhA (clampIn1 (a1g2SendKindProgH S b)).init (.cons x .nil) :=
  auGdhSendHon_init_postOK S b hL hbFits hioFits (.cons x .nil) _ le_rfl hNF
    auGdh_envLevCapOk_init (auGdh_envLev_init L hx) ⟨⟨trivial, trivial⟩, trivial⟩

private theorem auGdhSend_init_st_raw (S : Setup) (b : QueryBudget) (q_cap : ℕ) (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface gdhA
      (wireEval (clampIn1 (a1g2SendKindProgH S b)).init (.cons uv .nil)),
      AuTGdhStOK S b q_cap (auTGdhN0 S b q_cap) v.2 := by
  intro v hv
  have hv0 := auGdhSend_init_gsupp_clamp S b uv hv
  obtain ⟨w', hM, hio⟩ := exists_bigW
    (9 * (4000000 + 10 * 0) + 512 +
      (9000000000 + 10 * 0 + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
        compDelta (clampIn1 (a1g2SendKindProgH S b)).init + 1) + (4000000 + 10 * 0 + 16))
  have hio' : opFitsK * w' * (16 * (w' + 4000000 + 10 * 0 + 16) + 1) < 2 ^ w' :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hio
  have hb' : Fits w' (9 * (4000000 + 10 * 0) + 512) := lt_of_le_of_lt (by omega) hM
  have hN' : Fits w' (9000000000 + 10 * 0 + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
      compDelta (clampIn1 (a1g2SendKindProgH S b)).init + 1) := lt_of_le_of_lt (by omega) hM
  obtain ⟨H1, -, -⟩ := auGdhSend_init_core S b (w := w') (L := 0) (by norm_num) hb' hio'
    (clampFixedVal_bounded (.prod (PB 32) (PB 32)) uv) hN'
  have H := H1 v hv0
  have hS := sendInit_sumCaps_le_kindInit S b
  have hD := sendInit_compDelta_le_kindInit S b
  have hle : 9000000000 + 10 * 0 + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
      compDelta (clampIn1 (a1g2SendKindProgH S b)).init ≤ auTGdhN0 S b q_cap := by
    unfold auTGdhN0; omega
  exact ⟨valLev_mono le_rfl le_rfl le_rfl (Nat.zero_le (q_cap / 9)) a1g2ShadowStTy auGdhStShp H.1.2,
    NatLN.mono hle a1g2ShadowStTy H.2.2⟩

private theorem auTGdhSend_stInit (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhSendR S b w hw0).init (.cons uv .nil)),
      AuTGdhStOK S b q_cap (auTGdhN0 S b q_cap) v.2 := fun v hv =>
  auGdhSend_init_st_raw S b q_cap uv v (auTGdhSend_init_gsupp_raw S b hw0 uv hv)

private theorem auGdhSend_tightInit_raw (S : Setup) (b : QueryBudget) (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface gdhA
      (wireEval (clampIn1 (a1g2SendKindProgH S b)).init (.cons uv .nil)),
      ValLev 0 0 0 0 a1g2ShadowStTy auGdhTightStShp v.2 := by
  intro v hv
  have hv0 := auGdhSend_init_gsupp_clamp S b uv hv
  obtain ⟨w', hM, hio⟩ := exists_bigW
    (9 * (4000000 + 10 * 0) + 512 +
      (9000000000 + 10 * 0 + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
        compDelta (clampIn1 (a1g2SendKindProgH S b)).init + 1) + (4000000 + 10 * 0 + 16))
  have hio' : opFitsK * w' * (16 * (w' + 4000000 + 10 * 0 + 16) + 1) < 2 ^ w' :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hio
  have hb' : Fits w' (9 * (4000000 + 10 * 0) + 512) := lt_of_le_of_lt (by omega) hM
  have hN' : Fits w' (9000000000 + 10 * 0 + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
      compDelta (clampIn1 (a1g2SendKindProgH S b)).init + 1) := lt_of_le_of_lt (by omega) hM
  obtain ⟨H1, -, -⟩ := auGdhSendTight_init_core S b (w := w') (L := 0) (by norm_num) hb' hio'
    (clampFixedVal_bounded (.prod (PB 32) (PB 32)) uv) hN'
  have H := H1 v hv0
  exact H.1.2

private theorem auTGdhSend_tightInit (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) (L4 : ℕ) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhSendR S b w hw0).init (.cons uv .nil)),
      ValLev 0 0 0 L4 a1g2ShadowStTy auGdhTightStShp v.2 := fun v hv =>
  valLev_mono le_rfl le_rfl le_rfl (Nat.zero_le L4) a1g2ShadowStTy auGdhTightStShp
    (auGdhSend_tightInit_raw S b uv v (auTGdhSend_init_gsupp_raw S b hw0 uv hv))

private theorem auGdhSend_honInit_raw (S : Setup) (b : QueryBudget) (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface gdhA
      (wireEval (clampIn1 (a1g2SendKindProgH S b)).init (.cons uv .nil)),
      ValLev 0 0 0 0 a1g2ShadowStTy auGdhHonStShp v.2 := by
  intro v hv
  have hv0 := auGdhSend_init_gsupp_clamp S b uv hv
  obtain ⟨w', hM, hio⟩ := exists_bigW
    (9 * (4000000 + 10 * 0) + 512 +
      (9000000000 + 10 * 0 + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
        compDelta (clampIn1 (a1g2SendKindProgH S b)).init + 1) + (4000000 + 10 * 0 + 16))
  have hio' : opFitsK * w' * (16 * (w' + 4000000 + 10 * 0 + 16) + 1) < 2 ^ w' :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hio
  have hb' : Fits w' (9 * (4000000 + 10 * 0) + 512) := lt_of_le_of_lt (by omega) hM
  have hN' : Fits w' (9000000000 + 10 * 0 + sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
      compDelta (clampIn1 (a1g2SendKindProgH S b)).init + 1) := lt_of_le_of_lt (by omega) hM
  obtain ⟨H1, -, -⟩ := auGdhSendHon_init_core S b (w := w') (L := 0) (by norm_num) hb' hio'
    (clampFixedVal_bounded (.prod (PB 32) (PB 32)) uv) hN'
  have H := H1 v hv0
  exact H.1.2

private theorem auTGdhSend_honInit_gsupp (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) (q_cap : ℕ) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhSendR S b w hw0).init (.cons uv .nil)),
      AuTGdhHonestSt q_cap v.2 := fun v hv =>
  valLev_mono le_rfl le_rfl le_rfl (Nat.zero_le (q_cap / 9)) a1g2ShadowStTy auGdhHonStShp
    (auGdhSend_honInit_raw S b uv v (auTGdhSend_init_gsupp_raw S b hw0 uv hv))

private theorem gdhStShp_mk_local {u v : Bytes}
    {role : ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))} {spk : Option (ℕ × ℕ)} {ctr : ℕ}
    {sim : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy).denote}
    {aux : fgAuthShadowAuxTy.denote}
    (hu : u.length ≤ 32) (hv : v.length ≤ 32)
    (hSim : CShpOK 0 (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy) simShp sim)
    (hAux : CShpOK 0 fgAuthShadowAuxTy auxShp aux) :
    AuTGdhPosCanon32 ((((u, (v, (role, spk))), sim), ctr), aux) :=
  ⟨⟨⟨⟨by show u.length ≤ 32 + 0 * 0; omega,
    ⟨by show v.length ≤ 32 + 0 * 0; omega,
      ⟨⟨fun _ _ => trivial,
        fun _ _ => ⟨fun _ _ => ⟨trivial, trivial, fun h => nomatch h⟩,
          fun _ _ => ⟨trivial, trivial, fun h => nomatch h⟩⟩⟩,
        fun _ _ => ⟨trivial, trivial, fun h => nomatch h⟩, fun h => nomatch h⟩,
      fun h => nomatch h⟩, fun h => nomatch h⟩,
    hSim, fun h => nomatch h⟩, trivial, fun h => nomatch h⟩,
    hAux, fun h => nomatch h⟩

private theorem auTGdhSend_posCanon32_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhSendR S b w hw0).init (.cons uv .nil)),
      AuTGdhPosCanon32 v.2 := by
  intro (v : Unit × a1g2ShadowStTy.denote) hv
  unfold canonAuTGdhSendR at hv
  dsimp only [reSampR, canonAuTruncR, clampIn1] at hv
  rw [gsupp_reSampC_sigDdh hw0] at hv
  change v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
    (wireEval (canonAuTruncC tightWidths (clampPhase1 (a1g2SendKindInit S b))) (.cons uv .nil)) at hv
  have hv1 := gsupp_canonAuTruncC_clampPhase1 (a1g2SendKindInit S b) rfl uv hv
  have hu32 : ((clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)).eval (.cons uv .nil)).1.length ≤ 32 := by
    simp [clampFixedE, Expr.eval, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.eval]
  have hv32 : ((clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)).eval (.cons uv .nil)).2.length ≤ 32 := by
    simp [clampFixedE, Expr.eval, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.eval]
  set uv1 := (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)).eval (.cons uv .nil)
  unfold a1g2SendKindInit at hv1
  obtain ⟨r1, hr1, hv2⟩ := gsupp_canonAuTruncC_bind _ _ _ hv1
  have hvEq := gsupp_canonAuTruncC_ret _ _ hv2
  unfold a1g2SendInitDsl _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV at hr1
  dsimp only [mapComp] at hr1
  obtain ⟨g0, hg0, hr2⟩ := gsupp_canonAuTruncC_bind _ _ _ hr1
  have hrEq := gsupp_canonAuTruncC_ret _ _ hr2
  unfold fgInitSend2Dsl _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV at hg0
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, mapComp] at hg0
  obtain ⟨role, _, hg1⟩ := gsupp_canonAuTruncC_bind _ _ _ hg0
  obtain ⟨spk, _, hg2⟩ := gsupp_canonAuTruncC_bind _ _ _ hg1
  obtain ⟨secb, _, hg3⟩ := gsupp_canonAuTruncC_bind _ _ _ hg2
  have hgEq := gsupp_canonAuTruncC_ret _ _ hg3
  have hv2Eq : v.2 = ((((uv1.1, (uv1.2, (role, spk))),
      (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptySimE
        (.var .vz : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps
          [.bool, .opt (.prod .nat .nat), _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty,
           .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)] .bool))).eval
        (.cons secb (.cons spk (.cons role (.cons uv1 .nil))))),
      min b.q_total (min S.N_spk_tot S.N_recv)),
      (emptyFgAuthShadowAuxE (Γ := [])).eval .nil) := by
    rw [hvEq, hrEq, hgEq]; rfl
  rw [hv2Eq]
  exact gdhStShp_mk_local hu32 hv32 (cShpOK_emptySim_mapExpr _ _) cShpOK_emptyAux

private theorem auTGdhSend_reachInitSt (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhSendR S b w hw0).init (.cons uv .nil)),
      AuthGdhDynXArms.AuTGdhStOKAt S b q_cap (0 + 0) v.2 := by
  intro v hv
  have hS := auTGdhSend_stInit S b hw0 (q_cap := q_cap) uv v hv
  show AuTGdhStOK S b q_cap (auTGdhN0 S b q_cap + (0 + 0) * auTGdhD S b) v.2
  rw [Nat.zero_add, Nat.zero_mul, Nat.add_zero]
  exact hS

private theorem auTGdhSend_reachInitT (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhSendR S b w hw0).init (.cons uv .nil)),
      AuthGdhReach2.AuTGdhTightSt q_cap v.2 := fun v hv =>
  auTGdhSend_tightInit S b hw0 uv (q_cap / 9) v hv

private theorem auTGdhSend_reachInit (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhSendR S b w hw0).init (.cons uv .nil)),
      AuTGdhReach2 S b n 0 0 v.2 ∧ AuTGdhPosCanon32 v.2 :=
  forall_and_of
    (forall_and_of (auTGdhSend_reachInitSt S b (q_cap := n) hw0 uv)
      (auTGdhSend_reachInitT S b (q_cap := n) hw0 uv))
    (auTGdhSend_posCanon32_init S b hw0 uv)

/-! ## §4. `init` `compFitsW`, `exactX`, `compQFit`, `nq`, and `PhaseOKG` Core -/

private theorem auTGdhSend_fitsInit_of (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (uv : Bytes × Bytes) (hUV : GdhInHonest uv)
    (hN0 : auTGdhN0 S b q_cap ≤ N)
    (hbFits : Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)))
    (hNF : Fits w (N + auTGdhD S b + 1)) :
    compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhSendR S b w hw0).init (.cons uv .nil) := by
  have hnoQ : noQB (clampIn1 (a1g2SendKindProgH S b)).init = true := by
    change noQB (.bind (.ret (clampFixedE _ (.var .zero))) (compRename renClamp1 (a1g2SendKindInit S b))) = true
    simp only [noQB, noQB_compRename_local, (a1g2SendKindInit_certs S b).1, Bool.and_self]
  have hS := sendInit_sumCaps_le_kindInit S b
  have hD := sendInit_compDelta_le_kindInit S b
  have hqN : 9000000000 + 10 * (q_cap / 9) + q_cap +
      sumCapsComp (clampIn1 (a1g2SendKindProgH S b)).init +
      compDelta (clampIn1 (a1g2SendKindProgH S b)).init ≤ N := by
    have := hN0; unfold auTGdhN0 at this; omega
  have H := auGdhSend_init_postOK S b hL hbFits hioFits (.cons uv .nil) _ le_rfl
    (lt_of_le_of_lt (by omega) hNF) auGdh_envLevCapOk_init
    (auGdh_envLev_init (q_cap / 9) (clampFixedBounded_gdh hUV)) ⟨⟨trivial, trivial⟩, trivial⟩
  have hwr : WidenRoom w (4000000 + 10 * (q_cap / 9)) :=
    ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hioFits, lt_of_le_of_lt (by omega) hbFits⟩
  have hcap : ∀ g, auAuthSigDdhCapG authAnsCap g ≤ 2 ^ 23 := fun g =>
    auAuthSigDdhCapG_le (by norm_num [authAnsCap]) g
  have hcapW : ∀ g, WidenRoom w (auAuthSigDdhCapG authAnsCap g / 9) := fun g => by
    have hg := hcap g
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hioFits, lt_of_le_of_lt (by omega) hbFits⟩
  have hcapF : ∀ g, Fits w (auAuthSigDdhCapG authAnsCap g) := fun g => by
    have hg := hcap g
    exact lt_of_le_of_lt (by omega) hbFits
  exact compFitsW_canonKiTruncReSamp_authG tightWidths (auAuthSigDdhCapG authAnsCap)
    (pqBaseSampFn w hw0) (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) (by omega) hwr
    (fun _ => hcapW _) (fun g _ => hcapF g) (fun g _ => hcapW g) _
    (redQueriesIn_clampIn1 _ _ (a1g2SendH_inRange S b)).init _
    (RoBothAvlReach.compQFit_of_queriesNone _
      (AuTruncArgLen (4000000 + 10 * (q_cap / 9))) _ (queriesIn_false_of_noQB _ hnoQ) _)
    H.2.2

private theorem auTGdhSend_fitsInit_unbounded {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (x : Bytes × Bytes) (hx : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhSendR S b w hw0).init (.cons x .nil) := by
  have hSide := unboundedAuthSide_toNoWireMax hs
  let hw0 : 0 < w := hw0_of_side hSide
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have h0 := auTGdh_fits_of_side (q_cap := n) hSide (le_authNIO n) (k := 0) (Nat.zero_le _)
  let uv' : Bytes × Bytes := (x.1.take 32, x.2.take 32)
  have huv' : GdhInHonest uv' := ⟨List.length_take_le 32 x.1, List.length_take_le 32 x.2⟩
  have hDF : compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      w sEnc (auTGdhAns w hw0)
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2SendKindInit S b))))
      (.cons uv' .nil) :=
    auTGdhSend_fitsInit_of S b hw0 h0.1 uv' huv' le_rfl h0.2.1 h0.2.2.1
      (fits_drop_zero_step h0.2.2.2)
  change compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
    w sEnc (auTGdhAns w hw0)
    (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2SendKindInit S b))))
    (.cons x .nil)
  rw [canonAuTGdhSendR_init_body_eq_clamp S b w hw0] at hDF ⊢
  obtain ⟨hx1, hx2, _⟩ := gdhWire_cIn_bytes_le hs.2.2.1 x hx
  have hRoom : WidenRoom w (2 ^ 18) := by
    have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
    refine ⟨lt_of_le_of_lt ?_ (lt_of_lt_of_le (by decide : 16 * 192 * (2 * ((2 ^ 18 + 31) / 32 + 1) + 1) < 2 ^ 64) h64),
      lt_of_lt_of_le (by decide) h64⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw192)
  have hHead : exprFitsW w sEnc (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)) (.cons x .nil) :=
    exprFitsW_truncE hRoom (.prod (PB 32) (PB 32)) (.var .zero) (.cons x .nil) trivial ⟨hx1, hx2⟩
  have huv_eq : (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)).eval (.cons uv' .nil) = uv' := by
    rw [clampFixedE_eval, Expr.eval, Env.get]; exact clampFixedVal_eq_self huv'
  have hMem : uv' ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) (auTGdhAns w hw0)
      (wireEval (.ret (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero))) (.cons uv' .nil)) := by
    dsimp only [wireEval]; rw [huv_eq]
    exact gsupp_mem_pure (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) _ _
  obtain ⟨hValUv, hBodyUv⟩ := hDF.2 uv' hMem
  let cBody := reSampC (pqBaseSampFn w hw0) (a1g2SendKindInit S b)
  have hBodyX : compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      w sEnc (auTGdhAns w hw0) (compRename renClamp1 cBody)
      (.cons uv' (.cons x .nil)) := by
    have h1 := (compFitsW_rename (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      w sEnc (auTGdhAns w hw0) cBody renClamp1 (.cons uv' .nil)
      (.cons uv' (.cons uv' .nil))
      (fun {a} v => by cases v with | zero => rfl | succ v' => cases v')).mp hBodyUv
    exact (compFitsW_rename (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      w sEnc (auTGdhAns w hw0) cBody renClamp1 (.cons uv' .nil)
      (.cons uv' (.cons x .nil))
      (fun {a} v => by cases v with | zero => rfl | succ v' => cases v')).mpr h1
  refine ⟨hHead, fun z hz => ?_⟩
  have hz_eq : z = uv' := by
    have hp := gsupp_pure_subset (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (auTGdhAns w hw0) _ hz
    rw [clampFixedE_eval, Expr.eval, Env.get] at hp
    exact hp
  subst hz_eq
  exact ⟨hValUv, hBodyX⟩

private theorem auTGdhSend_xInit_unbounded {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (x : Bytes × Bytes) (hx : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (canonAuTGdhSendR S b w hw0).init (.cons x .nil) ≤ 1000000000 := by
  let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
  have hw64 : 64 ≤ w := hs.1.1
  change exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
    (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
    (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2SendKindInit S b))))
    (.cons x .nil) ≤ 1000000000
  rw [canonAuTGdhSendR_init_body_eq_clamp S b w hw0, exactX_bind_ret]
  have hcl : exprExtra (pqAuthEMF w)
      (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)) (.cons x .nil) =
      (38 * x.1.length + 66) + (38 * x.2.length + 66) := by
    simp only [clampFixedE, PB, exprExtra, Expr.eval, Env.get]
    rw [local_opX_pbytesTakeK hw64, local_opX_pbytesTakeK hw64]
    omega
  let uv' : Bytes × Bytes := (x.1.take 32, x.2.take 32)
  have hr := exactX_compRename (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
    (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
    (reSampC (pqBaseSampFn w hw0) (a1g2SendKindInit S b)) renClamp1
    (.cons uv' .nil)
    (.cons ((clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)).eval (.cons x .nil)) (.cons x .nil))
    (fun {u} v => by cases v with | zero => rfl | succ v' => cases v')
  have hInitBody : exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (a1g2SendKindInit S b)) (.cons uv' .nil) ≤ 2000000 := by
    refine (sendAuExactX_le_of_sampX w hw64 hw0 (auTGdhAns w hw0)
      (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (fun s z => (pqECNatReSampG_sampX (I := pqAuthSigAndDdhIface) w hw0 (pqBaseSampFn w hw0) rfl
        (pqAuthSigDdhQuerySer (w := w) hw0) (auAuthSigDdhCapG authAnsCap) s z).le)
      (reSampC (pqBaseSampFn w hw0) (a1g2SendKindInit S b))
      (by rw [noQB_reSampC]; exact (a1g2SendKindInit_certs S b).1)
      (by rw [compOpsB_reSampC]; exact (a1g2SendKindInit_certs S b).2.1)
      (.cons uv' .nil)).trans ?_
    rw [compSum_reSampC_eq (pqBaseSampFn w hw0) sendAuW0 (sendAuW w hw0)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
    exact (a1g2SendKindInit_certs S b).2.2
  dsimp only [kiSdJ] at hInitBody
  obtain ⟨_, _, hsum⟩ := gdhWire_cIn_bytes_le hs.2.2.1 x hx
  rw [hcl, hr]
  omega

private theorem canonAuTGdhSendR_init_noQB (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    noQB (canonAuTGdhSendR S b w hw0).init = true := by
  change noQB (reSampC (pqBaseSampFn w hw0)
    (canonAuTruncC tightWidths (clampPhase1 (a1g2SendKindInit S b)))) = true
  rw [canonAuTGdhSendR_init_body_eq_clamp S b w hw0]
  simp only [noQB, noQB_compRename_local, noQB_reSampC, (a1g2SendKindInit_certs S b).1, Bool.and_self]

private theorem canonAuTGdhSendR_init_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ)
    (hw0 : 0 < w) (A : AnsPred (kiSdJ w hw0))
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (x : Bytes × Bytes) :
    compQFit (I := kiSdJ w hw0) A Q (canonAuTGdhSendR S b w hw0).init (.cons x .nil) :=
  RoBothAvlReach.compQFit_of_queriesNone (I := kiSdJ w hw0) A Q
    (canonAuTGdhSendR S b w hw0).init
    (queriesIn_false_of_noQB _ (canonAuTGdhSendR_init_noQB S b w hw0)) (.cons x .nil)

private theorem canonAuTGdhSendR_init_nq_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (x : Bytes × Bytes) :
    IsQueryBoundP (wireEval (I := kiSdJ w hw0) (canonAuTGdhSendR S b w hw0).init (.cons x .nil))
      (fun z => z.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  have h0 : (canonAuTGdhSendR S b w hw0).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
    have hq : ∀ {Γ t} (c : Comp pqAtomicOps (kiSdJ w hw0) Γ t),
        noQB c = true → c.queries (fun _ => 1) (fun _ => 0) = 0 := by
      intro Γ t c
      induction c with
      | ret _ | sample _ _ => intro _; rfl
      | query _ _ => intro h; cases h
      | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
          intro h; simp only [noQB, Bool.and_eq_true] at h
          simp [Comp.queries, ih1 h.1, ih2 h.2]
      | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
      | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
          intro h; simp [Comp.queries, ih h]
    exact hq _ (canonAuTGdhSendR_init_noQB S b w hw0)
  exact (wireEval_isQueryBoundP_nq (I := kiSdJ w hw0) (canonAuTGdhSendR S b w hw0).init
    (.cons x .nil)).mono (h0.le.trans (Nat.zero_le _))

set_option linter.style.haveILetI false in
private theorem auTGdhSend_init_core {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (x : Bytes × Bytes) (hx : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTGdhSendR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R
      (canonAuTGdhSendNatRCG S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (auTGdhAns w hw0) R0.initP R0.tInit
      (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
        ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n)
            (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) 0 0 (auTGdhHm S b n) R.σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none R0.initP R0.tInit
          (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x)) →
      (∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
        ∃ a tail, (gdhWire (authGame S)).cAIn.decode out = some (a, tail)) := by
  have hSide := unboundedAuthSide_toNoWireMax hs
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  let hw0 : 0 < w := hw0_of_side hSide
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let nIO := authNIO n
  let R := canonAuTGdhSendR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  have hcap : Fits w authAnsCap :=
    lt_of_lt_of_le (by unfold authAnsCap; decide : authAnsCap < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw64)
  have hGen := canonKiTrunc_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) hcap (clampIn1 (a1g2SendKindProgH S b))
    (by rw [redOpsB_pqAuthMFOpB_clampIn1]; exact a1g2SendH_pqAuthMFOpB S b)
  have hgI := hGen.init (auTGdh_compXB_exactX w hw0 R.init)
  have hLayI := PqCanonTouchedAt.pqCanonLayoutOK (w := w) (nIO := nIO) (auTGdhSend_init_compReq_le S b hw64)
  have htSI_max : 10000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWI := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSI_max hSide.2.2.2
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSI_max
  have hHm0 : pqCanonHB w nIO + auTGdhDeltaInit S b w hw0 n ≤ auTGdhHm S b n := by
    have h0 := auTGdh_hp2Kind_add_fin_le_hm hSide (Nat.zero_le _) (Nat.zero_le _)
    dsimp only at h0
    rw [hp2Kind_zero] at h0
    exact Nat.le_of_add_right_le h0
  have hΔI : pqCanonHB w nIO + ((70 * (nIO + 1) + 30000) + (35 * R.init.cost + 1000000000)) ≤
      pqCanonHB w nIO + auTGdhDeltaInit S b w hw0 n :=
    Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.mul_le_mul_left 35 (canonAuTGdhSendR_init_cost_le S b w hw0)) 1000000000) _) _
  have hinI : InOK w (pqCanonHB w nIO) ((gdhWire (authGame S)).cIn.encode x) :=
    inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 hx
  have hxFit : ValFitsW w sEnc (.prod (PB 32) (PB 32)) x :=
    valFitsW_of_noNatList sEnc (pbPairLay 32 32) rfl x (by rw [pbPair_layEnc]; exact hinI.1)
  have htDI : ndesSlopeTD (pbPairLay 32 32) w ((gdhWire (authGame S)).cIn.encode x).length ≤
      70 * (nIO + 1) + 30000 := pbPairLay_ndesSlopeTD_le hw192 hx
  have htBI : 35 * R.init.cost + exactX (auTGdhAns w hw0) E EC R.init (.cons x .nil) ≤
      35 * R.init.cost + 1000000000 :=
    Nat.add_le_add_left (auTGdhSend_xInit_unbounded hs x hx) _
  have hBoth := natInit_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auTGdhAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.init)
    (pqCanonHB w nIO + auTGdhDeltaInit S b w hw0 n) (auTGdhHm S b n) 1000000000
    (35 * R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 (canonAuTGdhSendNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).init R.init)
    hB (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) rfl (unitSer w []) (unitSer_t w [])
    R.init hgI le_rfl
    ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut
    hWI hLayI hΔI hHm0
    ((gdhWire (authGame S)).cIn.encode x) hinI
    (pbPair_layEnc 32 32 x).symm (pbPair_layOK 32 32 x) hxFit htDI
    (unitSer_tS_le w) (fun _ => rfl) htBI le_rfl (auTGdhSend_fitsInit_unbounded hs x hx)
  refine ⟨phaseOKG_mono_rel hBoth.1 fun _ _ ⟨hd, hinv⟩ =>
      ⟨hd, by dsimp only [NatInv2Kind]; rw [hp2Kind_zero]; exact hinv⟩,
    fun {out c_end} ho => ⟨hBoth.2 ho, ⟨(), out, rfl⟩⟩⟩

/-! ## §5. Challenge-Oracle Query Caps on `a1g2SendKindProgH` (`prim`, `sig`, `ddh`) -/

private theorem a1g2SendKindInit_support_shape (S : Setup) (b : QueryBudget) (uv : Bytes × Bytes)
    {p : Unit × a1g2ShadowStTy.denote}
    (hp : p ∈ support ((a1g2SendKindInit S b).eval (.cons uv .nil))) :
    2 * p.2.1.2 ≤ 2 * min S.N_spk_tot S.N_recv ∧
    p.2.1.1.2.2.1.length = 0 ∧ p.2.2.1.length = 0 ∧
    p.2.1.1.2.2.2.1.length = 0 ∧ p.2.2.2.2.2.1.length = 0 := by
  unfold a1g2SendKindInit at hp
  simp only [Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hp
  rcases hp with ⟨r1, hr1, rfl⟩
  unfold a1g2SendInitDsl _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV at hr1
  dsimp only [mapComp] at hr1
  simp only [Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hr1
  rcases hr1 with ⟨g0, hg0, rfl⟩
  unfold fgInitSend2Dsl _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV at hg0
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, mapComp] at hg0
  simp only [Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hg0
  rcases hg0 with ⟨role, _, spk, _, secb, _, rfl⟩
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  exact Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)

private theorem a1g2SendKindProgH_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    ((a1g2SendKindProgH S b).eval (fun _ => A.1.run) (U, V)).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) := by
  refine ((CostedReduction.queryBound_eval₂ (a1g2SendKindProgH S b)
    (fun q => isPrimQuery q = true) authChalIfacePrimQueryWeight samplerZeroQueryWeight
    pqAuthSigAndDdhIface_primW_hw pqAuthSigAndDdhIface_fwdU_primBound
    (fun t => isAuthSessionQ t = true) (kL := 32)
    (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
      pqAuthSigAndDdhIface_fwdU_primBound _ _).mono
        ((a1g2KindHandleH_primQueries_le S b).trans (by omega)))
    (fun t s ht => by
      change ((a1g2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil))).IsQueryBoundP
        (fun q => isPrimQuery q = true) 32
      rw [a1g2KindHandleH_eval_NS S b s t (by simpa using ht)]
      exact (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
        pqAuthSigAndDdhIface_fwdU_primBound _ _).mono (a1g2KindHandleNS_primQueries_le S b))
    (fun _ => A.1.run) b.q_total (min b.q_on S.N_sess_tot)
    (authAdv_gameBound S b A) (fun _ => authAdv_sessionBound_on S b A) (U, V)).mono ?_).mono
      (le_of_eq (a1g_split_prim_eq_gdhPrimQueryBudget S b))
  dsimp only [a1g2SendKindProgH]
  rw [a1g2SendKindInit_prim_eq]
  have hFin := a1g2KindFinish_prim_le S b
  exact split_arith_kind b.q_total (min b.q_total (min b.q_on S.N_sess_tot)) _ _
    (min_le_left _ _) (by omega) (by omega)

private theorem a1g2SendKindProgH_sigBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((a1g2SendKindProgH S b).eval (fun _ => A.1.run) (U, V))
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) :=
  a1g2KindHandleH_of_init_sigBounded S b (a1g2SendKindInit S b) (a1g2SendKindInit_sig_eq S b)
    (fun uv _ hp => (a1g2SendKindInit_support_shape S b uv hp).1) A U V

private theorem a1g2SendKindProgH_ddhBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((a1g2SendKindProgH S b).eval (fun _ => A.1.run) (U, V))
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) :=
  a1g2KindHandleH_of_init_ddhBounded S b (a1g2SendKindInit S b) (a1g2SendKindInit_ddh_eq S b)
    (fun uv _ hp => (a1g2SendKindInit_support_shape S b uv hp).2) A U V

/-! ## §6. `Arm1PhaseLeaves`, `Arm1HonestLeaves`, `KernelSim1`, `CanonDom1`, & Closed Certificate -/

set_option linter.style.haveILetI false in
private def auTGdhSendDynReach {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : AuthGdhSimMidGsupp.AuTGdhDynReach S b hs :=
  have hSide := unboundedAuthSide_toNoWireMax hs
  have hw0 : 0 < w := hw0_of_side hSide
  have hF := fun {k : ℕ} (hk : k ≤ authKindCounts b 0 + authKindCounts b 1) =>
    AuthGdhFitsSide.auTGdh_fits_of_side (q_cap := n) hSide (AuthGdhHonestReach.le_authNIO n) hk
  have hL : n / 9 ≤ 2 ^ 192 := (hF (k := 0) (Nat.zero_le _)).1
  have hq17 : n / 9 ≤ 2 ^ 17 := AutoPqAuthGdhDX.hq17_of_le_ramWireMax hs.2.2.1
  have hX := AuthGdhXStepNK1Asm.auTGdhXStepN_holds S b hs
  { Reach2 := fun c0 c1 s =>
      AuthGdhReach2.AuTGdhReach2 S b n c0 c1 s ∧ AutoPqAuthGdhDX.AuTGdhPosCanon32 s
    reachInit := fun x _ =>
      AuthGdhReach2.forall_and_of (AuthGdhReach2.auTGdhReach2_init S b (q_cap := n) hw0 x)
        (AutoPqAuthGdhDX.auTGdh_posCanon32_init S b hw0 x)
    reachStep0 := fun {c0 _ _ t} hc0 _ hsum _ ht hR =>
      AuthGdhReach2.forall_and_of (AuthGdhReach2.auTGdhReach2_step0 S b hw0 hL t ht hR.1)
        (AutoPqAuthGdhDX.auTGdh_posCanon32_step S b hs.1.1 hs.1.2 hw0 hs.2.2.1 hR.2 t ht
          (by omega) (fun _ => by omega))
    reachStep1 := fun {_ _ _ t} _ _ hsum hk ht hR =>
      AuthGdhReach2.forall_and_of (AuthGdhReach2.auTGdhReach2_step1 S b hw0 hL t ht hR.1)
        (AutoPqAuthGdhDX.auTGdh_posCanon32_step S b hs.1.1 hs.1.2 hw0 hs.2.2.1 hR.2 t ht
          (by omega) (fun h0 => absurd h0 hk))
    fitsInit := fun x hx => by
      have h0 := hF (k := 0) (Nat.zero_le _)
      have hNF : Fits w (AuthGdhDynXArms.auTGdhN0 S b n + AuthGdhDynXArms.auTGdhD S b + 1) :=
        AuthGdhClosedD.fits_drop_zero_step h0.2.2.2
      exact AuthGdhInitSplit.auTGdh_fitsInit_of (q_cap := n)
        (N := AuthGdhDynXArms.auTGdhN0 S b n) S b hw0 hL x hx (Nat.le_refl _) h0.2.1 h0.2.2.1 hNF
    fitsStep := fun {c0 c1 _ t} hc0 hc1 _ _ _ ht hR => by
      have h := hF (k := c0 + c1) (by omega)
      exact AuthGdhDynXStep.auTGdh_fitsStep_of S b hw0 hL t ht (Nat.le_add_right _ _) hR.1.1
        h.2.1 h.2.2.1 h.2.2.2
    fitsFin := fun {c0 c1 _} bv hc0 hc1 _ hR => by
      have h := hF (k := c0 + c1) (by omega)
      exact AuthGdhDynXStep.auTGdh_fitsFin_of S b hw0 hL bv (Nat.le_add_right _ _) hR.1.1
        h.2.1 h.2.2.1 h.2.2.2
    xInit := fun _ x hx =>
      AuthGdhSimMid.auTGdh_xInit_unbounded hs x (gdhInHonest_cIn_len_le hs.2.1 hx)
    costXStep := fun hw64 {_ _ s t} hc0 hc1 hsum hk0 hk1 ht hR =>
      AuthGdhSimMid.auTGdh_costXStep_of_xStep S b hw0 s t (hX hw64 hc0 hc1 hsum hk0 hk1 ht hR.1 hR.2)
    xFin := fun hw64 {_ _ s} bv _ _ _ hR =>
      AutoPqAuthGdhDX.auTGdh_costXFin_of_stOK S b n hw64 hs.1.2 hw0 s bv hR.2
    respStep := fun {_ _ s t} _ _ _ _ _ ht hR =>
      AuthGdhReach2.auTGdhReach2_resp S b hw0 hL t ht hR.1
        (AuthGdhHonNoDh.auTGdh_handle_noDh S b hw0 s _)
    qShortStepOn := fun {_ _ _ t} _ _ _ _ ht hR =>
      AuthGdhDynXStep.auTGdh_qShortStep S b hw0 hq17 t ht (Nat.le_add_right _ _) hR.1.1
    qShortStepOn_shortDom := fun {_ _ _ t} _ _ _ _ ht hR =>
      AuthGdhDynXShort.auTGdh_qShortStep_shortDom S b hw0 hq17 t ht (Nat.le_add_right _ _) hR.1.1 }

private theorem auTGdhSend_finish_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : a1g2ShadowStTy.denote) (bv : Bool) :
    IsQueryBoundP
      (wireEval (I := kiSdJ w hw0) (canonAuTGdhSendR S b w hw0).finish (.cons s (.cons bv .nil)))
      (fun z => z.isRight = true) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  rw [canonAuTGdhSendR_finish_eq]
  exact nq_fin_cast_R hw0 (localCanonAuTGdhR_eq_canonAuTGdhR S b w hw0)
    (localCanonAuTGdh_finish_nq_le S b hw0) s bv

private theorem auTGdhSend_handle_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : a1g2ShadowStTy.denote) (t : AuthQuery S) (kk : Fin 2) (hk : (authGame S).kind t = kk.val) :
    IsQueryBoundP
      (wireEval (I := kiSdJ w hw0) (canonAuTGdhSendR S b w hw0).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (fun z => z.isRight = true) (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk) := by
  rw [canonAuTGdhSendR_handle_eq]
  exact nq_step_cast_R hw0 (localCanonAuTGdhR_eq_canonAuTGdhR S b w hw0)
    (localCanonAuTGdh_handle_nq_le S b hw0) s t kk hk

private theorem auTGdhSend_handle_noDh (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : a1g2ShadowStTy.denote) (q : (authCodec S).Q.denote)
    (v : (authCodec S).R.denote × a1g2ShadowStTy.denote)
    (hv : v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (I := kiSdJ w hw0) (canonAuTGdhSendR S b w hw0).handle (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  rw [canonAuTGdhSendR_handle_eq] at hv
  exact noDh_cast_R hw0 (CanonAuthLeafOK.nativeAnsAG_reSamp_eq pqAuthSigDdhAnsBridge
      (pqBaseSampFn w hw0) (auAuthSigDdhCapG authAnsCap))
    (localCanonAuTGdhR_eq_canonAuTGdhR S b w hw0)
    (localCanonAuTGdh_handle_noDhSecrets S b hw0 authAnsCap) s q v hv

private theorem fin_core_2_cast {S : Setup} {b : QueryBudget} {w n : ℕ} {hw0 : 0 < w}
    {snap : RAMSnapshot numRegs} {s : a1g2ShadowStTy.denote} {bv : Bool}
    {p₁ p₂ : _root_.MainSecurity.RAMProgram numRegs} {t₁ t₂ : ℕ}
    {c₁ c₂ : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      [a1g2ShadowStTy, .bool] (PB 32)}
    (hp : p₁ = p₂) (ht : t₁ = t₂) (hc : c₁ = c₂) :
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    (PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (auTGdhAns w hw0) p₂ t₂ snap
      ((gdhWire (authGame S)).cAOut.encode bv) c₂ (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) => p.1 = (pbSer w 32 []).bits o) ∧
      ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
        ∀ {out : List Bool} {c_end : RAMCfg numRegs},
          some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
            (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none p₂ t₂ snap
              ((gdhWire (authGame S)).cAOut.encode bv)) →
          ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n))) →
    (PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (auTGdhAns w hw0) p₁ t₁ snap
      ((gdhWire (authGame S)).cAOut.encode bv) c₁ (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) => p.1 = (pbSer w 32 []).bits o) ∧
      ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
        ∀ {out : List Bool} {c_end : RAMCfg numRegs},
          some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
            (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none p₁ t₁ snap
              ((gdhWire (authGame S)).cAOut.encode bv)) →
          ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n))) := by
  subst hp; subst ht; subst hc; exact id

private noncomputable def auTGdhSendPhaseLeaves (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Arm1PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) pqChalAnsBudget (gdhWire (authGame S))
      (authM5GdhSendRed S b w n) :=
  let hSide := unboundedAuthSide_toNoWireMax hs
  let hw0 : 0 < w := hw0_of_side hSide
  let D := auTGdhSendDynReach hs
  arm1PhaseLeaves_cast_tr (authM5GdhSendRed_at_hw0 S b hs.1.1 hw0 n).symm
    (auTGdhPhaseLeaves_of_R_rc S b hw0 (canonAuTGdhSendR S b w hw0)
      (canonAuTGdhSendNatRCG S b hs.1.1 n (canonAuthHeadlineFuels S b n))
      (canonAuthHeadlineFuels S b n).gdhKs
      (auTGdhDeltaInit S b w hw0 n) (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) (auTGdhHm S b n)
      (fun c0 c1 s => AuTGdhReach2 S b n c0 c1 s ∧ AuTGdhPosCanon32 s)
      (auTGdhSend_reachInit S b hw0)
      (fun hc0 hc1 hsum h0 ht hR => by
        rw [canonAuTGdhSendR_handle_eq]
        exact D.reachStep0 hc0 hc1 hsum h0 ht hR)
      (fun hc0 hc1 hsum h1 ht hR => by
        rw [canonAuTGdhSendR_handle_eq]
        exact D.reachStep1 hc0 hc1 hsum h1 ht hR)
      (auTGdhSend_init_core hs)
      (fun snap (s : a1g2ShadowStTy.denote) bv hc0 hc1 hsum hN hR2 => by
        dsimp only
        rw [compileRedB_finishP_auth, compileRedB_tFin_auth]
        change NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (auTGdhDeltaInit S b w hw0 n)
          (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) _ _ (auTGdhHm S b n) a1g2ShadowStTy snap s at hN
        have hF := (auTGdh_fin_core hSide D snap s bv hc0 hc1 hsum hN hR2).2
        rw [compileRedB_finishP_auth, compileRedB_tFin_auth] at hF
        exact fin_core_2_cast
          (compilePhase_fin_congr
            (canonAuTGdhSendNatRCG_fin_eq S b hs.1.1 n (canonAuthHeadlineFuels S b n))
            (canonAuTGdhSendR_finish_eq S b w hw0))
          (phaseFuel_fin_congr (k := 35)
            (canonAuTGdhSendNatRCG_fin_eq S b hs.1.1 n (canonAuthHeadlineFuels S b n))
            (canonAuTGdhSendR_finish_eq S b w hw0))
          (canonAuTGdhSendR_finish_eq S b w hw0) hF)
      (fun snap (s : a1g2ShadowStTy.denote) t hc0 hc1 hlt hk0 hk1 hlen hN hR2 => by
        dsimp only
        rw [canonAuTGdhSendNatRCG_step_eq, canonAuTGdhSendR_handle_eq]
        change NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (auTGdhDeltaInit S b w hw0 n)
          (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) _ _ (auTGdhHm S b n) a1g2ShadowStTy snap s at hN
        have h := auTGdh_step_core hSide le_rfl D snap s t hc0 hc1 hlt hk0 hk1 hlen hN hR2
        exact ⟨h.2.1, h.2.2.1⟩)
      (canonAuTGdhSendR_init_compQFit_of S b w hw0 (auTGdhShortAns w hw0) AuSigDdhShortDom)
      (fun s bv => by
        rw [canonAuTGdhSendR_finish_eq]
        exact canonAuTGdhR_finish_compQFit_of S b w hw0 (auTGdhShortAns w hw0)
          AuSigDdhShortDom auSigDdhShortDom_of_not_var (.cons s (.cons bv .nil)))
      (fun hc0 hc1 hsum h0 ht hR => by
        rw [canonAuTGdhSendR_handle_eq]
        exact D.qShortStepOn_shortDom hc0 hc1 hsum h0 ht hR)
      (fun s t hk => by
        rw [canonAuTGdhSendR_handle_eq]
        exact canonAuTGdhR_handle_kind1_compQFit_of S b w hw0 (auTGdhShortAns w hw0)
          AuSigDdhShortDom auSigDdhShortDom_of_not_var s t hk)
      (canonAuTGdhSendR_init_nq_le S b w hw0)
      (auTGdhSend_finish_nq_le S b hw0)
      (auTGdhSend_handle_nq_le S b hw0)
      (auTGdhSend_handle_noDh S b hw0))

private noncomputable def auTGdhSendHonestLeaves (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Arm1HonestLeaves b w n (authKindCounts b) GdhInHonest SigDdhAnsHonest (gdhWire (authGame S))
      (authM5GdhSendRed S b w n) :=
  let hSide := unboundedAuthSide_toNoWireMax hs
  let hw0 : 0 < w := hw0_of_side hSide
  let D := auTGdhSendDynReach hs
  arm1HonestLeaves_cast_tr (authM5GdhSendRed_at_hw0 S b hs.1.1 hw0 n).symm
    (auTGdhHonestLeaves_of_R_rc S b hw0 hs.2.1 (canonAuTGdhSendR S b w hw0)
      (canonAuTGdhSendNatRCG S b hs.1.1 n (canonAuthHeadlineFuels S b n))
      (canonAuthHeadlineFuels S b n).gdhKs
      (auTGdhDeltaInit S b w hw0 n) (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) (auTGdhHm S b n)
      (fun c0 c1 s => AuTGdhReach2 S b n c0 c1 s ∧ AuTGdhPosCanon32 s) (AuTGdhHonestSt n)
      (auTGdhSend_reachInit S b hw0)
      (fun hc0 hc1 hsum h0 ht hR => by
        rw [canonAuTGdhSendR_handle_eq]
        exact D.reachStep0 hc0 hc1 hsum h0 ht hR)
      (fun hc0 hc1 hsum h1 ht hR => by
        rw [canonAuTGdhSendR_handle_eq]
        exact D.reachStep1 hc0 hc1 hsum h1 ht hR)
      (fun x => AuthGdhHonestReach.forall_gsupp_honAns hw0 _ _
        (auTGdhSend_honInit_gsupp S b hw0 x n))
      (fun {_ t} ht hs' v hv => by
        rw [canonAuTGdhSendR_handle_eq] at hv
        exact ⟨AuthGdhHonestReachN.auTGdh_honRespLenN hSide ht hs' v hv,
          AuthGdhHonestReach.auTGdh_honPres_side_hon hSide (AuthGdhHonestReach.le_authNIO n)
            t ht hs' v hv⟩)
      (fun x hx => (auTGdhSend_init_core hs x hx).1)
      (fun snap (s : a1g2ShadowStTy.denote) t hc0 hc1 hlt hk0 hk1 hlen hN hR2 => by
        dsimp only
        rw [canonAuTGdhSendNatRCG_step_eq, canonAuTGdhSendR_handle_eq]
        change NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (auTGdhDeltaInit S b w hw0 n)
          (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) _ _ (auTGdhHm S b n) a1g2ShadowStTy snap s at hN
        exact (auTGdh_step_core hSide le_rfl D snap s t hc0 hc1 hlt hk0 hk1 hlen hN hR2).2.1)
      (canonAuTGdhSendR_init_compQFit_of S b w hw0 (auTGdhAns w hw0)
        (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)))
      (fun hc0 hc1 hsum h0 ht hR => by
        rw [canonAuTGdhSendR_handle_eq]
        exact D.qShortStepOn hc0 hc1 hsum h0 ht hR)
      (fun s t hk => by
        rw [canonAuTGdhSendR_handle_eq]
        exact canonAuTGdhR_handle_kind1_compQFit_of S b w hw0 (auTGdhAns w hw0)
          (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) authSigDdhDomShort_of_not_var s t hk)
      (auTGdhSend_handle_noDh S b hw0))

set_option linter.style.haveILetI false in
private theorem auTGdhSend_kernel_of_ans (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (Ans' : AnsPred pqAuthSigAndDdhIface)
    (hAns : ∀ g x y, Ans' g x y → auTGdhAns w (hw0_of_side (unboundedAuthSide_toNoWireMax hs)) g x y)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : AllGameQueriesFit n oa) (x : Bytes × Bytes) (huv : GdhInHonest x) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths)
      (pqBaseSampFn w (hw0_of_side (unboundedAuthSide_toNoWireMax hs)))
      Ans' (canonAuTruncR tightWidths (clampIn1 (a1g2SendKindProgH S b)))
      (gdhWire (authGame S)) (authM5GdhSendRed S b w n) w b.q_total oa x := by
  have hSide := unboundedAuthSide_toNoWireMax hs
  have hw64 : 64 ≤ w := hs.1.1
  let hw0 : 0 < w := hw0_of_side hSide
  let D := auTGdhSendDynReach hs
  let B_ws := pqAuthSigDdhWireSecW tightWidths
  let f := pqBaseSampFn w hw0
  letI := B_ws.domCodec
  letI := B_ws.pairCodec
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  rw [authM5GdhSendRed_at_hw0 S b hw64 hw0 n]
  let nIO := authNIO n
  let R := canonAuTGdhSendR S b w hw0
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuTGdhSendNatRCG S b hw64 n F
  let ws := (gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))
  have hws_game : ws.game = authGame S := rfl
  unfold KernelSim1 Link.KernelSim1Aux
  exact kernel_eq_phasesR_reach2 R w RAMMacros.none sEnc (auTGdhAns w hw0)
    (fun t => ((authGame S).encQ t).length ≤ n)
    (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.init R.init)
    (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
    (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.fin R.finish)
    (phaseFuel 35 rc.init R.init)
    (phaseFuel 35 rc.step R.handle)
    (phaseFuel 35 rc.fin R.finish)
    F.gdhKs ws
    (fun c0 c1 snap s => NatInv2Kind w sEnc (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n)
      (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) c0 c1 (auTGdhHm S b n) R.σ snap s)
    D.Reach2 x b.q_total (authKindCounts b 0) (authKindCounts b 1)
    (auTGdhSend_reachInit S b hw0 x)
    (fun c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR v hv => by
      rw [hws_game] at hk0 hk1 ⊢
      rw [show R.handle = (canonAuTGdhR S b w hw0).handle from canonAuTGdhSendR_handle_eq S b w hw0] at hv
      by_cases h0 : (authGame S).kind t = 0
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact D.reachStep0 (hk0 h0) hc1 hklt h0 ht hR v hv
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact D.reachStep1 hc0 (hk1 h0) hklt h0 ht hR v hv)
    (auTGdhSend_init_core hs x (gdhInHonest_cIn_len_le hs.2.1 huv)).1
    (fun c0 c1 t snap (s : a1g2ShadowStTy.denote) hklt hc0 hc1 hk0 hk1 ht hInv hR => by
      rw [hws_game] at hk0 hk1 ⊢
      rw [show rc.step = (CanonAuFuelsT.canonAuTGdhNatRCG S b hw64 n F).step from
            canonAuTGdhSendNatRCG_step_eq S b hw64 n F,
          show R.handle = (canonAuTGdhR S b w hw0).handle from canonAuTGdhSendR_handle_eq S b w hw0]
      exact (auTGdh_step_core hSide le_rfl D snap s t hc0 hc1 hklt hk0 hk1 ht hInv hR).1)
    (fun c0 c1 snap (s : a1g2ShadowStTy.denote) bv hc0 hc1 hsum hInv hR => by
      rw [show rc.fin = (CanonAuFuelsT.canonAuTGdhNatRCG S b hw64 n F).fin from
            canonAuTGdhSendNatRCG_fin_eq S b hw64 n F,
          show R.finish = (canonAuTGdhR S b w hw0).finish from canonAuTGdhSendR_finish_eq S b w hw0]
      exact (auTGdh_fin_core hSide D snap s bv hc0 hc1 hsum hInv hR).1)
    (fun _ => oa) (fun _ => hQ) (fun _ => hQ0) (fun _ => hQ1) (fun _ => hFit)
    (Computational.Proofs.WordRAM.Compile.StatefulChal.implA (kiSdJ w hw0) Ans')
    (answersIn_implA_mono hAns)

private theorem auTGdhSend_dom_of_bounds (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A₀ : AnsPred (kiSdJ w (hw0_of_side (unboundedAuthSide_toNoWireMax hs))))
    (Q_dom₀ : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hQ₀ : ∀ g z, AuthGdhSimMidGsupp.isVarSigDdhTag g = false → Q_dom₀ g z)
    (hStepOn :
      let hw0 := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
      let D := auTGdhSendDynReach hs
      ∀ {c0 c1 : ℕ} {s : (canonAuTGdhR S b w hw0).σ.denote} {t : _root_.SignalPqxdh.AuthQuery S},
        c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
        (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n →
        D.Reach2 c0 c1 s →
        compQFit (I := kiSdJ w hw0) A₀ Q_dom₀
          (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (Ans' : AnsPred pqAuthSigAndDdhIface)
    (hAns₀ : ∀ g z y, Ans' g z y → A₀ g z y)
    (hAns : ∀ g z y, Ans' g z y → auTGdhAns w (hw0_of_side (unboundedAuthSide_toNoWireMax hs)) g z y)
    (Q_dom : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hQdom : ∀ g z, Q_dom₀ g z → Q_dom g z)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : AllGameQueriesFit n oa) (x : Bytes × Bytes) :
    CanonDom1 (pqBaseSampFn w (hw0_of_side (unboundedAuthSide_toNoWireMax hs))) Ans' Q_dom
      (canonAuTruncR tightWidths (clampIn1 (a1g2SendKindProgH S b))) oa x :=
  let hw0 := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
  let D := auTGdhSendDynReach hs
  canonDom1_auTGdh_of_R S b hw0
    (canonAuTruncR tightWidths (clampIn1 (a1g2SendKindProgH S b)))
    (canonAuTGdhSendR S b w hw0) rfl D.Reach2 x
    (auTGdhSend_reachInit S b hw0 x)
    (fun hc0 hc1 hsum h0 ht hR => by
      rw [canonAuTGdhSendR_handle_eq]
      exact D.reachStep0 hc0 hc1 hsum h0 ht hR)
    (fun hc0 hc1 hsum h1 ht hR => by
      rw [canonAuTGdhSendR_handle_eq]
      exact D.reachStep1 hc0 hc1 hsum h1 ht hR)
    A₀ Q_dom₀
    (canonAuTGdhSendR_init_compQFit_of S b w hw0 A₀ Q_dom₀ x)
    (fun hc0 hc1 hsum h0 ht hR => by
      rw [canonAuTGdhSendR_handle_eq]
      exact hStepOn hc0 hc1 hsum h0 ht hR)
    (fun s t hk => by
      rw [canonAuTGdhSendR_handle_eq]
      exact canonAuTGdhR_handle_kind1_compQFit_of S b w hw0 A₀ Q_dom₀ hQ₀ s t hk)
    (fun s bv => by
      rw [canonAuTGdhSendR_finish_eq]
      exact canonAuTGdhR_finish_compQFit_of S b w hw0 A₀ Q_dom₀ hQ₀ (.cons s (.cons bv .nil)))
    Ans' hAns₀ hAns Q_dom hQdom oa hQ hQ0 hQ1 hFit

/-- **Closed Audit-M5 Arm 3 (`gdhSend`)**: `a1g2SendKindProg` Word-RAM certificate
(`0` open hypotheses). -/
def authM5GdhSendCert_closed (S : Setup) : AuthM5GdhSendCert S where
  red := authM5GdhSendRed S
  tight b w n hs := by
    rw [authM5GdhSendRed_of_ge64 S b hs.1.1 n]
    exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
      (auth_gdhSend_rawStats hs (canonAuthHeadlineFuels S b n)) natFieldBits_two_pow_22_le
  res b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_gdhSend_fuels_okT S b hs
    have hCH := arm1ChainHonest_of_leaves (auTGdhSendPhaseLeaves S b hs)
      (auTGdhSendHonestLeaves S b hs)
    have hQC :
        ∀ x, GdhInHonest x → ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n → ∀ oa,
          AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa →
          AuthAdvOK S b oa →
          ∀ j : Fin 3,
            IsQueryBoundP
              (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := primSpec + sigAndDdhSpec)
                  pqChalAnsBudget)
                ((authM5GdhSendRed S b w n).evalKernel w RAMMacros.none (gdhWire (authGame S))
                  (fun _ => oa) x b.q_total))
              (fun q => UnboundedAssembly.liftChalPred
                (W := _root_.MainSecurity.specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)
                (gdhChalPreds j) q = true)
              (![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] j) := by
      intro x huv _ oa hAdv hAdvOK
      let hSide := unboundedAuthSide_toNoWireMax hs
      let hw0 : 0 < w := hw0_of_side hSide
      let D := auTGdhSendDynReach hs
      obtain ⟨hQ, hQ0, hQ1, hFit⟩ := advGameBounded_to_kindBounds hAdv
      let Ans' : AnsPred pqAuthSigAndDdhIface := fun g x' y =>
        (∃ a : (primSpec + sigAndDdhSpec).Range ((pqAuthSigDdhWireSecW tightWidths).toQ g x'),
          ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
            ((pqAuthSigDdhWireSecW tightWidths).toQ g x') a ∧
          (pqAuthSigDdhWireSecW tightWidths).ansBack g x' a = y) ∧
        nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) g x' y
      exact au_tgdh_queryCaps_of_ans_of hw0 (a1g2SendKindProgH S b) (a1g2SendH_inRange S b)
        (a1g2SendKindProgH_ddhBounded S b) (a1g2SendKindProgH_sigBounded S b)
        (a1g2SendKindProgH_primBounded S b) Ans' AuSigDdhShortDom
        (fun g x' a hq ha => ⟨⟨a, ha, rfl⟩, auSigDdh_hAns_shortDom g x' a hq ha⟩)
        hAdvOK
        (auTGdhSend_kernel_of_ans S b hs Ans' (fun _ _ _ h => h.2) oa hQ hQ0 hQ1 hFit x huv)
        (auTGdhSend_dom_of_bounds S b hs (auTGdhShortAns w hw0) AuSigDdhShortDom
          auSigDdhShortDom_of_not_var D.qShortStepOn_shortDom Ans'
          (primShortAns_to_auTGdhShortAns hw0) (fun _ _ _ h => h.2)
          AuSigDdhShortDom (fun _ _ h => h) oa hQ hQ0 hQ1 hFit x)
    rw [authM5GdhSendRed_of_ge64 S b hs.1.1 n] at hCH hQC ⊢
    exact authM5_res1_of_raw (auth_gdhSend_rawStats hs (canonAuthHeadlineFuels S b n))
      ⟨h1, h2, h3, hCH.chain_halts, hCH.honestResp, hQC⟩
  adv_eq b w n hs A hFit P hP hSpqr := by
    have hw0 : 0 < w := by have := hs.1.1; omega
    let hSide := unboundedAuthSide_toNoWireMax hs
    let D := auTGdhSendDynReach hs
    obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
    have hBnd := pqxdhAuth1KeyKind_gdhSend_bounded S b A
    exact authM5_gdh_adv_eq hs.1 (a1g2SendKindProg S b) (a1g2SendKindProgH S b)
      (a1g2SendH_inRange S b) hP hSpqr
      (fun U V hUV => kernelSim1_congr_hw (hw0_of_side hSide) hw0
        (auTGdhSend_kernel_of_ans S b hs
          (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
          (fun _ _ _ h => h) A.1.run hQ hQ0 hQ1 hFit (U, V) hUV))
      (fun U V _ => canonDom1_congr (pqBaseSampFn_proof_irrel w (hw0_of_side hSide) hw0) rfl
        (auTGdhSend_dom_of_bounds S b hs (auTGdhAns w (hw0_of_side hSide))
          (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) authSigDdhDomShort_of_not_var
          D.qShortStepOn
          (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
          (fun _ _ _ h => h) (fun _ _ _ h => h)
          (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ _ h => h)
          A.1.run hQ hQ0 hQ1 hFit (U, V)))
      (fun U V hUV => a1g2SendKindProgH_elim S b P hP (fun _ => A.1.run) (U, V) hUV)
      (a1g2SendKindProgH_primBounded S b A)
      hBnd.1 hBnd.2.1

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhSendCert
