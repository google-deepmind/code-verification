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
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHChalBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHRefine
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompileCodec2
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
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhRecv
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightLink
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Compile.QueriesInTac
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidQFit
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhTrunc58
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCerts
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvDX
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvHonest
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhDX
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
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
# Closed Audit-M5 Word-RAM Certificate for `Auth.gdhRecv` (`AuthM5GdhRecvCert`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Closes **Arm 4 / 10 (`gdhRecv`)**: `authM5GdhRecvCert_closed (S : Setup) : AuthM5GdhRecvCert S`.

Assembles the full Word-RAM tight (`2 ^ 30`), resource (`2 ^ 38`), simulation (`KernelSim1`),
query-domain (`CanonDom1`), honest-run (`Arm1HonestLeaves`), and advantage-equality
(`GapDhWithSign`) certificate for `a1g2RecvKindProgH` from:
* `PqMFAuthM5GdhRecv` (`canonAuTGdhRecvR`, `gdhRecvFuels`, `gdhRecvSplitNums`, `au_gdhRecv_fuels_okT`,
  `auth_gdhRecv_rawStats`);
* `AuthM5GdhRecvDX` (`AuTGdhRecvPosCanon32`, `auTGdhRecv_costXFin_of_stOK`,
  `auTGdhRecv_handle_exactX_le`);
* `AuthM5GdhRecvReach` (`AuTGdhRecvReach2`, `fits`, `qShortStep`, `respStep`, `noDh`, `hp_le_hm`,
  `nq_le`);
* `AuthM5GdhRecvHonest` (`AuTGdhRecvHonestSt`, `auTGdhRecv_honInit_gsupp_hon`,
  `auTGdhRecv_honStep`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCert

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec OracleRAMTransducer RAMCfg
  RAMMacros RAMSnapshot ShortAnsAt ramRunPhase ramWireMax runnerIOK stepFuel)
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty Var atomicPureOps bits pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes QueryBudget Setup authSpec
  gdhPrimQueryBudget primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec authQT authRT pqAuthSigAndDdhIface
  sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin gdhWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (sampleSpkPair2C)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (exprWork_le_opCharge opCharge)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename mapComp tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
  (pqxdhAuth1KeyKind_gdhRecv_bounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery
  emptyFgAuthShadowAuxE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_genSPKH
  a1gArm_roRootQueryH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (a1g2RecvInitDsl a1g2RecvKindFinish a1g2RecvKindInit a1g2RecvKindProg a1g2RecvShadowStTy
   a1gRecvLiftA1gArm fgInitRecv2Dsl sampleRoleRecv2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH
  (a1g2RecvKindHandleH a1g2RecvKindProgH a1gRecvArm_recvH a1gRecvArm_sendH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHChalBounds
  (a1g2RecvKindProgH_ddhBounded a1g2RecvKindProgH_sigBounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost
  (a1g2RecvKindProgH_primBounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHRefine
  (a1g2RecvKindProgH_elim)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB compOps_of_compOpsB
  redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit compileRedB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX exprExtra_eq_exprWork)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp numRegs
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (compFitsW_rename)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_opTableOKSize_opB
  pqAuthMFOpB pqAuthMFOpB_of_pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhRecv (a1g2RecvH_finish_nb a1g2RecvH_finish_pb
  a1g2RecvH_handle_nb a1g2RecvH_handle_pb a1g2RecvH_inRange a1g2RecvH_init_nb a1g2RecvH_init_pb
  a1g2RecvH_pqAuthMFOpB a1g2RecvKindProgH_splitCert au_gdhRecv_fuels_okT authM5GdhRecvRedOf
  auth_gdhRecv_rawStats canonAuTGdhRecvNatRCG canonAuTGdhRecvR gdhRecvFuels gdhRecvSplitNums)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t pbSer_t unitSer_t)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns auTGdhShortAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (hw0_of_side le_authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2 (forall_and_of)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (AuthGdhSideNoWireMax
  unboundedAuthSide_toNoWireMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCaps (au_tgdh_queryCaps_of_ans_of)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost (canonKiTrunc_pqAuthEMFG_redGenOK1HT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp (AuSigDdhShortDom auTGdh_compXB_exactX
  authGame_kind_Zero_or_One authQLay_ndesSlopeTD_le authSigDdhDomShort_of_not_var
  auSigDdhShortDom_of_not_var boolLay_ndesSlopeTD_le compilePhase_natHandlePC_indep_t
  gsupp_mem_pure inOK_pqCanonHB_of_len_le isVarSigDdhTag pbPairLay_ndesSlopeTD_le phaseOKG_mono_rel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit (gdhInHonest_cIn_len_le
  gdhWire_cIn_bytes_le local_opX_pbytesTakeK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidQFit (auSigDdh_hAns_shortDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimRes (advGameBounded_to_kindBounds
  answersIn_implA_mono arm1HonestLeaves_cast_tr arm1PhaseLeaves_cast_tr auTGdhHonestLeaves_of_R_rc
  auTGdhPhaseLeaves_of_R_rc canonDom1_auTGdh_of_R canonDom1_congr compileRedB_congr_hw
  kernelSim1_congr_hw pqBaseSampFn_proof_irrel primShortAns_to_auTGdhShortAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhTrunc58 (gdh58ExtraB queriesIn_and)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCerts (cGrFin.cert grFin.cert grFin.r)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvDX (AuTGdhRecvPosCanon32
  auTGdhRecv_costXFin_of_stOK auTGdhRecv_handle_exactX_le auTGdhRecv_posCanon32_init
  auTGdhRecv_posCanon32_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvHonest (AuTGdhRecvHonestSt
  auTGdhRecv_honInit_gsupp_hon auTGdhRecv_honStep)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvReach (AuTGdhRecvReach2
  auTGdhRecv_finish_nq_le auTGdhRecv_fitsFin_of auTGdhRecv_fitsInit_of auTGdhRecv_fitsStep_of
  auTGdhRecv_fits_of_side auTGdhRecv_handle_noDh auTGdhRecv_handle_nq_le auTGdhRecv_hp_le_hm
  auTGdhRecv_init_nq_le auTGdhRecv_qShortStep auTGdhRecv_qShortStep_shortDom auTGdhRecv_reachInit
  auTGdhRecv_reachStep0 auTGdhRecv_reachStep1 auTGdhRecv_respStep)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase (authM5_gdh_adv_eq
  kernel_eq_phasesR_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5GdhRecvCert authM5_res1_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhDX (hq17_of_le_ramWireMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX (auSigDdh_exactX_and_shp_of_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncQuery
  canonAuTruncR pureEval?_canonAuTruncQuery redOpsB_canonAuTruncR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT (canonAuthHeadlineRedsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange PBT
  canonAuthPTagQuery mapQueryComp pqAuthSigDdhWireSecW tightWidths widenAeadDom widenDmkDom
  widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (exactX_bind_ret exactX_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (cost_canonKiTruncQuery_ki)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (exprFitsW_truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort CanonDom1
  redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds isGameKind0B
  isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal_eq_self clampIn1 clampPhase1 needsClamp reSampC_compRename
  redOpsB_pqAuthMFOpB_clampIn1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums authNIO_ge_n costAtS_reSampC
  cost_widenPBE_le_succ mapQueryComp_costAtS_le_mul pqCanonKindListOffOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1HonestLeaves Arm1PhaseLeaves
  arm1ChainHonest_of_leaves canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (compOpsB_reSampC compSum_reSampC_eq
  exactX_le_compSum_noQ kiCw kiLitOpB kiLitOpB_pqMFOpB mapQueryComp_eq_self_of_noQB noQB
  noQB_reSampC pqSz_le_kiLitSz queriesIn_false_of_noQB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK
  natFin_phaseOKG_and_touched_at natInit_phaseOKG_and_touched_at natStep_phaseOKG_and_touched_at
  phaseOKG_of_genOKCF pqCanon1HpOffOn pqCanonDeltaOffOn pqCanonFB pqCanonHB pqCanonHm
  pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax
  q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG
  pqECNatAuthSigDdhCapG pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  GdhInHonest SigDdhAnsHonest UnboundedAuthSide authNIO gdhChalPreds pqChalAnsBudget)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (bool_layOK pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authRSer_tS_le layW_authQ layW_bool
  layW_pbPair natFinishPC natHandlePC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind hp2Kind hp2Kind_step_nonzero
  hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  authRSer_worstCase_ansCap23_le boolLay bool_layEnc nativeWire_bytes_decodeOut pbPairLay
  pbPair_layEnc pbPair_layOK pbSer pbSer_bits pbSer_time_le unitSer valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)

/-! ## §1. Transducer Definition -/

/-- Canonical Audit-M5 Arm 4 (`gdhRecv`) macro-free Word-RAM transducer. -/
private def authM5GdhRecvRed (S : Setup) (b : QueryBudget) (w n : ℕ) : OracleRAMTransducer :=
  if hw : 64 ≤ w then
    authM5GdhRecvRedOf S b hw n (gdhRecvFuels S b n)
  else
    (canonAuthHeadlineRedsT S b w n).gdh

private theorem authM5GdhRecvRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    authM5GdhRecvRed S b w n = authM5GdhRecvRedOf S b hw n (gdhRecvFuels S b n) := by
  simp only [authM5GdhRecvRed, hw, ↓reduceDIte]

private theorem authM5GdhRecvRed_at_hw0 (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw0 : 0 < w) (n : ℕ) :
    authM5GdhRecvRed S b w n =
      withKindFuels
        (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
          (canonAuTGdhRecvR S b w hw0)
          (canonAuTGdhRecvNatRCG S b hw64 n (gdhRecvFuels S b n)))
        (gdhRecvFuels S b n).gdhKs := by
  rw [authM5GdhRecvRed_of_ge64 S b hw64 n]
  exact compileRedB_congr_hw
    (fun h => pqECNatAuthSigDdhCapG w h authAnsCap)
    (fun h => canonAuTGdhRecvR S b w h)
    (canonAuTGdhRecvNatRCG S b hw64 n (gdhRecvFuels S b n))
    (gdhRecvFuels S b n).gdhKs _ hw0

/-! ## §2. `a1g2RecvKindInit` Static Certs, `exactX`, `fitsInit`, & `compQFit` -/

private def recvAuW (w : ℕ) (hw : 0 < w) : SiteW pqAtomicOps (kiSdJ w hw) :=
  ⟨fun e => opCharge kiCw e, fun _ => 6, fun _ => 0⟩

private def recvAuW0 : SiteW pqAtomicOps pqAuthSigAndDdhIface :=
  ⟨fun e => opCharge kiCw e, fun _ => 6, fun _ => 0⟩

private theorem recvAuW_hec (w : ℕ) (hw : 64 ≤ w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) (he : ExprOps (fun o => kiLitOpB o = true) e) :
    exprExtra (pqAuthEMF w) e ρ ≤ (recvAuW w (by omega)).e e := by
  rw [exprExtra_eq_exprWork]
  refine exprWork_le_opCharge e ρ ?_
  refine Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp (fun o x ho => ?_) e ρ
    (exprCalls_of_exprOps e he ρ)
  have h1 := pqAuthEMF_opTableOKSize_opB w hw o
    (pqAuthMFOpB_of_pqMFOpB (kiLitOpB_pqMFOpB o ho)) x
  have h2 := pqSz_le_kiLitSz w o ho x
  simp only [kiCw]
  exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)

private theorem recvAuExactX_le_of_sampX (w : ℕ) (hw : 64 ≤ w) (hw0 : 0 < w)
    (A : AnsPred (kiSdJ w hw0)) (EC : ExtCodeC pqAtomicOps (kiSdJ w hw0))
    (hEC : ∀ s x, EC.sampX s x ≤ 6)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiSdJ w hw0) Γ t)
    (hq : noQB cm = true) (hO : compOpsB kiLitOpB cm = true) (ρ : Env Γ) :
    exactX A (pqAuthEMF w) EC cm ρ ≤ compSum (recvAuW w hw0) cm := by
  cases Subsingleton.elim hw0 (by omega)
  exact exactX_le_compSum_noQ _ _ _ _ (fun e _ => ExprOps (fun o => kiLitOpB o = true) e)
    (fun e ρ he => recvAuW_hec w hw e ρ he)
    (fun s _ _ _ _ => hEC s _)
    cm (queriesIn_false_of_noQB cm hq) ρ (sitesOK_of_compOps _ cm (compOps_of_compOpsB _ cm hO) ρ)

private theorem noQB_compRename_local {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    noQB (compRename ξ c) = noQB c := by
  induction c generalizing Δ <;> simp [compRename, noQB, *]

section RecvInitCerts

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh
  Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx
  Computational.Proofs.SignalPqxdh.AtomicLift.embedTy

private theorem sampleRoleRecv2C_certs (S : Setup) :
    let c := mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (sampleRoleRecv2C S
          (Δ := [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])))
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum recvAuW0 c ≤ 100 := by
  dsimp only
  simp only [sampleRoleRecv2C, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  split <;> refine ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
    Nat.le_of_ble_eq_true (by as_aux_lemma => kernel_rfl)⟩

private theorem sampleSpkPair2C_certs' (S : Setup) :
    let c := mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (sampleSpkPair2C S
          (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty,
            .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])))
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum recvAuW0 c ≤ 30 := by
  dsimp only
  simp only [sampleSpkPair2C, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  split <;> refine ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
    Nat.le_of_ble_eq_true (by as_aux_lemma => kernel_rfl)⟩

private theorem auxRetRecv_certs' :
    let c : Comp pqAtomicOps pqAuthSigAndDdhIface
      [.prod .unit (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
          _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2StTy),
       .prod (PB 32) (PB 32)]
      (.prod .unit a1g2RecvShadowStTy) :=
      .ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) emptyFgAuthShadowAuxE) (.pair .nil .nil)))
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum recvAuW0 c ≤ 1900000 := by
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
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum recvAuW0 c ≤ 50000 := by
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

private theorem a1g2RecvKindInit_certs (S : Setup) (b : QueryBudget) :
    noQB (a1g2RecvKindInit S b) = true ∧
    compOpsB kiLitOpB (a1g2RecvKindInit S b) = true ∧
    compSum recvAuW0 (a1g2RecvKindInit S b) ≤ 2000000 := by
  have ⟨hr1, hr2, hr3⟩ := sampleRoleRecv2C_certs S
  have ⟨hs1, hs2, hs3⟩ := sampleSpkPair2C_certs' S
  have ⟨ha1, ha2, ha3⟩ := auxRetRecv_certs'
  have ⟨ht1, ht2, ht3⟩ := fgInitTail_certs'
  unfold a1g2RecvKindInit a1g2RecvInitDsl fgInitRecv2Dsl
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
      noQB mid = true ∧ compOpsB kiLitOpB mid = true ∧ compSum recvAuW0 mid = 0 :=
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
      compSum recvAuW0 (.bind c k) = compSum recvAuW0 c + compSum recvAuW0 k :=
    fun _ _ => by as_aux_lemma => kernel_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hNB, hNB, hNB, hNB, hr1, hs1, ht1, hm1, ha1]; rfl
  · rw [hOB, hOB, hOB, hOB, hr2, hs2, ht2, hm2, ha2]; rfl
  · rw [hSB, hSB, hSB, hSB]; omega

end RecvInitCerts

private theorem canonAuTGdhRecvR_init_body_eq_clamp (S : Setup) (b : QueryBudget) (w : ℕ)
    (hw0 : 0 < w) :
    reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2RecvKindInit S b))) =
      .bind (.ret (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)))
        (compRename renClamp1 (reSampC (pqBaseSampFn w hw0) (a1g2RecvKindInit S b))) := by
  have hc : needsClamp (.prod (PB 32) (PB 32)) = true := rfl
  dsimp only [clampPhase1, canonAuTruncC]
  rw [hc]
  simp only [↓reduceIte, mapQueryComp, reSampC]
  rw [mapQueryComp_eq_self_of_noQB _ _
    ((noQB_compRename_local renClamp1 (a1g2RecvKindInit S b)).trans (a1g2RecvKindInit_certs S b).1),
    reSampC_compRename]

private theorem canonAuTGdhRecvR_init_noQB (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    noQB (canonAuTGdhRecvR S b w hw0).init = true := by
  change noQB (reSampC (pqBaseSampFn w hw0)
    (canonAuTruncC tightWidths (clampPhase1 (a1g2RecvKindInit S b)))) = true
  rw [canonAuTGdhRecvR_init_body_eq_clamp S b w hw0]
  simp only [noQB, noQB_compRename_local, noQB_reSampC, (a1g2RecvKindInit_certs S b).1, Bool.and_self]

private theorem canonAuTGdhRecvR_init_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ)
    (hw0 : 0 < w) (A : AnsPred (kiSdJ w hw0))
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (x : Bytes × Bytes) :
    compQFit (I := kiSdJ w hw0) A Q (canonAuTGdhRecvR S b w hw0).init (.cons x .nil) :=
  RoBothAvlReach.compQFit_of_queriesNone (I := kiSdJ w hw0) A Q
    (canonAuTGdhRecvR S b w hw0).init
    (queriesIn_false_of_noQB _ (canonAuTGdhRecvR_init_noQB S b w hw0)) (.cons x .nil)

private theorem auTGdhRecv_xInit_unbounded {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (x : Bytes × Bytes) (hx : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (canonAuTGdhRecvR S b w hw0).init (.cons x .nil) ≤ 1000000000 := by
  let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
  have hw64 : 64 ≤ w := hs.1.1
  change exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
    (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
    (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2RecvKindInit S b))))
    (.cons x .nil) ≤ 1000000000
  rw [canonAuTGdhRecvR_init_body_eq_clamp S b w hw0, exactX_bind_ret]
  have hcl : exprExtra (pqAuthEMF w)
      (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)) (.cons x .nil) =
      (38 * x.1.length + 66) + (38 * x.2.length + 66) := by
    simp only [clampFixedE, PB, exprExtra, Expr.eval, Env.get]
    rw [local_opX_pbytesTakeK hw64, local_opX_pbytesTakeK hw64]
    omega
  let uv' : Bytes × Bytes := (x.1.take 32, x.2.take 32)
  have hr := exactX_compRename (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
    (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
    (reSampC (pqBaseSampFn w hw0) (a1g2RecvKindInit S b)) renClamp1
    (.cons uv' .nil)
    (.cons ((clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)).eval (.cons x .nil)) (.cons x .nil))
    (fun {u} v => by cases v with | zero => rfl | succ v' => cases v')
  have hInitBody : exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (a1g2RecvKindInit S b)) (.cons uv' .nil) ≤ 2000000 := by
    refine (recvAuExactX_le_of_sampX w hw64 hw0 (auTGdhAns w hw0)
      (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (fun s z => (pqECNatReSampG_sampX (I := pqAuthSigAndDdhIface) w hw0 (pqBaseSampFn w hw0) rfl
        (pqAuthSigDdhQuerySer (w := w) hw0) (auAuthSigDdhCapG authAnsCap) s z).le)
      (reSampC (pqBaseSampFn w hw0) (a1g2RecvKindInit S b))
      (by rw [noQB_reSampC]; exact (a1g2RecvKindInit_certs S b).1)
      (by rw [compOpsB_reSampC]; exact (a1g2RecvKindInit_certs S b).2.1)
      (.cons uv' .nil)).trans ?_
    rw [compSum_reSampC_eq (pqBaseSampFn w hw0) recvAuW0 (recvAuW w hw0)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
    exact (a1g2RecvKindInit_certs S b).2.2
  dsimp only [kiSdJ] at hInitBody
  obtain ⟨_, _, hsum⟩ := gdhWire_cIn_bytes_le hs.2.2.1 x hx
  rw [hcl, hr]
  omega

private theorem auTGdhRecv_fitsInit_unbounded {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (x : Bytes × Bytes) (hx : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhRecvR S b w hw0).init (.cons x .nil) := by
  have hSide := unboundedAuthSide_toNoWireMax hs
  let hw0 : 0 < w := hw0_of_side hSide
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have h0 := auTGdhRecv_fits_of_side (q_cap := n) hSide (le_authNIO n) (k := 0) (Nat.zero_le _)
  let uv' : Bytes × Bytes := (x.1.take 32, x.2.take 32)
  have huv' : GdhInHonest uv' := ⟨List.length_take_le 32 x.1, List.length_take_le 32 x.2⟩
  have hDF : compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      w sEnc (auTGdhAns w hw0)
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2RecvKindInit S b))))
      (.cons uv' .nil) :=
    auTGdhRecv_fitsInit_of S b hw0 h0.1 uv' huv' h0.2.1 h0.2.2.1
      (fits_mono (by omega) h0.2.2.2)
  change compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
    w sEnc (auTGdhAns w hw0)
    (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2RecvKindInit S b))))
    (.cons x .nil)
  rw [canonAuTGdhRecvR_init_body_eq_clamp S b w hw0] at hDF ⊢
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
  let cBody := reSampC (pqBaseSampFn w hw0) (a1g2RecvKindInit S b)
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

/-! ## §3. Layout (`compReq ≤ 2000000`), `×58` `costAtS` / `costXStep`, `compQFit`, 32B `finish`, & Fuels -/

private theorem auTGdhRecv_compReq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let R := canonAuTGdhRecvR S b w hw0
    let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
    compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000 := by
  intro hw0
  let f := pqBaseSampFn w hw0
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  let EC0 := KernelSimCompile.pqECNatReSamp w hw0 f rfl (pqAuthSigDdhQuerySer (w := w) hw0) authAnsCap
  have hStepReq : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c0 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (B S_ Bq M : ℕ),
      Computational.Proofs.WordRAM.Compile.PqMFTightAuth.authPhaseB B S_ Bq c0 = true →
      Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNB M c0 = true →
      7 * (M + 40 * Bq) ≤ 2000000 →
      compReq (pqAuthEMF w) EC (reSampC f (canonAuTruncC tightWidths c0)) ≤ 2000000 := by
    intro Γ t c0 B S_ Bq M hpb hnb hle
    obtain ⟨_, _, pQ⟩ := Computational.Proofs.WordRAM.Compile.PqMFTightAuth.of_authPhaseB hpb
    have mN := Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd.compNodes_le_of_nb hnb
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
    rw [hReqEq]
    have h2 : Computational.Proofs.WordRAM.Compile.CodeSize.compNodes
        (canonAuTruncC tightWidths c0) ≤ M + 40 * Bq :=
      le_trans hN (Nat.add_le_add mN (Nat.mul_le_mul_left 40 pQ))
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact hStepReq _ _ _ _ _
      (Computational.Proofs.WordRAM.Compile.PqMFTightAuth.authPhaseB_clampPhase1 (a1g2RecvH_init_pb S b))
      (Computational.Proofs.WordRAM.Compile.PqMFTightAuth.compNB_clampPhase1 (a1g2RecvH_init_nb S b))
      (by decide)
  · exact hStepReq _ _ _ _ _ (a1g2RecvH_handle_pb S b) (a1g2RecvH_handle_nb S b) (by decide)
  · exact hStepReq _ _ _ _ _ (a1g2RecvH_finish_pb S b) (a1g2RecvH_finish_nb S b) (by decide)

private theorem auTGdhRecv_layoutOK (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (nIO : ℕ) :
    let hw0 : 0 < w := by omega
    let R := canonAuTGdhRecvR S b w hw0
    let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.init) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.handle) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.finish) := by
  obtain ⟨r1, r2, r3⟩ := auTGdhRecv_compReq_le S b hw64
  exact ⟨pqCanonLayoutOK r1, pqCanonLayoutOK r2, pqCanonLayoutOK r3⟩

private theorem qin_dispatchAuthQ' {P : pqAuthSigAndDdhIface.Tag → Prop}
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

private theorem qin_a1gRecvLiftA1gArm' {P : pqAuthSigAndDdhIface.Tag → Prop} {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (h : QueriesIn P arm) : QueriesIn P (a1gRecvLiftA1gArm arm) := by
  dsimp only [a1gRecvLiftA1gArm, QueriesIn]
  exact ⟨trivial, ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h, trivial⟩⟩

private def Gdh58InRangeTag (g : pqAuthSigAndDdhIface.Tag) : Prop :=
  AuthSigDdhTagInRange tightWidths g ∧ gdh58ExtraB g = true

private theorem cost_canonAuthPTagQuery_fm58' {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : FirstMsgPTag) (ht : AuthPTagInRange tightWidths (.inr t))
    (hx : gdh58ExtraB (.inl (.inr t)) = true) (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inr t))) :
    (canonAuthPTagQuery tightWidths inj (.inr t) e).cost ≤ 58 * (e.cost + AuthPTag.qCost (.inr t)) := by
  have hTW :
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  cases t with
  | rootCreateChain | chainKdfSeed | chainKdfNext =>
      simp only [canonAuthPTagQuery, hinj]
      exact Nat.le_mul_of_pos_left _ (by decide)
  | deriveMsgKeys s =>
      dsimp only [AuthPTagInRange] at ht
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      dsimp only [canonAuthPTagQuery]; rw [hinj]
      by_cases h : s = tightWidths.dmk
      · subst h; simp only [widenDmkDom, ↓reduceDIte]; omega
      · have hw := cost_widenPBE_le_succ ht (.var .zero :
          Expr pqAtomicOps (PBT s :: (.prod (PBT 32) (.opt (PBT s))) :: Γ) (PBT s))
        have hs1 : 1 ≤ s.val := s.pos
        simp only [widenDmkDom, h, ↓reduceDIte, Expr.cost, AuthPTag.qCost,
          FirstMsgPTag.qCost] at hw ⊢
        omega
  | spqrInitSend p c =>
      dsimp only [AuthPTagInRange] at ht
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      by_cases h : p = tightWidths.spqrP ∧ c = tightWidths.spqrC
      · obtain ⟨rfl, rfl⟩ := h
        simp only [canonAuthPTagQuery, and_self, ↓reduceDIte, hinj]; omega
      · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.var .zero) :
          Expr pqAtomicOps
            ((.prod (PBT tightWidths.spqrP) (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC))) ::
             (.opt (.prod (PBT tightWidths.spqrP)
               (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC)))) :: Γ)
            (PBT tightWidths.spqrP))
        have h2 := cost_widenPBE_le_succ ht.2 (.snd (.snd (.var .zero)) :
          Expr pqAtomicOps
            ((.prod (PBT tightWidths.spqrP) (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC))) ::
             (.opt (.prod (PBT tightWidths.spqrP)
               (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC)))) :: Γ)
            (PBT tightWidths.spqrC))
        simp only [canonAuthPTagQuery, h, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h1 h2 ⊢
        omega
  | spqrInitRecv p c =>
      dsimp only [AuthPTagInRange] at ht
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      have hc8 : c.val = 8192 := by simpa [gdh58ExtraB] using hx
      have hd : (widenSpqrRecvDom c tightWidths.spqrRecvC e).cost ≤ e.cost + 8210 := by
        by_cases h : c = tightWidths.spqrRecvC
        · subst h; simp only [widenSpqrRecvDom, ↓reduceDIte]; omega
        · have hw := cost_widenPBE_le_succ ht.2 (.snd (.var .zero) :
            Expr pqAtomicOps ((.prod (PBT 32) (PBT c)) :: Γ) (PBT c))
          simp only [widenSpqrRecvDom, h, ↓reduceDIte, Expr.cost] at hw ⊢; omega
      by_cases hp : p = tightWidths.spqrP
      · subst hp
        simp only [canonAuthPTagQuery, ↓reduceDIte, hinj, AuthPTag.qCost, FirstMsgPTag.qCost]
        omega
      · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.var .zero) :
          Expr pqAtomicOps
            ((.prod (PBT tightWidths.spqrP) (.opt (PBT 32))) ::
             (.opt (.prod (PBT tightWidths.spqrP) (.opt (PBT 32)))) :: Γ)
            (PBT tightWidths.spqrP))
        simp only [canonAuthPTagQuery, hp, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h1 ⊢
        omega
  | aeadEnc a m c =>
      dsimp only [AuthPTagInRange] at ht
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      have ha1 : 1 ≤ a.val := a.pos
      have hm1 : 1 ≤ m.val := m.pos
      have hd : (widenAeadDom a m tightWidths.encA tightWidths.encM e).cost ≤
          e.cost + 12440 := by
        by_cases h : a = tightWidths.encA ∧ m = tightWidths.encM
        · obtain ⟨rfl, rfl⟩ := h; simp only [widenAeadDom, and_self, ↓reduceDIte]; omega
        · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.snd (.var .zero)) :
            Expr pqAtomicOps
              ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT m))) :: Γ) (PBT a))
          have h2 := cost_widenPBE_le_succ ht.2.1 (.snd (.snd (.var .zero)) :
            Expr pqAtomicOps
              ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT m))) :: Γ) (PBT m))
          simp only [widenAeadDom, h, ↓reduceDIte, Expr.cost] at h1 h2 ⊢; omega
      by_cases hc : c = tightWidths.encC
      · subst hc
        simp only [canonAuthPTagQuery, ↓reduceDIte, hinj, AuthPTag.qCost, FirstMsgPTag.qCost]
        omega
      · have h1 := cost_widenPBE_le_succ ht.2.2 (.var .zero :
          Expr pqAtomicOps (PBT tightWidths.encC :: Γ) (PBT tightWidths.encC))
        simp only [canonAuthPTagQuery, hc, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h1 ⊢
        omega
  | aeadDec a c m =>
      dsimp only [AuthPTagInRange] at ht
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      have hac : a.val = 8318 ∧ c.val = 8192 := by simpa [gdh58ExtraB] using hx
      have hd : (widenAeadDom a c tightWidths.decA tightWidths.decC e).cost ≤
          e.cost + 16540 := by
        by_cases h : a = tightWidths.decA ∧ c = tightWidths.decC
        · obtain ⟨rfl, rfl⟩ := h; simp only [widenAeadDom, and_self, ↓reduceDIte]; omega
        · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.snd (.var .zero)) :
            Expr pqAtomicOps
              ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT c))) :: Γ) (PBT a))
          have h2 := cost_widenPBE_le_succ ht.2.1 (.snd (.snd (.var .zero)) :
            Expr pqAtomicOps
              ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT c))) :: Γ) (PBT c))
          simp only [widenAeadDom, h, ↓reduceDIte, Expr.cost] at h1 h2 ⊢; omega
      by_cases hm : m = tightWidths.decM
      · subst hm
        simp only [canonAuthPTagQuery, ↓reduceDIte, hinj, AuthPTag.qCost, FirstMsgPTag.qCost]
        omega
      · have h1 := cost_widenPBE_le_succ ht.2.2 (.var .zero :
          Expr pqAtomicOps (PBT tightWidths.decM :: (.opt (PBT tightWidths.decM)) :: Γ)
            (PBT tightWidths.decM))
        simp only [canonAuthPTagQuery, hm, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h1 ⊢
        omega

private theorem cost_canonAuTruncQuery_gdh58_inRange {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : Gdh58InRangeTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (canonAuTruncQuery tightWidths g e).cost ≤ 58 * (Comp.query g e).cost := by
  have hR : AuthSigDdhTagInRange tightWidths g := hg.1
  have hb32 : bits 32 = 6 := by decide
  have hcLen : _root_.ReductionDsl.AtomicPureOp.cost 0 (.pbytesLen 32) ≤ 40 := by decide
  have hcLit : _root_.ReductionDsl.AtomicPureOp.cost 0 (.pbytesLit 32 []) ≤ 40 := by decide
  rcases g with (t | t) | (m | u)
  · have hki := cost_canonKiTruncQuery_ki (Sum.inl (Sum.inl t)) hR e
    cases t with
    | isCanonical =>
      have hq1 : AuthPTag.qCost (Sum.inl .isCanonical) = 33 := rfl
      dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
        pqAtomicOps, atomicPureOps]
      rw [hq1, hb32]
      omega
    | _ => exact hki
  · exact cost_canonAuthPTagQuery_fm58'
      (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
      (fun _ _ => rfl) t hR hg.2 e
  · exact cost_canonKiTruncQuery_ki (Sum.inr (Sum.inl m)) hR e
  · cases u
    have hq2 : sigAndDdhOracle.qCost (Sum.inr ()) = 97 := rfl
    dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
      pqAtomicOps, atomicPureOps]
    rw [hq2, hb32]
    omega

private theorem canonAuTruncC_costAtS_le58_inRange {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hc : QueriesIn Gdh58InRangeTag c) (ρ : Env Γ) :
    costAtS (canonAuTruncC tightWidths c) ρ ≤ 58 * costAtS c ρ :=
  mapQueryComp_costAtS_le_mul (K := 58) (by decide)
    (fun g e => canonAuTruncQuery tightWidths g e)
    (fun g e ρ' => pureEval?_canonAuTruncQuery tightWidths g e ρ')
    (fun g hg e => cost_canonAuTruncQuery_gdh58_inRange g hg e) c hc ρ

local macro "qin_gdh58_tac" : tactic => `(tactic| (
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhToSigDdh,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp];
  all_goals (simp only [gdh58ExtraB]; try decide)))

private theorem a1gRecvArm_sendH_gdh58 (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    QueriesIn (fun g => gdh58ExtraB g = true) (a1gRecvArm_sendH S F opk) := by
  cases opk <;> qin_gdh58_tac

private theorem a1gRecvArm_recvH_gdh58 (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    QueriesIn (fun g => gdh58ExtraB g = true) (a1gRecvArm_recvH S F opk) := by
  cases opk <;> qin_gdh58_tac

private theorem a1g2RecvH_handle_gdh58 (S : Setup) (b : QueryBudget) :
    QueriesIn Gdh58InRangeTag (a1g2RecvKindHandleH S b) := by
  refine queriesIn_and (a1g2RecvH_inRange S b).handle ?_
  unfold a1g2RecvKindHandleH
  exact qin_dispatchAuthQ' _ _ _ _ _ _ _ _ _ _ _ _ _
    (qin_a1gRecvLiftA1gArm' _ (by qin_gdh58_tac))
    (qin_a1gRecvLiftA1gArm' _ (by qin_gdh58_tac))
    (qin_a1gRecvLiftA1gArm' _ (by qin_gdh58_tac))
    (qin_a1gRecvLiftA1gArm' _ (by qin_gdh58_tac))
    (a1gRecvArm_sendH_gdh58 S _ true) (a1gRecvArm_sendH_gdh58 S _ false)
    (a1gRecvArm_recvH_gdh58 S _ true) (a1gRecvArm_recvH_gdh58 S _ false)
    (qin_a1gRecvLiftA1gArm' _ (by qin_gdh58_tac))
    (qin_a1gRecvLiftA1gArm' _ (by qin_gdh58_tac))
    (qin_a1gRecvLiftA1gArm' _ (by qin_gdh58_tac))
    (qin_a1gRecvLiftA1gArm' _ (by qin_gdh58_tac))

private theorem canonAuTGdhRecvR_costAtS_le_tight58 (S : Setup) (b : QueryBudget) (w : ℕ)
    (hw : 0 < w) (st : a1g2RecvShadowStTy.denote) (t : AuthQuery S) :
    (authQueryKind t = 0 →
      35 * costAtS (canonAuTGdhRecvR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      2030 * (gdhRecvSplitNums S b).gdh.cOn) ∧
    (authQueryKind t = 1 →
      35 * costAtS (canonAuTGdhRecvR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      2030 * (gdhRecvSplitNums S b).gdh.cOff) := by
  let cert := a1g2RecvKindProgH_splitCert S b
  have h58 : costAtS (canonAuTGdhRecvR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      58 * costAtS (a1g2RecvKindHandleH S b) (.cons st (.cons ((authCodec S).qenc t) .nil)) := by
    dsimp only [canonAuTGdhRecvR, reSampR]
    rw [costAtS_reSampC]
    exact canonAuTruncC_costAtS_le58_inRange (a1g2RecvKindHandleH S b) (a1g2RecvH_handle_gdh58 S b) _
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have hc : costAtS (a1g2RecvKindHandleH S b) (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
        cert.cOn := cert.on_le st t h0
    change 35 * _ ≤ 2030 * cert.cOn
    omega
  · have hc : costAtS (a1g2RecvKindHandleH S b) (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
        cert.cOff := cert.off_le st t h1
    change 35 * _ ≤ 2030 * cert.cOff
    omega

private theorem auTGdhRecv_costXStep (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (hn : n ≤ ramWireMax)
    (hq1 : 1 ≤ b.q_total) {s : a1g2RecvShadowStTy.denote} (hP : AuTGdhRecvPosCanon32 s)
    (t : AuthQuery S) (hWire : ((authGame S).encQ t).length ≤ n)
    (hm0 : (authGame S).kind t = 0 → 1 ≤ authKindCounts b 0) :
    let R := canonAuTGdhRecvR S b w hw0
    35 * costAtS R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) +
      exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then
        min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10850 * (gdhRecvSplitNums S b).gdh.cOn +
            4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
      else
        min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10850 * (gdhRecvSplitNums S b).gdh.cOff +
            160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1)) := by
  intro R
  have hX := auTGdhRecv_handle_exactX_le S b hw64 hw192 hw0 hn hq1 hP t hWire hm0
  have hUnif := Nat.mul_le_mul_left 35
    (costAtS_le_cost R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
  obtain ⟨hcOn, hcOff⟩ := canonAuTGdhRecvR_costAtS_le_tight58 S b w hw0 s t
  have hOnArith : ∀ (cs ex cOn m0 : ℕ),
      cs ≤ 2030 * cOn → ex ≤ 8820 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1) →
      cs + ex ≤ 10850 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1) :=
    fun _ _ _ _ h1 h2 => le_trans (Nat.add_le_add h1 h2) (le_of_eq (by ring))
  have hOffArith : ∀ (cs ex cOff m0 : ℕ),
      cs ≤ 2030 * cOff → ex ≤ 8820 * cOff + 160000000 * m0 + 400000000 + 30 * (n + 1) →
      cs + ex ≤ 10850 * cOff + 160000000 * m0 + 400000000 + 30 * (n + 1) :=
    fun _ _ _ _ h1 h2 => le_trans (Nat.add_le_add h1 h2) (le_of_eq (by ring))
  by_cases h0 : (authGame S).kind t = 0
  · have hk0 := hcOn ((authGame_kind_Zero_or_One S t).1.mp h0)
    simp only [h0, ↓reduceIte] at hX ⊢
    exact le_min
      (Nat.add_le_add hUnif (le_trans hX (Nat.min_le_left _ _)))
      (hOnArith _ _ _ _ hk0 (le_trans hX (Nat.min_le_right _ _)))
  · have hk1 := hcOff ((authGame_kind_Zero_or_One S t).2.mp h0).2
    simp only [h0, ↓reduceIte] at hX ⊢
    exact le_min
      (Nat.add_le_add hUnif (le_trans hX (Nat.min_le_left _ _)))
      (hOffArith _ _ _ _ hk1 (le_trans hX (Nat.min_le_right _ _)))

/-! ### `compNoVarTag` for `finish` & offline `handle` `compQFit` -/

private def compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (isVar : I₁.Tag → Bool) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Comp O₁ I₁ Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => !isVar g
  | _, _, .bind m k | _, _, .ite _ m k | _, _, .caseOpt _ m k | _, _, .caseSum _ m k =>
      compNoVarTag isVar m && compNoVarTag isVar k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compNoVarTag isVar b

private theorem compQFit_of_compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (isVar : I₁.Tag → Bool) (hQ : ∀ g x, isVar g = false → Q g x)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    ∀ (ρ : Env Γ), compNoVarTag isVar c = true → compQFit A Q c ρ := by
  induction c with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e =>
      intro ρ h; simp only [compNoVarTag, Bool.not_eq_true'] at h; exact hQ g (e.eval ρ) h
  | bind m k ihm ihk =>
      intro ρ h; simp only [compNoVarTag, Bool.and_eq_true] at h
      exact ⟨ihm ρ h.1, fun x _ => ihk (.cons x ρ) h.2⟩
  | ite b m k ihm ihk =>
      intro ρ h; simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]; split_ifs <;> [exact ihm ρ h.1; exact ihk ρ h.2]
  | caseOpt e m k ihm ihk =>
      intro ρ h; simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]; cases e.eval ρ <;> [exact ihm ρ h.1; exact ihk _ h.2]
  | caseSum e m k ihm ihk =>
      intro ρ h; simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]; cases e.eval ρ <;> [exact ihm _ h.1; exact ihk _ h.2]
  | iter _ _ _ ih => intro ρ h _ _ a _; exact ih (.cons a ρ) h
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro ρ h x _; exact ih (.cons x ρ) h
  | foldM _ _ _ _ ih => intro ρ h _ _ x _ acc _; exact ih (.cons x (.cons acc ρ)) h

private theorem compNoVarTag_reSampC {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (f : SampFn I₁) (isVar : I₁.Tag → Bool)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compNoVarTag (I₁ := reSampI I₁ f) isVar (reSampC f c) = compNoVarTag isVar c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [reSampC, compNoVarTag, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [reSampC, compNoVarTag, ih]

private theorem compNoVarTag_compRename {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (isVar : I₁.Tag → Bool) :
    ∀ {Γ Δ : List (Ty S₁)} (ren : ∀ {u}, Var Γ u → Var Δ u)
      {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compNoVarTag isVar (compRename ren c) = compNoVarTag isVar c := by
  intro Γ Δ ren t c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, compNoVarTag, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compRename, compNoVarTag, ih]

private theorem compNoVarTag_canonKiTruncReSamp {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hc : compNoVarTag isVarSigDdhTag c = true) :
    compNoVarTag (I₁ := kiSdJ w hw0) isVarSigDdhTag
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)) = true := by
  rw [compNoVarTag_reSampC]
  dsimp only [canonAuTruncC]
  induction c with
  | ret _ | sample _ _ => rfl
  | query g e =>
      simp only [compNoVarTag, Bool.not_eq_true'] at hc
      rcases g with (t0 | t0) | (m | ⟨⟩)
      · cases t0 <;> rfl
      · cases t0 with
        | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases hc
        | _ => rfl
      · rfl
      · rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compNoVarTag, Bool.and_eq_true] at hc
      simp only [mapQueryComp, compNoVarTag, ih1 hc.1, ih2 hc.2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih hc

private theorem compNoVarTag_a1gRecvFinish (S : Setup) (b : QueryBudget) :
    compNoVarTag isVarSigDdhTag (clampIn1 (a1g2RecvKindProgH S b)).finish = true := by
  as_aux_lemma => kernel_rfl

private theorem compNoVarTag_a1gRecvLift_roQuery (F : AuthKindFuels) :
    compNoVarTag isVarSigDdhTag (a1gRecvLiftA1gArm (a1gArm_roQuery F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem compNoVarTag_a1gRecvLift_roRootQuery (F : AuthKindFuels) :
    compNoVarTag isVarSigDdhTag (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F)) = true := by
  as_aux_lemma => kernel_rfl

private theorem compQFit_caseSum_inl' {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {A : AnsPred I₁} {Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop}
    {Γ : List (Ty S₁)} {a b t : Ty S₁} {e : Expr O₁ Γ (.sum a b)}
    {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t} {ρ : Env Γ} {x : a.denote}
    (he : e.eval ρ = .inl x) (hl : compQFit A Q l (.cons x ρ)) :
    compQFit A Q (.caseSum e l r) ρ := by
  dsimp only [compQFit]; rw [he]; exact hl

private theorem compQFit_caseSum_inr' {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {A : AnsPred I₁} {Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop}
    {Γ : List (Ty S₁)} {a b t : Ty S₁} {e : Expr O₁ Γ (.sum a b)}
    {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t} {ρ : Env Γ} {y : b.denote}
    (he : e.eval ρ = .inr y) (hr : compQFit A Q r (.cons y ρ)) :
    compQFit A Q (.caseSum e l r) ρ := by
  dsimp only [compQFit]; rw [he]; exact hr

private theorem canonAuTGdhRecvR_finish_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ)
    (hw0 : 0 < w) (A : AnsPred (kiSdJ w hw0))
    (Q_dom : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarSigDdhTag g = false → Q_dom g x)
    (ρ : Env [(canonAuTGdhRecvR S b w hw0).σ, .bool]) :
    compQFit A Q_dom (canonAuTGdhRecvR S b w hw0).finish ρ :=
  compQFit_of_compNoVarTag A Q_dom isVarSigDdhTag hQ _ ρ
    (compNoVarTag_canonKiTruncReSamp hw0 _ (compNoVarTag_a1gRecvFinish S b))

private theorem canonAuTGdhRecvR_handle_kind1_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ)
    (hw0 : 0 < w) (A : AnsPred (kiSdJ w hw0))
    (Q_dom : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarSigDdhTag g = false → Q_dom g x)
    (s : a1g2RecvShadowStTy.denote) (t : AuthQuery S) (hk : (authGame S).kind t ≠ 0) :
    compQFit A Q_dom (canonAuTGdhRecvR S b w hw0).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  dsimp only [canonAuTGdhRecvR, reSampR, canonAuTruncR, CanonComp.mapQueryRed, clampIn1,
    a1g2RecvKindProgH, a1g2RecvKindHandleH, dispatchAuthQ, canonAuTruncC, mapQueryComp, reSampC]
  cases t with
  | roQuery sec =>
      refine compQFit_caseSum_inr' rfl <| compQFit_caseSum_inr' rfl <|
        compQFit_caseSum_inr' rfl <| compQFit_caseSum_inr' rfl <|
        compQFit_caseSum_inr' rfl <| compQFit_caseSum_inr' rfl <|
        compQFit_caseSum_inr' rfl <| compQFit_caseSum_inr' rfl <|
        compQFit_caseSum_inl' rfl ?_
      exact compQFit_of_compNoVarTag A Q_dom (isVarSigDdhTag : (kiSdJ w hw0).Tag → Bool) hQ _ _
        (compNoVarTag_canonKiTruncReSamp hw0 _
          ((compNoVarTag_compRename isVarSigDdhTag _ _).trans
            (compNoVarTag_a1gRecvLift_roQuery _)))
  | roRootQuery rk dh =>
      refine compQFit_caseSum_inr' rfl <| compQFit_caseSum_inr' rfl <|
        compQFit_caseSum_inr' rfl <| compQFit_caseSum_inr' rfl <|
        compQFit_caseSum_inr' rfl <| compQFit_caseSum_inr' rfl <|
        compQFit_caseSum_inr' rfl <| compQFit_caseSum_inr' rfl <|
        compQFit_caseSum_inr' rfl <| compQFit_caseSum_inl' rfl ?_
      exact compQFit_of_compNoVarTag A Q_dom (isVarSigDdhTag : (kiSdJ w hw0).Tag → Bool) hQ _ _
        (compNoVarTag_canonKiTruncReSamp hw0 _
          ((compNoVarTag_compRename isVarSigDdhTag _ _).trans
            (compNoVarTag_a1gRecvLift_roRootQuery _)))
  | _ => exact absurd rfl hk

/-! ### `finish` 32-Byte Output Length Bound (`AuTGdhRecvPosCanon32` → `o.length ≤ 32`) -/

private theorem auTGdhRecv_finish_len_le_32 (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (s : a1g2RecvShadowStTy.denote) (bv : Bool) (hP : AuTGdhRecvPosCanon32 s) :
    ∀ o ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).finish (.cons s (.cons bv .nil))),
      o.length ≤ 32 := by
  let F := AuthKindFuels.ofBudget S b
  have hOps : CompOps (fun o => pqAuthMFOpB o = true) (canonAuTGdhRecvR S b w hw0).finish :=
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ (by
      rw [canonAuTGdhRecvR, redOpsB_reSampR, redOpsB_canonAuTruncR_pqAuthMFOpB,
        redOpsB_pqAuthMFOpB_clampIn1]
      exact a1g2RecvH_pqAuthMFOpB S b)).2.2
  have hdh : F.M_dh ≤ F.K_on := by rw [AuthKindFuels.K_on_eq_M_on]; exact Nat.min_le_left _ _
  have hss : F.M_sess ≤ F.K_on := by rw [AuthKindFuels.K_on_eq_M_on]; exact Nat.min_le_left _ _
  have hmin : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  have hCaps : CapsOK F F.M_off (compLoopCaps (a1g2RecvKindFinish S b))
      [.kOn, .kDh, .kDh, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn] := by
    rw [cGrFin.cert S b]
    exact ⟨le_rfl, le_rfl, le_rfl, hdh, hdh, hdh, le_rfl, le_rfl, hss, hmin, trivial⟩
  have hShp := (auSigDdh_exactX_and_shp_of_eval hw64 hw192 hw0 F F.M_off 0 (a1g2RecvKindFinish S b)
    hOps (grFin.cert S b) hCaps (ρ := .cons s (.cons bv .nil)) ⟨hP, trivial, trivial⟩).2
  have hLe32 : (grFin.r S b).2.1.eval 0 ≤ 32 := by
    dsimp only [grFin.r]; decide
  intro o ho
  have hco := hShp o ho
  change o.length ≤ (grFin.r S b).2.1.eval 0 at hco
  exact hco.trans hLe32

/-! ### 2-Kind Heap Deltas & Step-Fuel Lemmas for `gdhRecvFuels` -/

private noncomputable def auTGdhRecvDeltaInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * (canonAuTGdhRecvR S b w hw0).init.cost + 1000000000)

private def auTGdhRecvDelta0 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDeltaOffOn 10850 (authKindCounts b 0) n 280 100 6800050000 (gdhRecvSplitNums S b).gdh 0

private def auTGdhRecvDelta1 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDeltaOffOn 10850 (authKindCounts b 0) n 280 100 6800050000 (gdhRecvSplitNums S b).gdh 1

private def auTGdhRecvHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

private theorem hp2Kind_fin_arith' (w nIO ci cf xf m0 n c0 c1 hm : ℕ) (sp : ArmSplitNums)
    (h : pqCanon1HpOffOn w nIO ci cf xf 10850 m0 n 280 100 6800050000 sp c0 c1 ≤ hm) :
    hp2Kind (pqCanonHB w nIO) ((70 * (nIO + 1) + 30000) + (35 * ci + 1000000000))
      (pqCanonDeltaOffOn 10850 m0 n 280 100 6800050000 sp 0)
      (pqCanonDeltaOffOn 10850 m0 n 280 100 6800050000 sp 1) c0 c1 +
      ((70 * (nIO + 1) + 30000) + (35 * cf + xf)) ≤ hm := by
  dsimp only [pqCanon1HpOffOn, hp2Kind] at h ⊢
  omega

private theorem auTGdhRecv_hp2Kind_add_fin_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let hw0 : 0 < w := hw0_of_side hSide
    hp2Kind (pqCanonHB w (authNIO n)) (auTGdhRecvDeltaInit S b w hw0 n)
      (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n) c0 c1 +
      ((70 * (authNIO n + 1) + 30000) +
        (35 * (canonAuTGdhRecvR S b w hw0).finish.cost + (gdhRecvFuels S b n).gdhXF)) ≤
      auTGdhRecvHm S b n := by
  let hw0 : 0 < w := hw0_of_side hSide
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  exact hp2Kind_fin_arith' w (authNIO n)
    (canonAuTGdhRecvR S b w hw0).init.cost (canonAuTGdhRecvR S b w hw0).finish.cost
    (gdhRecvFuels S b n).gdhXF (authKindCounts b 0) n c0 c1
    (auTGdhRecvHm S b n) (gdhRecvSplitNums S b).gdh
    (auTGdhRecv_hp_le_hm (n := n) S b hw0 hq192 hc0 hc1)

private theorem auTGdhRecv_tB_on_le_delta0 (S : Setup) (b : QueryBudget) (n tB : ℕ)
    (hb : tB ≤ 10850 * (gdhRecvSplitNums S b).gdh.cOn +
      4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)) :
    (70 * (n + 1) + 30000) + tB ≤ auTGdhRecvDelta0 S b n := by
  dsimp only [auTGdhRecvDelta0, pqCanonDeltaOffOn]
  generalize (gdhRecvSplitNums S b).gdh.cOn = cOn at hb ⊢
  generalize authKindCounts b 0 = m0 at hb ⊢
  omega

private theorem auTGdhRecv_tB_off_le_delta1 (S : Setup) (b : QueryBudget) (n tB : ℕ)
    (hb : tB ≤ 10850 * (gdhRecvSplitNums S b).gdh.cOff +
      160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1)) :
    (70 * (n + 1) + 30000) + tB ≤ auTGdhRecvDelta1 S b n := by
  dsimp only [auTGdhRecvDelta1, pqCanonDeltaOffOn]
  generalize (gdhRecvSplitNums S b).gdh.cOff = cOff at hb ⊢
  generalize authKindCounts b 0 = m0 at hb ⊢
  omega

private theorem phaseFuel_canonAuTGdhRecvNatRCG_step (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw0 : 0 < w) (n : ℕ)
    (cm : Comp pqAtomicOps (kiSdJ w hw0)
      [(canonAuTGdhRecvR S b w hw0).σ, (authCodec S).Q]
      ((authCodec S).R.prod (canonAuTGdhRecvR S b w hw0).σ)) :
    phaseFuel 35 (canonAuTGdhRecvNatRCG S b hw64 n (gdhRecvFuels S b n)).step cm =
      ((70 * (n + 1) + 30000) + 5) +
        (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 :=
  rfl

private theorem gdhRecvFuels_gdhKs (S : Setup) (b : QueryBudget) (n : ℕ) :
    (gdhRecvFuels S b n).gdhKs =
      pqCanonKindListOffOn 10850 (authKindCounts b 0) n 280 100 6800050000
        (gdhRecvSplitNums S b).gdh :=
  rfl

private theorem stepFuel_pqCanonKindListOffOn_zero' {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : GameWireCodec G) (t : G.Domain) (hk0 : game.kind t = 0) :
    stepFuel w tStep (pqCanonKindListOffOn mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOn + 4000000000 * (mOn + 1) + k0 * (n + 1) + cA) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindListOffOn]; rw [hk0]; rfl

private theorem stepFuel_pqCanonKindListOffOn_one' {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : GameWireCodec G) (t : G.Domain) (hk1 : game.kind t = 1) :
    stepFuel w tStep (pqCanonKindListOffOn mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOff + 160000000 * mOn + 400000000 + k1 * (n + 1) + 400000) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindListOffOn]; rw [hk1]; rfl

private theorem auTGdhRecv_stepFuel_ge_on (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw0 : 0 < w) (n : ℕ) (t : AuthQuery S) (hk0 : (authGame S).kind t = 0) :
    let R := canonAuTGdhRecvR S b w hw0
    let F := gdhRecvFuels S b n
    let rc := canonAuTGdhRecvNatRCG S b hw64 n F
    let sp := (gdhRecvSplitNums S b).gdh
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10850 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
    let tS := 26 * (n + 1) + 3400000000
    (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t := by
  have h1 := phaseFuel_canonAuTGdhRecvNatRCG_step S b hw64 hw0 n (canonAuTGdhRecvR S b w hw0).handle
  have h2 := gdhRecvFuels_gdhKs S b n
  have h3 := stepFuel_pqCanonKindListOffOn_zero' w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * (canonAuTGdhRecvR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (gdhRecvSplitNums S b).gdh (authGame S) t hk0
  have heq := (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) h1 h2).trans h3
  dsimp only
  rw [heq]
  have hb1 := Nat.min_le_left
    (35 * (canonAuTGdhRecvR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10850 * (gdhRecvSplitNums S b).gdh.cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
  have hb2 := Nat.min_le_right
    (35 * (canonAuTGdhRecvR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10850 * (gdhRecvSplitNums S b).gdh.cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
  exact le_min (by omega) (by omega)

private theorem auTGdhRecv_stepFuel_ge_off (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw0 : 0 < w) (n : ℕ) (t : AuthQuery S) (hk1 : (authGame S).kind t ≠ 0) :
    let R := canonAuTGdhRecvR S b w hw0
    let F := gdhRecvFuels S b n
    let rc := canonAuTGdhRecvNatRCG S b hw64 n F
    let sp := (gdhRecvSplitNums S b).gdh
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10850 * sp.cOff + 160000000 * m0 + 400000000 + 30 * (n + 1))
    let tS := 150000
    (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t := by
  have hk1_eq : (authGame S).kind t = 1 := ((authGame_kind_Zero_or_One S t).2.mp hk1).1
  have h1 := phaseFuel_canonAuTGdhRecvNatRCG_step S b hw64 hw0 n (canonAuTGdhRecvR S b w hw0).handle
  have h2 := gdhRecvFuels_gdhKs S b n
  have h3 := stepFuel_pqCanonKindListOffOn_one' w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * (canonAuTGdhRecvR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (gdhRecvSplitNums S b).gdh (authGame S) t hk1_eq
  have heq := (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) h1 h2).trans h3
  dsimp only
  rw [heq]
  have hb1 := Nat.min_le_left
    (35 * (canonAuTGdhRecvR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10850 * (gdhRecvSplitNums S b).gdh.cOff + 160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1))
  have hb2 := Nat.min_le_right
    (35 * (canonAuTGdhRecvR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10850 * (gdhRecvSplitNums S b).gdh.cOff + 160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1))
  exact le_min (by omega) (by omega)

/-! ## §4. Core 2-Kind `PhaseOKG` Closers (`init`, `step`, `fin`) for `canonAuTGdhRecvR` -/

set_option linter.style.haveILetI false in
private theorem auTGdhRecv_init_core {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (x : Bytes × Bytes) (hx : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTGdhRecvR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R
      (canonAuTGdhRecvNatRCG S b hw64 n (gdhRecvFuels S b n))
    PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (auTGdhAns w hw0) R0.initP R0.tInit
      (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
        ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n)
            (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n) 0 0 (auTGdhRecvHm S b n) R.σ p.2 z.2) ∧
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
  let R := canonAuTGdhRecvR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  have hcap : Fits w authAnsCap :=
    lt_of_lt_of_le (by unfold authAnsCap; decide : authAnsCap < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw64)
  have hGen := canonKiTrunc_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) hcap (clampIn1 (a1g2RecvKindProgH S b))
    (by rw [redOpsB_pqAuthMFOpB_clampIn1]; exact a1g2RecvH_pqAuthMFOpB S b)
  have hgI := hGen.init (auTGdh_compXB_exactX w hw0 R.init)
  obtain ⟨hLayI, _, _⟩ := auTGdhRecv_layoutOK S b hw64 nIO
  have htSI_max : 10000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWI := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSI_max hSide.2.2.2
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSI_max
  have hHm0 : pqCanonHB w nIO + auTGdhRecvDeltaInit S b w hw0 n ≤ auTGdhRecvHm S b n := by
    have h0 := auTGdhRecv_hp2Kind_add_fin_le_hm hSide (Nat.zero_le _) (Nat.zero_le _)
    dsimp only at h0
    rw [hp2Kind_zero] at h0
    exact Nat.le_of_add_right_le h0
  have hinI : InOK w (pqCanonHB w nIO) ((gdhWire (authGame S)).cIn.encode x) :=
    inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 hx
  have hxFit : ValFitsW w sEnc (.prod (PB 32) (PB 32)) x :=
    valFitsW_of_noNatList sEnc (pbPairLay 32 32) rfl x (by rw [pbPair_layEnc]; exact hinI.1)
  have htDI : ndesSlopeTD (pbPairLay 32 32) w ((gdhWire (authGame S)).cIn.encode x).length ≤
      70 * (nIO + 1) + 30000 := pbPairLay_ndesSlopeTD_le hw192 hx
  have htBI : 35 * R.init.cost + exactX (auTGdhAns w hw0) E EC R.init (.cons x .nil) ≤
      35 * R.init.cost + 1000000000 :=
    Nat.add_le_add_left (auTGdhRecv_xInit_unbounded hs x hx) _
  have hBoth := natInit_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auTGdhAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.init)
    (pqCanonHB w nIO + auTGdhRecvDeltaInit S b w hw0 n) (auTGdhRecvHm S b n) 1000000000
    (35 * R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 (canonAuTGdhRecvNatRCG S b hw64 n (gdhRecvFuels S b n)).init R.init)
    hB (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) rfl (unitSer w []) (unitSer_t w [])
    R.init hgI le_rfl
    ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut
    hWI hLayI le_rfl hHm0
    ((gdhWire (authGame S)).cIn.encode x) hinI
    (pbPair_layEnc 32 32 x).symm (pbPair_layOK 32 32 x) hxFit htDI
    (unitSer_tS_le w) (fun _ => rfl) htBI le_rfl (auTGdhRecv_fitsInit_unbounded hs x hx)
  refine ⟨phaseOKG_mono_rel hBoth.1 fun _ _ ⟨hd, hinv⟩ =>
      ⟨hd, by dsimp only [NatInv2Kind]; rw [hp2Kind_zero]; exact hinv⟩,
    fun {out c_end} ho => ⟨hBoth.2 ho, ⟨(), out, rfl⟩⟩⟩

set_option linter.style.haveILetI false in
private theorem auTGdhRecv_step_core {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (snap : RAMSnapshot numRegs) (s : a1g2RecvShadowStTy.denote) (t : AuthQuery S)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 < b.q_total)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ n)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auTGdhRecvDeltaInit S b w (hw0_of_side (unboundedAuthSide_toNoWireMax hs)) n)
      (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n) c0 c1 (auTGdhRecvHm S b n)
      a1g2RecvShadowStTy snap s)
    (hR : AuTGdhRecvReach2 S b n c0 c1 s ∧ AuTGdhRecvPosCanon32 s) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTGdhRecvR S b w hw0
    let F := gdhRecvFuels S b n
    let rc := canonAuTGdhRecvNatRCG S b hw64 n F
    let fuel := stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t
    let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
    let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
    PhaseOKG w RAMMacros.none sEnc (auTGdhAns w hw0)
      (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
      fuel snap ((authGame S).encQ t) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × R.σ.denote) =>
        (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n)
            (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n) c0' c1' (auTGdhRecvHm S b n) R.σ p.2 v.2) ∧
    PhaseOKG w RAMMacros.none sEnc (auTGdhAns w hw0)
      (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
      fuel snap ((authGame S).encQ t) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × R.σ.denote) =>
        p.1 = (authRSer w []).bits v.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n)
            (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n) c0' c1' (auTGdhRecvHm S b n) R.σ p.2 v.2) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
          (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) rc.step R.handle)
            fuel snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) := by
  have hSide := unboundedAuthSide_toNoWireMax hs
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  let hw0 : 0 < w := hw0_of_side hSide
  let nIO := authNIO n
  let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
  let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
  have hc0' : c0' ≤ authKindCounts b 0 := by
    dsimp only [c0']; split_ifs with h0
    · have := hk0 h0; omega
    · exact hc0
  have hc1' : c1' ≤ authKindCounts b 1 := by
    dsimp only [c1']; split_ifs with h0
    · omega
    · have := hk1 h0; omega
  have hF := auTGdhRecv_fits_of_side (q_cap := n) hSide (le_authNIO n) (k := c0 + c1) (by omega)
  have hL : n / 9 ≤ 2 ^ 192 := hF.1
  have hn_le_nIO := authNIO_ge_n n
  have hinS : InOK w (pqCanonHB w nIO) ((authGame S).encQ t) :=
    inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 (le_trans hlen hn_le_nIO)
  have htDS : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ 70 * (n + 1) + 30000 :=
    authQLay_ndesSlopeTD_le hw192 t hlen
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hSide.2.2.2
  have hqFit : ValFitsW w sEnc authQT ((authCodec S).qenc t) :=
    authQ_valFitsW_of_fits hSide.2.2.1 hw64 t (by
      unfold Fits canonSpace at *
      have : (BitCodec.encode t).length ≤ n := hlen
      omega)
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then 26 * (n + 1) + 3400000000 else 150000
  let Pser : authRT.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
  have htS_max : tS ≤ pqCanonTSMax nIO := by
    dsimp only [tS, pqCanonTSMax]
    split_ifs <;> omega
  have hWS := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hBS := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have htS_ok : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ tS := by
    intro r ⟨hnoDh, hrlen⟩
    dsimp only [tS]
    split_ifs with h0
    · simp only [h0, ↓reduceIte] at hrlen
      have h23 := authRSer_worstCase_ansCap23_le w (π := []) (by simp) t hnoDh hrlen
      omega
    · simp only [h0, ↓reduceIte] at hrlen
      have h24 := authRSer_tS_le w t hnoDh hrlen
      omega
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let R := canonAuTGdhRecvR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  let F := gdhRecvFuels S b n
  let rc := canonAuTGdhRecvNatRCG S b hw64 n F
  let sp := (gdhRecvSplitNums S b).gdh
  let m0 := authKindCounts b 0
  let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  have hHm' : hp2Kind (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n)
      (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n) c0' c1' ≤ auTGdhRecvHm S b n :=
    Nat.le_of_add_right_le (auTGdhRecv_hp2Kind_add_fin_le_hm hSide hc0' hc1')
  have hcap : Fits w authAnsCap :=
    lt_of_lt_of_le (by unfold authAnsCap; decide : authAnsCap < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw64)
  have hGen := canonKiTrunc_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) hcap (clampIn1 (a1g2RecvKindProgH S b))
    (by rw [redOpsB_pqAuthMFOpB_clampIn1]; exact a1g2RecvH_pqAuthMFOpB S b)
  have hgS := hGen.handleAt (auTGdh_compXB_exactX w hw0 R.handle)
  obtain ⟨_, hLayS, _⟩ := auTGdhRecv_layoutOK S b hw64 nIO
  have hFitsS := auTGdhRecv_fitsStep_of S b hw0 hL t hlen (Nat.le_add_right _ _) hR.1.1
    hF.2.1 hF.2.2.1 hF.2.2.2
  have htB_ok := auTGdhRecv_costXStep S b hw64 hw192 hw0 hs.2.2.1 (by omega) hR.2 t hlen
    (fun h0 => by have := hk0 h0; omega)
  have hResp := auTGdhRecv_respStep S b hw0 hL le_rfl t hlen hR.1
  let tB := if (authGame S).kind t = 0 then
      min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10850 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
    else
      min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10850 * sp.cOff + 160000000 * m0 + 400000000 + 30 * (n + 1))
  have hPG : ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0) (wireEval R.handle ρ), Pser v.1 :=
    fun v hv => ⟨auTGdhRecv_handle_noDh S b hw0 s _ v hv, hResp v hv⟩
  have hΔ_ok : hp2Kind (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n)
      (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n) c0 c1 + (tD + tB) ≤
      hp2Kind (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n)
        (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n) c0' c1' := by
    dsimp only [c0', c1', tB, tD]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      rw [← hp2Kind_step_zero]
      exact Nat.add_le_add_left (auTGdhRecv_tB_on_le_delta0 S b n _ (Nat.min_le_right _ _)) _
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      rw [← hp2Kind_step_nonzero]
      exact Nat.add_le_add_left (auTGdhRecv_tB_off_le_delta1 S b n _ (Nat.min_le_right _ _)) _
  have hfuel_ok :
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tPre + tB +
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tSuf + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t := by
    dsimp only [natHandlePC, tD, tB, tS]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]
      exact auTGdhRecv_stepFuel_ge_on S b hw64 hw0 n t h0
    · simp only [h0, ↓reduceIte]
      exact auTGdhRecv_stepFuel_ge_off S b hw64 hw0 n t h0
  have hCodeEq : compilePhase w E EC rc.step R.handle =
      compilePhase w E EC
        (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
          tD tS authQLay (layW_authQ hw64) (authRSer w []) 3) R.handle :=
    compilePhase_natHandlePC_indep_t hw0 E EC (pqCanonFB w nIO) (compReq E EC R.handle) F.gdhXS
      (compLen E EC R.handle) F.gdhTDS F.gdhTSS tD tS authQLay (layW_authQ hw64) (authRSer w []) 3
      R.handle
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := by
    intro r ⟨hnoDh, _⟩
    rw [authRSer_bits w [] t hnoDh, authGame_decR_encode]
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hBS_any : auTGdhRecvHm S b n + tS ≤ B_any := le_trans hBS (Nat.le_max_left _ _)
  have hStepDec := natStep_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := B_any) hw0 RAMMacros.none sEnc (auTGdhAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handle)
    (hp2Kind (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n) (auTGdhRecvDelta0 S b n)
      (auTGdhRecvDelta1 S b n) c0 c1)
    (hp2Kind (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n) (auTGdhRecvDelta0 S b n)
      (auTGdhRecvDelta1 S b n) c0' c1')
    (auTGdhRecvHm S b n) 0 tB tD tS
    (stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t)
    hBS_any authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
    R.handle hgS le_rfl ((authCodec S).rdec t) ((authGame S).decR t) Pser hPG
    hWS hLayS hΔ_ok hHm' htS_ok hOut_dec snap hsnap_any hInv
    ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
    htDS htB_ok hfuel_ok hFitsS
  have hStepRaw := natStep_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := B_any) hw0 RAMMacros.none sEnc (auTGdhAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handle)
    (hp2Kind (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n) (auTGdhRecvDelta0 S b n)
      (auTGdhRecvDelta1 S b n) c0 c1)
    (hp2Kind (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n) (auTGdhRecvDelta0 S b n)
      (auTGdhRecvDelta1 S b n) c0' c1')
    (auTGdhRecvHm S b n) 0 tB tD tS
    (stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t)
    hBS_any authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
    R.handle hgS le_rfl (fun r => (authRSer w []).bits r) id Pser hPG
    hWS hLayS hΔ_ok hHm' htS_ok (fun _ _ => rfl) snap hsnap_any hInv
    ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
    htDS htB_ok hfuel_ok hFitsS
  refine ⟨?_, ?_, ?_⟩
  · rw [hCodeEq]; exact hStepDec.1
  · rw [hCodeEq]; exact hStepRaw.1
  · intro hsnap_tch out c_end ho
    rw [hCodeEq] at ho
    exact (natStep_phaseOKG_and_touched_at (I := kiSdJ w hw0)
      (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auTGdhAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handle)
      (hp2Kind (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n) (auTGdhRecvDelta0 S b n)
        (auTGdhRecvDelta1 S b n) c0 c1)
      (hp2Kind (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n) (auTGdhRecvDelta0 S b n)
        (auTGdhRecvDelta1 S b n) c0' c1')
      (auTGdhRecvHm S b n) 0 tB tD tS
      (stepFuel w (phaseFuel 35 rc.step R.handle) F.gdhKs (authGame S) t)
      hBS authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
      R.handle hgS le_rfl ((authCodec S).rdec t) ((authGame S).decR t) Pser hPG
      hWS hLayS hΔ_ok hHm' htS_ok hOut_dec snap hsnap_tch hInv
      ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
      htDS htB_ok hfuel_ok hFitsS).2 ho

private theorem auTGdhRecv_cAOut_len_le {S : Setup} {n : ℕ} (hn_min : authWireMin ≤ n) (bv : Bool) :
    ((gdhWire (authGame S)).cAOut.encode bv).length ≤ authNIO n := by
  have h1 : ((gdhWire (authGame S)).cAOut.encode bv).length = 1 := by cases bv <;> rfl
  have h512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hn_min
  have hn := authNIO_ge_n n
  omega

private theorem auTGdhRecv_pbSer32_tS_le (w nIO : ℕ) {o : Bytes} (ho : o.length ≤ 32) :
    5 + (pbSer w 32 []).time o + 5 ≤ 100 * (nIO + 1) + 40000000 := by
  have ht := pbSer_time_le w 32 o
  have hl : (BitCodec.encode o).length = 9 * o.length + 1 :=
    encode_bytes_len o
  omega

set_option linter.style.haveILetI false in
private theorem auTGdhRecv_fin_core {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (snap : RAMSnapshot numRegs) (s : a1g2RecvShadowStTy.denote) (bv : Bool)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (_hsum : c0 + c1 ≤ b.q_total)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auTGdhRecvDeltaInit S b w (hw0_of_side (unboundedAuthSide_toNoWireMax hs)) n)
      (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n) c0 c1 (auTGdhRecvHm S b n)
      a1g2RecvShadowStTy snap s)
    (hR : AuTGdhRecvReach2 S b n c0 c1 s ∧ AuTGdhRecvPosCanon32 s) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTGdhRecvR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R
      (canonAuTGdhRecvNatRCG S b hw64 n (gdhRecvFuels S b n))
    PhaseOKG w RAMMacros.none sEnc (auTGdhAns w hw0) R0.finishP R0.tFin snap
      ((gdhWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
        ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cOut.decodeOut p.1 = o) ∧
    PhaseOKG w RAMMacros.none sEnc (auTGdhAns w hw0) R0.finishP R0.tFin snap
      ((gdhWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
        p.1 = (pbSer w 32 []).bits o) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
          (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none R0.finishP R0.tFin snap
            ((gdhWire (authGame S)).cAOut.encode bv)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) := by
  have hSide := unboundedAuthSide_toNoWireMax hs
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  let hw0 : 0 < w := hw0_of_side hSide
  let nIO := authNIO n
  have hF := auTGdhRecv_fits_of_side (q_cap := n) hSide (le_authNIO n) (k := c0 + c1) (by omega)
  have htSF_max : 100 * (nIO + 1) + 40000000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWF := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSF_max hSide.2.2.2
  have hBF := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSF_max
  have hbs_len := auTGdhRecv_cAOut_len_le (S := S) hSide.2.1 bv
  have hinF := inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 hbs_len
  have htDF : ndesSlopeTD boolLay w ((gdhWire (authGame S)).cAOut.encode bv).length ≤
      70 * (nIO + 1) + 30000 := boolLay_ndesSlopeTD_le hw192 bv
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let R := canonAuTGdhRecvR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  let F := gdhRecvFuels S b n
  have hcap : Fits w authAnsCap :=
    lt_of_lt_of_le (by unfold authAnsCap; decide : authAnsCap < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw64)
  have hGen := canonKiTrunc_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) hcap (clampIn1 (a1g2RecvKindProgH S b))
    (by rw [redOpsB_pqAuthMFOpB_clampIn1]; exact a1g2RecvH_pqAuthMFOpB S b)
  have hgF := hGen.finish (auTGdh_compXB_exactX w hw0 R.finish)
  obtain ⟨_, _, hLayF⟩ := auTGdhRecv_layoutOK S b hw64 nIO
  have hΔF := auTGdhRecv_hp2Kind_add_fin_le_hm hSide hc0 hc1
  dsimp only at hΔF
  have htBF : 35 * R.finish.cost + exactX (auTGdhAns w hw0) E EC R.finish (.cons s (.cons bv .nil)) ≤
      35 * R.finish.cost + F.gdhXF :=
    Nat.add_le_add_left (auTGdhRecv_costXFin_of_stOK S b n hw64 hw192 hw0 s bv hR.2) _
  have hFitsF := auTGdhRecv_fitsFin_of S b hw0 hF.1 bv (Nat.le_add_right _ _) hR.1.1
    hF.2.1 hF.2.2.1 hF.2.2.2
  have hPGF : ∀ o ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0) (wireEval R.finish (.cons s (.cons bv .nil))),
      o.length ≤ 32 :=
    auTGdhRecv_finish_len_le_32 S b hw64 hw192 hw0 s bv hR.2
  let pc := natFinishPC hw0 (pqCanonFB w nIO) (compReq E EC R.finish) F.gdhXF
    (compLen E EC R.finish) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    boolLay (layW_bool w) (pbSer w 32 []) 3
  have hlBF : (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.finish := hgF.toGenOKCF.1 _ _ _
  have hdsBits := desSerOKG_of_V (natDesSerOK_finishVR_at (I := kiSdJ w hw0) hw0 RAMMacros.none
    sEnc (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
    (hp2Kind (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n) (auTGdhRecvDelta0 S b n)
      (auTGdhRecvDelta1 S b n) c0 c1)
    (auTGdhRecvHm S b n) F.gdhXF (compLen E EC R.finish)
    (35 * R.finish.cost + F.gdhXF) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    boolLay (layW_bool w) rfl (pbSer w 32 [])
    (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length) hlBF
    (fun bs' o => bs' = (pbSer w 32 []).bits o) (fun o : Bytes => o.length ≤ 32) _ hPGF
    hWF hLayF hΔF (fun o ho => auTGdhRecv_pbSer32_tS_le w nIO ho) (fun _ _ => rfl) snap s hInv
    ((gdhWire (authGame S)).cAOut.encode bv) hinF
    (bool_layEnc bv).symm (bool_layOK bv) trivial htDF)
  have hPhaseBits := phaseOKG_of_genOKCF hgF.toGenOKCF pc le_rfl snap
    ((gdhWire (authGame S)).cAOut.encode bv) (.cons s (.cons bv .nil)) htBF
    (le_rfl : pc.tPre + (35 * R.finish.cost + F.gdhXF) + pc.tSuf + 1 ≤
      phaseFuel 35 (canonAuTGdhRecvNatRCG S b hw64 n F).fin R.finish)
    id (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) => p.1 = (pbSer w 32 []).bits o)
    hdsBits hFitsF
  have hDecOut : ∀ o : Bytes,
      ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cOut.decodeOut
        ((pbSer w 32 []).bits o) = o := by
    intro o
    rw [pbSer_bits]
    exact nativeWire_bytes_decodeOut [] o
  refine ⟨phaseOKG_mono_rel hPhaseBits fun p o heq => by rw [heq, hDecOut], hPhaseBits,
    fun hsnap_tch out c_end ho => ?_⟩
  exact (natFin_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auTGdhAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
    (hp2Kind (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n) (auTGdhRecvDelta0 S b n)
      (auTGdhRecvDelta1 S b n) c0 c1)
    (auTGdhRecvHm S b n) F.gdhXF (35 * R.finish.cost + F.gdhXF)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    (phaseFuel 35 (canonAuTGdhRecvNatRCG S b hw64 n F).fin R.finish)
    hBF boolLay (layW_bool w) rfl (pbSer w 32 []) (pbSer_t w 32 []) R.finish hgF le_rfl
    ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cOut.decodeOut
    (fun o : Bytes => o.length ≤ 32) hPGF hWF hLayF hΔF
    (fun o ho => auTGdhRecv_pbSer32_tS_le w nIO ho) (fun o _ => hDecOut o) snap hsnap_tch hInv
    ((gdhWire (authGame S)).cAOut.encode bv) hinF
    (bool_layEnc bv).symm (bool_layOK bv) trivial htDF htBF le_rfl hFitsF).2 ho

/-! ## §5. `Arm1PhaseLeaves`, `Arm1HonestLeaves`, `KernelSim1`, `CanonDom1`, & Closed Certificate -/

private noncomputable def auTGdhRecvPhaseLeaves (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Arm1PhaseLeaves S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) pqChalAnsBudget (gdhWire (authGame S))
      (authM5GdhRecvRed S b w n) :=
  let hSide := unboundedAuthSide_toNoWireMax hs
  let hw0 : 0 < w := hw0_of_side hSide
  let hL : n / 9 ≤ 2 ^ 192 :=
    (auTGdhRecv_fits_of_side (q_cap := n) hSide (le_authNIO n) (k := 0) (Nat.zero_le _)).1
  let hq17 : n / 9 ≤ 2 ^ 17 := hq17_of_le_ramWireMax hs.2.2.1
  arm1PhaseLeaves_cast_tr (authM5GdhRecvRed_at_hw0 S b hs.1.1 hw0 n).symm
    (auTGdhPhaseLeaves_of_R_rc S b hw0 (canonAuTGdhRecvR S b w hw0)
      (canonAuTGdhRecvNatRCG S b hs.1.1 n (gdhRecvFuels S b n))
      (gdhRecvFuels S b n).gdhKs
      (auTGdhRecvDeltaInit S b w hw0 n) (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n)
      (auTGdhRecvHm S b n)
      (fun c0 c1 s => AuTGdhRecvReach2 S b n c0 c1 s ∧ AuTGdhRecvPosCanon32 s)
      (fun x => forall_and_of (auTGdhRecv_reachInit S b (q_cap := n) hw0 x)
        (auTGdhRecv_posCanon32_init S b hw0 x))
      (fun hc0 _ hsum _ ht hR =>
        forall_and_of (auTGdhRecv_reachStep0 S b hw0 hL _ ht hR.1)
          (auTGdhRecv_posCanon32_step S b hs.1.1 hs.1.2 hw0 hs.2.2.1 hR.2 _ ht
            (by omega) (fun _ => by omega)))
      (fun _ _ hsum hk ht hR =>
        forall_and_of (auTGdhRecv_reachStep1 S b hw0 hL _ ht hR.1)
          (auTGdhRecv_posCanon32_step S b hs.1.1 hs.1.2 hw0 hs.2.2.1 hR.2 _ ht
            (by omega) (fun h0 => absurd h0 hk)))
      (auTGdhRecv_init_core hs)
      (fun snap s bv hc0 hc1 hsum hN hR2 =>
        (auTGdhRecv_fin_core hs snap s bv hc0 hc1 hsum hN hR2).2)
      (fun snap s t hc0 hc1 hlt hk0 hk1 hlen hN hR2 =>
        (auTGdhRecv_step_core hs snap s t hc0 hc1 hlt hk0 hk1 hlen hN hR2).2)
      (canonAuTGdhRecvR_init_compQFit_of S b w hw0 (auTGdhShortAns w hw0) AuSigDdhShortDom)
      (fun s bv => canonAuTGdhRecvR_finish_compQFit_of S b w hw0 (auTGdhShortAns w hw0)
        AuSigDdhShortDom auSigDdhShortDom_of_not_var (.cons s (.cons bv .nil)))
      (fun _ _ _ _ ht hR =>
        auTGdhRecv_qShortStep_shortDom S b hw0 hq17 _ ht (Nat.le_add_right _ _) hR.1.1)
      (fun s t hk => canonAuTGdhRecvR_handle_kind1_compQFit_of S b w hw0 (auTGdhShortAns w hw0)
        AuSigDdhShortDom auSigDdhShortDom_of_not_var s t hk)
      (auTGdhRecv_init_nq_le S b hw0)
      (auTGdhRecv_finish_nq_le S b hw0)
      (auTGdhRecv_handle_nq_le S b hw0)
      (auTGdhRecv_handle_noDh S b hw0))

private noncomputable def auTGdhRecvHonestLeaves (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Arm1HonestLeaves b w n (authKindCounts b) GdhInHonest SigDdhAnsHonest (gdhWire (authGame S))
      (authM5GdhRecvRed S b w n) :=
  let hSide := unboundedAuthSide_toNoWireMax hs
  let hw0 : 0 < w := hw0_of_side hSide
  let hL : n / 9 ≤ 2 ^ 192 :=
    (auTGdhRecv_fits_of_side (q_cap := n) hSide (le_authNIO n) (k := 0) (Nat.zero_le _)).1
  let hq17 : n / 9 ≤ 2 ^ 17 := hq17_of_le_ramWireMax hs.2.2.1
  arm1HonestLeaves_cast_tr (authM5GdhRecvRed_at_hw0 S b hs.1.1 hw0 n).symm
    (auTGdhHonestLeaves_of_R_rc S b hw0 hs.2.1 (canonAuTGdhRecvR S b w hw0)
      (canonAuTGdhRecvNatRCG S b hs.1.1 n (gdhRecvFuels S b n))
      (gdhRecvFuels S b n).gdhKs
      (auTGdhRecvDeltaInit S b w hw0 n) (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n)
      (auTGdhRecvHm S b n)
      (fun c0 c1 s => AuTGdhRecvReach2 S b n c0 c1 s ∧ AuTGdhRecvPosCanon32 s)
      (AuTGdhRecvHonestSt n)
      (fun x => forall_and_of (auTGdhRecv_reachInit S b (q_cap := n) hw0 x)
        (auTGdhRecv_posCanon32_init S b hw0 x))
      (fun hc0 _ hsum _ ht hR =>
        forall_and_of (auTGdhRecv_reachStep0 S b hw0 hL _ ht hR.1)
          (auTGdhRecv_posCanon32_step S b hs.1.1 hs.1.2 hw0 hs.2.2.1 hR.2 _ ht
            (by omega) (fun _ => by omega)))
      (fun _ _ hsum hk ht hR =>
        forall_and_of (auTGdhRecv_reachStep1 S b hw0 hL _ ht hR.1)
          (auTGdhRecv_posCanon32_step S b hs.1.1 hs.1.2 hw0 hs.2.2.1 hR.2 _ ht
            (by omega) (fun h0 => absurd h0 hk)))
      (fun x => auTGdhRecv_honInit_gsupp_hon S b hw0 x n)
      (fun ht hs' => auTGdhRecv_honStep hSide ht hs')
      (fun x hx => (auTGdhRecv_init_core hs x hx).1)
      (fun snap s t hc0 hc1 hlt hk0 hk1 hlen hN hR2 =>
        (auTGdhRecv_step_core hs snap s t hc0 hc1 hlt hk0 hk1 hlen hN hR2).2.1)
      (canonAuTGdhRecvR_init_compQFit_of S b w hw0 (auTGdhAns w hw0)
        (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)))
      (fun _ _ _ _ ht hR =>
        auTGdhRecv_qShortStep S b hw0 hq17 _ ht (Nat.le_add_right _ _) hR.1.1)
      (fun s t hk => canonAuTGdhRecvR_handle_kind1_compQFit_of S b w hw0 (auTGdhAns w hw0)
        (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) authSigDdhDomShort_of_not_var s t hk)
      (auTGdhRecv_handle_noDh S b hw0))

set_option linter.style.haveILetI false in
private theorem auTGdhRecv_kernel_of_ans (S : Setup) (b : QueryBudget) {w n : ℕ}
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
      Ans' (canonAuTruncR tightWidths (clampIn1 (a1g2RecvKindProgH S b)))
      (gdhWire (authGame S)) (authM5GdhRecvRed S b w n) w b.q_total oa x := by
  have hSide := unboundedAuthSide_toNoWireMax hs
  have hw64 : 64 ≤ w := hs.1.1
  let hw0 : 0 < w := hw0_of_side hSide
  have hL : n / 9 ≤ 2 ^ 192 :=
    (auTGdhRecv_fits_of_side (q_cap := n) hSide (le_authNIO n) (k := 0) (Nat.zero_le _)).1
  let B_ws := pqAuthSigDdhWireSecW tightWidths
  let f := pqBaseSampFn w hw0
  letI := B_ws.domCodec
  letI := B_ws.pairCodec
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  rw [authM5GdhRecvRed_at_hw0 S b hw64 hw0 n]
  let nIO := authNIO n
  let R := canonAuTGdhRecvR S b w hw0
  let F := gdhRecvFuels S b n
  let rc := canonAuTGdhRecvNatRCG S b hw64 n F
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
    (fun c0 c1 snap s => NatInv2Kind w sEnc (pqCanonHB w nIO) (auTGdhRecvDeltaInit S b w hw0 n)
      (auTGdhRecvDelta0 S b n) (auTGdhRecvDelta1 S b n) c0 c1 (auTGdhRecvHm S b n) R.σ snap s)
    (fun c0 c1 s => AuTGdhRecvReach2 S b n c0 c1 s ∧ AuTGdhRecvPosCanon32 s)
    x b.q_total (authKindCounts b 0) (authKindCounts b 1)
    (forall_and_of (auTGdhRecv_reachInit S b (q_cap := n) hw0 x)
      (auTGdhRecv_posCanon32_init S b hw0 x))
    (fun c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR v hv => by
      rw [hws_game] at hk0 hk1 ⊢
      by_cases h0 : (authGame S).kind t = 0
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact forall_and_of (auTGdhRecv_reachStep0 S b hw0 hL t ht hR.1)
          (auTGdhRecv_posCanon32_step S b hw64 hs.1.2 hw0 hs.2.2.1 hR.2 t ht
            (by omega) (fun _ => by have := hk0 h0; omega)) v hv
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact forall_and_of (auTGdhRecv_reachStep1 S b hw0 hL t ht hR.1)
          (auTGdhRecv_posCanon32_step S b hw64 hs.1.2 hw0 hs.2.2.1 hR.2 t ht
            (by omega) (fun h0' => absurd h0' h0)) v hv)
    (auTGdhRecv_init_core hs x (gdhInHonest_cIn_len_le hs.2.1 huv)).1
    (fun c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hInv hR => by
      rw [hws_game] at hk0 hk1 ⊢
      exact (auTGdhRecv_step_core hs snap s t hc0 hc1 hklt hk0 hk1 ht hInv hR).1)
    (fun c0 c1 snap s bv hc0 hc1 hsum hInv hR =>
      (auTGdhRecv_fin_core hs snap s bv hc0 hc1 hsum hInv hR).1)
    (fun _ => oa) (fun _ => hQ) (fun _ => hQ0) (fun _ => hQ1) (fun _ => hFit)
    (Computational.Proofs.WordRAM.Compile.StatefulChal.implA (kiSdJ w hw0) Ans')
    (answersIn_implA_mono hAns)

private theorem auTGdhRecv_dom_of_bounds (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A₀ : AnsPred (kiSdJ w (hw0_of_side (unboundedAuthSide_toNoWireMax hs))))
    (Q_dom₀ : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    (hQ₀ : ∀ g z, isVarSigDdhTag g = false → Q_dom₀ g z)
    (hStepOn :
      let hw0 := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
      ∀ {c0 c1 : ℕ} {s : a1g2RecvShadowStTy.denote} {t : AuthQuery S},
        c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
        (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n →
        AuTGdhRecvReach2 S b n c0 c1 s ∧ AuTGdhRecvPosCanon32 s →
        compQFit (I := kiSdJ w hw0) A₀ Q_dom₀
          (canonAuTGdhRecvR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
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
      (canonAuTruncR tightWidths (clampIn1 (a1g2RecvKindProgH S b))) oa x :=
  let hSide := unboundedAuthSide_toNoWireMax hs
  let hw0 := hw0_of_side hSide
  let hL : n / 9 ≤ 2 ^ 192 :=
    (auTGdhRecv_fits_of_side (q_cap := n) hSide (le_authNIO n) (k := 0) (Nat.zero_le _)).1
  canonDom1_auTGdh_of_R S b hw0
    (canonAuTruncR tightWidths (clampIn1 (a1g2RecvKindProgH S b)))
    (canonAuTGdhRecvR S b w hw0) rfl
    (fun c0 c1 s => AuTGdhRecvReach2 S b n c0 c1 s ∧ AuTGdhRecvPosCanon32 s) x
    (forall_and_of (auTGdhRecv_reachInit S b (q_cap := n) hw0 x)
      (auTGdhRecv_posCanon32_init S b hw0 x))
    (fun hc0 _ hsum _ ht hR =>
      forall_and_of (auTGdhRecv_reachStep0 S b hw0 hL _ ht hR.1)
        (auTGdhRecv_posCanon32_step S b hs.1.1 hs.1.2 hw0 hs.2.2.1 hR.2 _ ht
          (by omega) (fun _ => by omega)))
    (fun _ _ hsum hk ht hR =>
      forall_and_of (auTGdhRecv_reachStep1 S b hw0 hL _ ht hR.1)
        (auTGdhRecv_posCanon32_step S b hs.1.1 hs.1.2 hw0 hs.2.2.1 hR.2 _ ht
          (by omega) (fun h0 => absurd h0 hk)))
    A₀ Q_dom₀
    (canonAuTGdhRecvR_init_compQFit_of S b w hw0 A₀ Q_dom₀ x)
    hStepOn
    (fun s t hk => canonAuTGdhRecvR_handle_kind1_compQFit_of S b w hw0 A₀ Q_dom₀ hQ₀ s t hk)
    (fun s bv => canonAuTGdhRecvR_finish_compQFit_of S b w hw0 A₀ Q_dom₀ hQ₀ (.cons s (.cons bv .nil)))
    Ans' hAns₀ hAns Q_dom hQdom oa hQ hQ0 hQ1 hFit

/-- **Closed Audit-M5 Arm 4 (`gdhRecv`)**: `a1g2RecvKindProg` Word-RAM certificate
(`0` open hypotheses). -/
def authM5GdhRecvCert_closed (S : Setup) : AuthM5GdhRecvCert S where
  red := authM5GdhRecvRed S
  tight b w n hs := by
    rw [authM5GdhRecvRed_of_ge64 S b hs.1.1 n]
    exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
      (auth_gdhRecv_rawStats hs (gdhRecvFuels S b n)) natFieldBits_two_pow_22_le
  res b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_gdhRecv_fuels_okT S b hs
    have hCH := arm1ChainHonest_of_leaves (auTGdhRecvPhaseLeaves S b hs)
      (auTGdhRecvHonestLeaves S b hs)
    have hQC :
        ∀ x, GdhInHonest x → ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n → ∀ oa,
          AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa →
          AuthAdvOK S b oa →
          ∀ j : Fin 3,
            IsQueryBoundP
              (simulateQ (_root_.MainSecurity.restrictAnsAt (spec := primSpec + sigAndDdhSpec)
                  pqChalAnsBudget)
                ((authM5GdhRecvRed S b w n).evalKernel w RAMMacros.none (gdhWire (authGame S))
                  (fun _ => oa) x b.q_total))
              (fun q => UnboundedAssembly.liftChalPred
                (W := _root_.MainSecurity.specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)
                (gdhChalPreds j) q = true)
              (![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] j) := by
      intro x huv _ oa hAdv hAdvOK
      let hSide := unboundedAuthSide_toNoWireMax hs
      let hw0 : 0 < w := hw0_of_side hSide
      let hq17 : n / 9 ≤ 2 ^ 17 := hq17_of_le_ramWireMax hs.2.2.1
      obtain ⟨hQ, hQ0, hQ1, hFit⟩ := advGameBounded_to_kindBounds hAdv
      let Ans' : AnsPred pqAuthSigAndDdhIface := fun g x' y =>
        (∃ a : (primSpec + sigAndDdhSpec).Range ((pqAuthSigDdhWireSecW tightWidths).toQ g x'),
          ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
            ((pqAuthSigDdhWireSecW tightWidths).toQ g x') a ∧
          (pqAuthSigDdhWireSecW tightWidths).ansBack g x' a = y) ∧
        nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) g x' y
      exact au_tgdh_queryCaps_of_ans_of hw0 (a1g2RecvKindProgH S b) (a1g2RecvH_inRange S b)
        (fun A U V => a1g2RecvKindProgH_ddhBounded S b A (U, V))
        (fun A U V => a1g2RecvKindProgH_sigBounded S b A (U, V))
        (fun A U V => a1g2RecvKindProgH_primBounded S b A (U, V)) Ans' AuSigDdhShortDom
        (fun g x' a hq ha => ⟨⟨a, ha, rfl⟩, auSigDdh_hAns_shortDom g x' a hq ha⟩)
        hAdvOK
        (auTGdhRecv_kernel_of_ans S b hs Ans' (fun _ _ _ h => h.2) oa hQ hQ0 hQ1 hFit x huv)
        (auTGdhRecv_dom_of_bounds S b hs (auTGdhShortAns w hw0) AuSigDdhShortDom
          auSigDdhShortDom_of_not_var
          (fun _ _ _ _ ht hR =>
            auTGdhRecv_qShortStep_shortDom S b hw0 hq17 _ ht (Nat.le_add_right _ _) hR.1.1)
          Ans' (primShortAns_to_auTGdhShortAns hw0) (fun _ _ _ h => h.2)
          AuSigDdhShortDom (fun _ _ h => h) oa hQ hQ0 hQ1 hFit x)
    rw [authM5GdhRecvRed_of_ge64 S b hs.1.1 n] at hCH hQC ⊢
    exact authM5_res1_of_raw (auth_gdhRecv_rawStats hs (gdhRecvFuels S b n))
      ⟨h1, h2, h3, hCH.chain_halts, hCH.honestResp, hQC⟩
  adv_eq b w n hs A hFit P hP hSpqr := by
    have hw0 : 0 < w := by have := hs.1.1; omega
    let hSide := unboundedAuthSide_toNoWireMax hs
    let hq17 : n / 9 ≤ 2 ^ 17 := hq17_of_le_ramWireMax hs.2.2.1
    obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
    have hBnd := pqxdhAuth1KeyKind_gdhRecv_bounded S b A
    exact authM5_gdh_adv_eq hs.1 (a1g2RecvKindProg S b) (a1g2RecvKindProgH S b)
      (a1g2RecvH_inRange S b) hP hSpqr
      (fun U V hUV => kernelSim1_congr_hw (hw0_of_side hSide) hw0
        (auTGdhRecv_kernel_of_ans S b hs
          (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
          (fun _ _ _ h => h) A.1.run hQ hQ0 hQ1 hFit (U, V) hUV))
      (fun U V _ => canonDom1_congr (pqBaseSampFn_proof_irrel w (hw0_of_side hSide) hw0) rfl
        (auTGdhRecv_dom_of_bounds S b hs (auTGdhAns w (hw0_of_side hSide))
          (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) authSigDdhDomShort_of_not_var
          (fun _ _ _ _ ht hR =>
            auTGdhRecv_qShortStep S b (hw0_of_side hSide) hq17 _ ht (Nat.le_add_right _ _) hR.1.1)
          (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
          (fun _ _ _ h => h) (fun _ _ _ h => h)
          (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ _ h => h)
          A.1.run hQ hQ0 hQ1 hFit (U, V)))
      (fun U V hUV => a1g2RecvKindProgH_elim S b P hP (fun _ => A.1.run) (U, V) hUV)
      (fun U V => a1g2RecvKindProgH_primBounded S b A (U, V))
      hBnd.1 hBnd.2.1

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCert
