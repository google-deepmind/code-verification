/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`authM5CpaRed`, `authM5CpaTrans`, `canonAuCpaM5R2` in signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase
-- proof-setup: allow-public-import (`AuthDomShort` in exported signature)
public import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg
-- proof-setup: allow-public-import (`canonAuthPrimR2`, `pqAuthPrimWireSecW`, `tightWidths` in signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
-- proof-setup: allow-public-import (`KernelSim2Q` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
-- proof-setup: allow-public-import (`pqBaseSampFn` in exported signature)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
-- proof-setup: allow-public-import (`hw0OfSide` in exported signature)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage
-- proof-setup: allow-public-import (`Arm2ChainHonest` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
-- proof-setup: allow-public-import (`auAuthPrimCapG`, `nativeAnsAG` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
-- proof-setup: allow-public-import (`UnboundedAuthSide`, `AdvGameBounded`, `AuthAdvOK`, `cpaChOK` in signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
-- proof-setup: allow-public-import (`pqAuthPrimAnsBridge` in exported signature)
public import Computational.Proofs.WordRAM.Native.PqAnsBridge
-- proof-setup: allow-public-import (`aeadCpaM5_1KeyKindProg` in `auCpaM5_hChooseLen`)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa
-- proof-setup: allow-public-import (`aeadCpaM5_1KeyKindProgH` in exported signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalAtBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Audit-M5 `Auth.cpa` `KernelSim2Q`, `Arm2ChainHonest`, `queryCap`, & `hChooseLen` (`AuthM5WCpaSim`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Certifies `aeadCpaM5_1KeyKindProgH` via `PqAuthRegimeArms` (`evalCompR`) and closes all four
obligations required by `AuthM5WCpaCert` via `PqAuthRegime2Stage.{Auth2StagePack,Auth2StageHonestPack}`:
1. `auCpaM5_hChooseLen`: stage-1 plaintext-length bound;
2. `auCpaM5_kernelSim2Q_closed`: full 2-stage `KernelSim2Q` simulation;
3. `auCpaM5_chainHonest_closed`: worst-case `chain_halts` + honest-run `honestResp` (`Arm2ChainHonest`);
4. `auCpaM5_queryCap_closed`: answer-bounded primitive query-cap (`primQueryBudget S b`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaSim

open Classical (propDecidable)
open OracleComp (construct_query_bind mem_support_query)
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec RAMMacros RAMSnapshot
  ramRunPhase stepFuel)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface PB TwoStageCostedReduction Var bits
  bundleV pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes PreKeyBundleInput PreKeyMsg
  Primitives QueryBudget Setup SetupFits32 authMaxAdLen authMaxMsgLen authMaxWireLen
  authPrimIfacePrimQueryWeight authSpec primBaseImpl primQueryBudget)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted (B authRT authRdec pqPrimIface pqxdhOps)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind samplerZeroQueryWeight
  stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs renaming letV → hsLetV
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT authHybridStateTy authRespTy
  idealAuthSessionTy idealShadowTy letV recvQTy sendQTy)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length lawfulBitCodec_prod)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedCtx embedTy embedVar mapComp mapExpr
  mapOpExpr one_le_authPTag_qCost projVal tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy
  emptyRoBothAvlE roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
  (ofBudget_bits_K_cap_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5StateTy finalizeAuthM5ClosedKC liftM5Comp1 m5CorruptB
  m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RegisterB preparedM5SendTy syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA
  prepareAuthM5RecvHC prepareAuthM5SendHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa
  (aeadCpaM5_1KeyKindProg cmIncSend cpaM5BaseArmC cpaM5KindChDoneC cpaM5KindFinishC cpaM5KindInitC
  cpaM5RoArmC cpaM5RoRootArmC m5CpaChDoneLegC m5CpaChOutAtomTy m5CpaInitLegC m5CpaMetaTy
  m5CpaPayloadAtomTy m5CpaPayloadTy m5CpaResLegTy m5CpaShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
  (aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindHandlePostHC
  cpaM5KindHandlePreHC cpaM5KindInitHC cpaM5KindResumeHC cpaM5RecvArmHC cpaM5SendPostArmHC
  cpaM5SendPreArmHC cpaM5WrapInlH m5CpaPreLegHTy m5CpaRecvClosedHC m5CpaRecvHC m5CpaResLegHTy
  m5CpaResumeLegHC m5CpaSendPostClosedHC m5CpaSendPostHC m5CpaSendPreClosedHC m5CpaSendPreHC
  m5CpaShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
  (aeadCpaM5_1KeyKindProgH_q_prim aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget
  cpaM5KindChDoneHC_queries_eq cpaM5KindHandlePostHC_queries_le cpaM5KindHandlePreHC_queries_le
  cpaM5KindInitHC_queries_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine
  (AllGameQueriesM5 aeadCpaM5_1KeyKindProg_choose_msgs_pred)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs SumTag)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (pullEnv pullEnv_get
  wireEval_renameM)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG compQFit)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats (cpaM5H_inRange cpaM5H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (RedOps2 redOps2_of_redOps2B)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (boolSer_t pbTripleSer_t unitSer_t)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (queries_unit_le_cost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (aeadCpaM5_1KeyKindProgH_splitCert
  authM5CpaKs authM5CpaRed authM5CpaRed_of_ge64 authM5CpaSplitNums authM5CpaSplitNums_eq
  authM5CpaTrans authM5CpaXF authM5CpaXR canonAuCpaM5G_redGenOK2HT canonAuCpaM5NatRC2
  canonAuCpaM5R2 canonAuCpaM5_costAtS_on_le canonAuCpaM5_hp_le_hm cpaM5H_phases_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPrimC
  canonAuthPrimR2 canonAuthPrimR2_totalQueries pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage (Auth2StageHonestPack
  Auth2StagePack CapPat and_imp_intro au2Stage_inOK auPrim_gsuppFinite authGame_kind_eq authN0
  authN0_ge32 authN0_mono_succ authN0_succ auth_ctx auth_q_fit capsOk_of_patEq cert_prim_dom1
  cert_prim_dom2 cert_prim_domM cert_prim_hon1 cert_prim_hon2 cert_prim_short
  compNatLitsOk_prim_of_leBI compOkAt_syncM5ShadowResp compQFit_syncM5ShadowResp
  dispatchAuthQ_prePost_domShort fin2_eq_one_of_ne_zero gsupp_dispatchAuthQ_prePost hw0OfSide
  imp_comp kStep kStep_le_two_q kStep_upd mkRamPostPair mkRamPrePair mkRamResPair o4
  phaseOKG_congr_prog phaseOKG_out_elim_imp prim_dispatch_canonPrim_costAtS_off prim_kind1_guarded
  prim_reSamp_dom_short q_total_pos_of_rem sat_rshp_le sat_rshp_mono_noM sat_rshp_step
  sat_rshp_step_sameM sat_rshp_to_next_noM tagsSmall_of_smallB valFitsW_of_sat_rshp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (CompOkAt SyncInTy authPTagInRangeB
  authStShpH b1568 b32 b93 bC bW cK capsOk_of_rawEq checkHon1 checkHon2 checkShort checkWp1
  checkWp2 checkWpM compLitsLeBI compNatLitsOk_of_leBI compOkAt_bind compOkAt_caseSum
  compOkAt_liftM5Comp1_raw compOkAt_mono compOkAt_of_checkFin compOkAt_of_checkShort
  compOkAt_of_checkWp1 compOkAt_ret
  compOkAt_shadowArmC compOkAt_shadowBindC compOkAt_shadowFstC compOkAt_shadowInitC
  compQFit_compRename_eq compQFit_of_noQueriesB compQPred compRename_eq_renameM drKeyShpW
  eval_m5Corrupt_dom eval_m5Corrupt_hon eval_m5GenOpk_dom eval_m5GenOpk_hon eval_m5GenOpk_short
  eval_m5GenSpk_dom eval_m5GenSpk_hon eval_m5GenSpk_short eval_m5InitPrin_dom eval_m5InitPrin_hon
  eval_m5InitPrin_short eval_m5Register_dom eval_m5Register_hon eval_m5Register_short fuelTagRaw
  gsupp_canonAuthPrimC_reSamp_honest iasShpH idealShpW initKemRecShpW m5StShpH m5StShpW msgKeysShpH
  n0N nNext o1 p8PeerShpH prinShpH prinShpW pullEnv_of_get r1 rawPrimLift1 recvKemRecShpW recvSh3
  recvShH recvShShortH recvShW respOffOutW respOffOutW_noDh_and_len respOnOutW
  respOnOutW_noDh_and_len roBothAvlShpW sendShH sendShW sidShp snap_touched_lt_max syncBodyC tsSync)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk compLoopCaps
  evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag LinB NatB REnv RShp
  pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk RegimeCtx TagsSmall)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk AuthPTagDomQ
  AuthPTagDomSmall HonestPrimAnsR RespFitR authAdv_isGameKindB_bounds authAtomicSmpEval
  authQueryBaseShpH authQueryBaseShpH_sat authQueryOffShpC authQueryOffShpC_sat
  authQueryOnShp3_sat authQueryRecvShortKemShpH_sat authQueryRecvShpH_sat authQuerySendShpH_sat
  bMaxM bundleShp canonPrimReSamp_queries_unit linOfM pqPrimHonestSiteD pqPrimHooksDom
  pqPrimHooksDom_sound_plus pqPrimHooksHonest pqPrimHooksHonest_sound pqPrimHooksShort
  pqPrimHooksShort_sound pqPrimRawAns
  pqPrimRawSiteDPlus pqPrimReSampAns pqPrimShortRawAns pqPrimShortReSampAns respBaseOutH
  respBaseOutH_to_respFitR respRecvOutH respRecvOutH_to_respFitR respRecvShortKemOutH
  respRecvShortKemOutH_to_respFitR respSendOutH respSendOutH_to_respFitR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums authNIO_ge_n
  costAtS_reSampC pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm2ChainHonest Arm2QueryCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOps2B_canonAuthPrimR2_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK
  natCD_phaseOKG_and_touched_at natFin2_phaseOKG_and_touched_at natInit_phaseOKG_and_touched_at
  phaseOKG_of_genOKCF pqCanon2Hp
  pqCanon2HpRes pqCanonDelta pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le
  pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax
  q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalAtBase (checkHon2_at_of_fast
  checkWp1_at_of_fast checkWp2_at_of_fast compLitsLeBI_eq_fast compLoopCaps_eq_acc
  evalAtCompFast)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase (AtT checkWp1A fAtEnvOfREnv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks (checkFin_mapPrim_dom
  checkHon1_mapPrim_hon checkShort_mapPrim_short checkWp1_mapPrim_dom checkWpM_mapPrim_dom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase (compLitsLeBI_mapPrim
  compLitsLeBPqFast compLitsLeBPq_eq_fast compLoopCapsPqAcc compLoopCapsPq_eq_acc
  compLoopCaps_mapPrim compQPred_eq_fast psampLitsLeBFast psampLitsLeB_eq_fast)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG
  pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AuthAdvOK CpaIn₂Honest
  UnboundedAuthSide UnitInHonest authNIO cpaChOK)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge valFitsW_of_layNoNat)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le authRSer_pre_tS_le
  authRSer_tS_le boolSer_tS_le layW_bool layW_fin2Pair layW_optPb layW_unit natFin2PC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt natDesSerOK_fin2VR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authRSer boolLay boolSer
  bool_layEnc bool_layOK fin2PairLay fin2Pair_layEnc fin2Pair_layOK flatSer_time_bits_le
  nativeWire_decodeOut_encode optPbLay optPb_layEnc optPb_layOK pbTripleSer pbTripleSer_bits
  pbTripleSer_time_le regLen_ge13 unitLay unitSer unit_layEnc unit_layOK)

attribute [local instance] propDecidable

private abbrev FK (S : Setup) (b : QueryBudget) : AuthKindFuels := AuthKindFuels.ofBudget S b
private abbrev SatW (w M N0 : ℕ) {t} (s : RShp t) (v : t.denote) : Prop :=
  AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s) v
private abbrev DomOk (w : ℕ) {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :=
  CompOkAt pqAuthPrimIface w pqPrimRawAns
    (fun g u => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g u ∧ AuthPTagDomSmall g u)
    (pqPrimRawSiteDPlus w) c
private abbrev HonOk (w : ℕ) {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :=
  CompOkAt pqAuthPrimIface w HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w) c
private abbrev PrimPhaseOk {w : ℕ} (hw0 : 0 < w) {Γ τ : _}
    (c : Comp pqAtomicOps (kiPrJ w hw0) Γ τ) (ρ : Env Γ) (P : τ.denote → Prop) (cap : ℕ) : Prop :=
  let Ans := pqPrimReSampAns w hw0
  compFitsW w sEnc Ans c ρ ∧
  (∀ v ∈ gsupp (kiPrJ w hw0) Ans (wireEval c ρ), P v) ∧
  compQFit (I := kiPrJ w hw0) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) c ρ ∧
  compQFit (I := kiPrJ w hw0) (pqPrimShortReSampAns w hw0) AuthPTagDomQ c ρ ∧
  exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) c ρ ≤ cap
private abbrev SyncOk (w M N0 : ℕ) (F : AuthKindFuels) (A : AnsPred pqAuthPrimIface)
    (Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop)
    (W : SiteD pqAtomicOps pqAuthPrimIface) : Prop :=
  ∀ z : SyncInTy.denote, ValFitsW w sEnc SyncInTy z →
    SatW w M N0 ((nNext, (bMaxM, (b32, (b32, b32)))),
      ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) z →
    CompOkAt pqAuthPrimIface w A Q W (syncBodyC (I := pqAuthPrimIface) F.K_cap) (.cons z .nil)
      (fun rb => SatW w M N0 (roBothAvlShpW nNext) rb) (45307800 + 44548000 * bits F.K_cap)

/-! ## §1. CPA Shapes, Fuel Patterns, & Fast Static Certificates -/

private def tsSend : List FuelTag := List.replicate 16 o1 ++ [r1, r1]
private def tsRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 9 else 8) o1 ++ [r1, r1] ++ List.replicate 6 o1
private def tsFin : List FuelTag :=
  List.replicate 4 o1 ++ List.replicate 5 o4 ++ List.replicate 7 o1

private def cpaIasShpH : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (b32, (bMaxM, (bMaxM, ((.any, bMaxM), (b32, (bMaxM, (b1568, (b32, ((.any, b32),
    (bC 8192, (bC 126000, (bC 1080000, (bC 0, (drKeyShpW,
      (b32, (b32, (b32, (b32, msgKeysShpH)))))))))))))))))))

private def cpaHybShpH (nL : NatB) : RShp (embedTy authHybridStateTy) :=
  (authStShpH nL, ((nL, initKemRecShpW), ((nL, recvKemRecShpW), (nL, cpaIasShpH))))

private def cpaM5StShpH (nL : NatB) : RShp authM5AtomicTy :=
  (cpaHybShpH nL, ((nL, ((sidShp, b32), (b32, b32))), (nL, ((sidShp, b32), msgKeysShpH))))

private def cpaIdealShpH (nL : NatB) : RShp shA := (nL, (cpaIasShpH, p8PeerShpH))
private def cpaMetaShp (nL : NatB) : RShp (embedTy m5CpaMetaTy) := (nL, (nL, BoolAbs.top))

private abbrev m5StShp (isH : Bool) (nL : NatB) : RShp authM5AtomicTy :=
  if isH then cpaM5StShpH nL else m5StShpW nL
private abbrev idealShp (isH : Bool) (nL : NatB) : RShp shA :=
  if isH then cpaIdealShpH nL else idealShpW nL
private abbrev cpaSt (isH : Bool) (nL : NatB) : RShp m5CpaShadowStHTy :=
  (((m5StShp isH nL, roBothAvlShpW nL), cpaMetaShp nL), idealShp isH nL)
private def prepSendShp (isH : Bool) (nL : NatB) : RShp (embedTy preparedM5SendTy) :=
  let pr := if isH then prinShpH else prinShpW
  let mid := if isH then (b32, (b32, (b32, (b1568, (b32, (b32, b32))))))
    else (b32, (bW, (bMaxM, (bMaxM, (b32, (bW, b32))))))
  (sidShp, (pr, ((.any, (n0N, pr)),
    ((BoolAbs.top, (BoolAbs.top, (BoolAbs.top, (BoolAbs.top, BoolAbs.top)))),
      (bundleShp bMaxM, ((linOfM, linOfM),
        (mid, (drKeyShpW, ((b32, b32), (linOfM,
          ((nL, (bMaxM, drKeyShpW)), (nL, ((bMaxM, bMaxM), (b32, b32))))))))))))))
private def cpaPayShp (isH : Bool) (nL : NatB) : RShp m5CpaPayloadAtomTy :=
  if isH then (prepSendShp true nL, (b32, (b32, ((.any, b32), (bC 8192, bC 126000)))))
  else (prepSendShp false nL, (bW, (bW, ((.any, b93), (b93, bC 1080000)))))
private def cpaChOutShp (isH : Bool) : RShp m5CpaChOutAtomTy :=
  (if isH then bC 126000 else bC 1080000, (linOfM, linOfM))
private def sendShM : RShp authSendQAtomicTy :=
  (NatB.ofN, (NatB.ofN, (bundleShp bMaxM, (linOfM, linOfM))))
private def cpaResShp (isH : Bool) (S : Setup) : RShp (embedTy m5CpaResLegHTy) :=
  (((if isH then respSendOutH S else respOnOutW, m5StShp isH nNext), cpaMetaShp nNext),
    idealShp isH nNext)
private def cpaPreOutShp (isH : Bool) (S : Setup) : RShp (embedTy m5CpaPreLegHTy) :=
  (SumTag.any, cpaResShp isH S, (cpaChOutShp isH, cpaPayShp isH nNext))
private abbrev roInTy (isRoot : Bool) : AtT := if isRoot then .prod (PB 32) (PB 32) else PB 192
private abbrev roInShp (isRoot : Bool) : RShp (roInTy isRoot) :=
  match isRoot with
  | false => bMaxM
  | true => (bMaxM, bMaxM)
private abbrev cpaRoArm (isRoot : Bool) {Γ : List AtT} (cap : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface (roInTy isRoot :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy) :=
  match isRoot with
  | false => cpaM5RoArmC cap
  | true => cpaM5RoRootArmC cap

private theorem cpaSt_props (isH : Bool) :
    RShp.capsOk _ (cpaSt isH n0N) = true ∧
    RShp.noM _ (cpaSt isH n0N) = true ∧
    RShp.leShift 1560 _ (cpaSt isH nNext) (cpaSt isH n0N) = true ∧
    RShp.noM _ (cpaMetaShp n0N) = true ∧
    RShp.le _ (cpaMetaShp n0N) (cpaMetaShp nNext) = true ∧
    RShp.noM _ (idealShp isH n0N) = true ∧
    RShp.le _ (idealShp isH n0N) (idealShp isH nNext) = true ∧
    RShp.noM _ (roBothAvlShpW n0N) = true ∧
    RShp.le _ (roBothAvlShpW n0N) (roBothAvlShpW nNext) = true ∧
    RShp.le _ (m5StShp isH n0N) (m5StShp isH nNext) = true := by
  cases isH
  all_goals
    exact ⟨by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl⟩

private theorem cpaPay_props (isH : Bool) :
    RShp.capsOk _ (cpaPayShp isH n0N) = true ∧
    RShp.leShift 1560 _ (cpaPayShp isH nNext) (cpaPayShp isH n0N) = true := by
  cases isH
  all_goals exact ⟨by krfl, by krfl⟩

private theorem cpaSt_step {isH : Bool} {w M : ℕ} {b : QueryBudget} {k : ℕ}
    {u : m5CpaShadowStHTy.denote} (h : SatW w M (authN0 b k) (cpaSt isH nNext) u) :
    SatW w 0 (authN0 b (k + 1)) (cpaSt isH n0N) u :=
  sat_rshp_step (cpaSt_props isH).2.2.1 (cpaSt_props isH).2.1 (authN0_succ b k).le h

private theorem cpaSt_step_keepMst {isH : Bool} {w M : ℕ} {b : QueryBudget} {k : ℕ}
    {mst' : authM5AtomicTy.denote} {s : m5CpaShadowStHTy.denote}
    (hm : SatW w M (authN0 b k) (m5StShp isH nNext) mst')
    (hs : SatW w M (authN0 b k) (cpaSt isH n0N) s) :
    SatW w 0 (authN0 b (k + 1)) (cpaSt isH n0N) (((mst', s.1.1.2), s.1.2), s.2) :=
  cpaSt_step ⟨⟨⟨hm,
      sat_rshp_to_next_noM (cpaSt_props isH).2.2.2.2.2.2.2.1 (cpaSt_props isH).2.2.2.2.2.2.2.2.1 hs.1.1.2⟩,
    sat_rshp_to_next_noM (cpaSt_props isH).2.2.2.1 (cpaSt_props isH).2.2.2.2.1 hs.1.2⟩,
    sat_rshp_to_next_noM (cpaSt_props isH).2.2.2.2.2.1 (cpaSt_props isH).2.2.2.2.2.2.1 hs.2⟩

private theorem cpaSt_step_keepRo {isH : Bool} {w M : ℕ} {b : QueryBudget} {k : ℕ}
    {mst' : authM5AtomicTy.denote} {ro : roBothAvlTy.denote}
    {meta' : (embedTy m5CpaMetaTy).denote} {sh' : shA.denote}
    (hm : SatW w M (authN0 b k) (m5StShp isH nNext) mst')
    (hro : SatW w M (authN0 b k) (roBothAvlShpW n0N) ro)
    (hmeta : SatW w M (authN0 b k) (cpaMetaShp nNext) meta')
    (hsh : SatW w M (authN0 b k) (idealShp isH nNext) sh') :
    SatW w 0 (authN0 b (k + 1)) (cpaSt isH n0N) (((mst', ro), meta'), sh') :=
  cpaSt_step ⟨⟨⟨hm,
      sat_rshp_to_next_noM (cpaSt_props isH).2.2.2.2.2.2.2.1 (cpaSt_props isH).2.2.2.2.2.2.2.2.1 hro⟩,
    hmeta⟩, hsh⟩

private theorem cpaSt_step_keepSh {isH : Bool} {w M : ℕ} {b : QueryBudget} {k : ℕ}
    {st1 : m5CpaShadowStTy.denote} {sh : shA.denote}
    (h1 : SatW w M (authN0 b k) ((m5StShp isH nNext, roBothAvlShpW nNext), cpaMetaShp nNext) st1)
    (hsh : SatW w M (authN0 b k) (idealShp isH n0N) sh) :
    SatW w 0 (authN0 b (k + 1)) (cpaSt isH n0N) (st1, sh) :=
  cpaSt_step ⟨h1,
    sat_rshp_to_next_noM (cpaSt_props isH).2.2.2.2.2.1 (cpaSt_props isH).2.2.2.2.2.2.1 hsh⟩

private theorem cpaIasShpH_le_iasShpH : RShp.le _ cpaIasShpH iasShpH = true := by krfl

private theorem sat_m5Hyb_mapIas {w M N0 : ℕ} {tA tB tC tIas tM : AtT}
    {aA : RShp tA} {aB : RShp tB} {aC : RShp tC} {nL : NatB}
    {aIas1 aIas2 : RShp tIas} {aM : RShp tM}
    {x : (_root_.ReductionDsl.Ty.prod (.prod tA (.prod tB (.prod tC (.list tIas)))) tM).denote}
    (h : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ ((aA, (aB, (aC, (nL, aIas1)))), aM)) x)
    (f : ∀ y, AbsVal.Sat pqBaseAbs w tIas (RShp.toAbsVal M 0 N0 tIas aIas1) y →
      AbsVal.Sat pqBaseAbs w tIas (RShp.toAbsVal M 0 N0 tIas aIas2) y) :
    AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ ((aA, (aB, (aC, (nL, aIas2)))), aM)) x :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, ⟨h.1.2.2.2.1, fun y hy => f y (h.1.2.2.2.2 y hy)⟩⟩, h.2⟩

private theorem sat_r4_map {w M N0 : ℕ} {t1 t2 t3 t4 : AtT}
    {a1 : RShp t1} {a2 : RShp t2} {a3 : RShp t3} {a4a a4b : RShp t4}
    {x : (_root_.ReductionDsl.Ty.prod t1 (.prod t2 (.prod t3 t4))).denote}
    (h : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (a1, (a2, (a3, a4a)))) x)
    (f : ∀ y, AbsVal.Sat pqBaseAbs w t4 (RShp.toAbsVal M 0 N0 t4 a4a) y →
      AbsVal.Sat pqBaseAbs w t4 (RShp.toAbsVal M 0 N0 t4 a4b) y) :
    AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (a1, (a2, (a3, a4b)))) x :=
  ⟨h.1, h.2.1, h.2.2.1, f _ h.2.2.2⟩

private theorem sat_r4_tail {w M N0 : ℕ} {t1 t2 t3 t4 : AtT}
    {a1 : RShp t1} {a2 : RShp t2} {a3 : RShp t3} {a4 : RShp t4}
    {x : (_root_.ReductionDsl.Ty.prod t1 (.prod t2 (.prod t3 t4))).denote}
    (h : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (a1, (a2, (a3, a4)))) x) :
    AbsVal.Sat pqBaseAbs w t4 (RShp.toAbsVal M 0 N0 t4 a4) x.2.2.2 :=
  h.2.2.2

private theorem cpaM5StH_to_m5StH0 {w N0 : ℕ} {nL : NatB} {mst : authM5AtomicTy.denote}
    (h : SatW w 0 N0 (cpaM5StShpH nL) mst) :
    SatW w 0 N0 (m5StShpH nL) mst :=
  sat_m5Hyb_mapIas h fun _ h0 =>
    sat_r4_map h0 fun _ h1 => sat_r4_map h1 fun _ h2 => sat_r4_map h2 fun _ h3 =>
      sat_r4_map h3 fun _ h4 => ⟨h4.1, h4.2.1, h4.2.2⟩

private theorem m5StH0_to_cpaM5StH {w N0 : ℕ} {nL : NatB} {mst : authM5AtomicTy.denote}
    (h : SatW w 0 N0 (m5StShpH nL) mst) :
    SatW w 0 N0 (cpaM5StShpH nL) mst :=
  sat_m5Hyb_mapIas h fun _ h0 =>
    sat_r4_map h0 fun _ h1 => sat_r4_map h1 fun _ h2 => sat_r4_map h2 fun _ h3 =>
      sat_r4_map h3 fun _ h4 => ⟨h4.1, h4.2.1, h4.2.2⟩

private theorem sat_cpaMeta_incSend {w N0 : ℕ} {m : (embedTy m5CpaMetaTy).denote}
    (h : SatW w 0 N0 (cpaMetaShp n0N) m) :
    SatW w 0 N0 (cpaMetaShp nNext)
      (m.1, m.2.1 + 1, m.2.2) :=
  ⟨Nat.le_trans (show m.1 ≤ 0 + 0 * 0 + 1 * N0 from h.1) (Nat.add_le_add_right (Nat.zero_le _) _),
   Nat.le_trans (Nat.add_le_add_right (show m.2.1 ≤ 0 + 0 * 0 + 1 * N0 from h.2.1) 1)
     (show 0 + 0 * 0 + 1 * N0 + 1 ≤ 1560 + 0 * 0 + 1 * N0 by omega),
   trivial⟩

private abbrev cpaBaseC {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod authM5StateTy arg)] (embedTy RSM5) :=
  rawPrimLift1 (a := .prod authM5StateTy arg)
    (hsLetV (.fst (.var .zero)) fun mst =>
     hsLetV (.snd (.var (.succ .zero))) fun x =>
     step mst x)

private abbrev cpaInitTailC :
    Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod .unit (.prod authM5StateTy m5CpaMetaTy)), .unit]
      (.prod .unit m5CpaShadowStTy) :=
  .ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) emptyRoBothAvlE) (.snd (.snd .v0))))

private def patSend : List CapPat :=
  [.tag o1, .tag o1, .minOnNdh, .minOnNdh, .tag o1, .minOnNdh, .tag o1, .minOnNdh, .tag o1,
   .minOnNdh, .minOnNdh, .tag o1, .tag o1, .minOnNdh, .minOnNdh, .minOnNdh, .tag r1, .tag r1]
private def patRecv (opk : Bool) : List CapPat :=
  [.tag o1, .minOnNdh] ++ List.replicate (if opk then 5 else 4) (.tag o1) ++
    [.minOnNdh, .minOnNdh, .tag r1, .tag r1, .tag o1, .tag o1, .minOnNdh, .minOnNdh, .minOnNdh, .minOnNdh]
private def patFin : List CapPat :=
  [.minOnNdh, .minOnNdh, .minOnNdh, .minOnNdh, .minOnNdh4, .minOnNdh4, .minOnNdh4, .minOnNdh4,
   .minOnNdh4, .tag o1, .tag o1, .tag o1, .tag o1, .tag o1, .tag o1, .tag o1]

private theorem lits_mapPrim {N0 : ℕ} (hN : 4096 ≤ N0) {a b : PT}
    (c : Comp pqxdhOps pqPrimIface [a] b)
    (h : compLitsLeBPqFast pqPrimIface (psampLitsLeBFast 4096) 4096 c = true) :
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 c) :=
  compNatLitsOk_prim_of_leBI hN (rawPrimLift1 c)
    ((compLitsLeBI_mapPrim 4096 c).trans
      ((compLitsLeBPq_eq_fast pqPrimIface (psampLitsLeB_eq_fast 4096) 4096 c).trans h))

private theorem capsOk_mapPrim_pat {S : Setup} {F : AuthKindFuels} {a b : PT}
    (c : Comp pqxdhOps pqPrimIface [a] b) {ps : List CapPat} {ts : List FuelTag}
    (hk : compLoopCapsPqAcc pqPrimIface c [] = ps.map (CapPat.eval S F))
    (ht : ts = ps.map CapPat.toTag) :
    CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 c)) ts :=
  capsOk_of_patEq
    ((compLoopCaps_mapPrim c).trans ((compLoopCapsPq_eq_acc pqPrimIface c).trans hk)) ht

private theorem capsOk_mapPrim_raw {F : AuthKindFuels} {a b : PT}
    (c : Comp pqxdhOps pqPrimIface [a] b) (ts : List FuelTag)
    (hk : compLoopCapsPqAcc pqPrimIface c [] = ts.map (fuelTagRaw F)) :
    CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 c)) ts :=
  capsOk_of_rawEq
    ((compLoopCaps_mapPrim c).trans ((compLoopCapsPq_eq_acc pqPrimIface c).trans hk))

private theorem lits_cpaInitLeg {S : Setup} {qTot N0 : ℕ}
    (hq : min qTot S.N_send_tot ≤ N0) (hN : 4096 ≤ N0) :
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 (m5CpaInitLegC S qTot)) := by
  dsimp only [rawPrimLift1, m5CpaInitLegC, mapComp, CompNatLitsOk, AuthAtomicSmpOk]
  exact ⟨⟨hq, trivial⟩, compNatLitsOk_of_leBI _ rfl hN _
    ((compLitsLeBI_mapPrim 4096 _).trans
      ((compLitsLeBPq_eq_fast pqPrimIface (psampLitsLeB_eq_fast 4096) 4096 _).trans (by krfl)))⟩

private theorem lits_cpaInitTail : compLitsLeBI pqAuthPrimIface rfl 4096 cpaInitTailC = true := by
  krfl

private theorem cpa_init_noQ (S : Setup) (b : QueryBudget) :
    compQPred (fun _ => false) (cpaM5KindInitHC S b) = true := by krfl

private theorem cpa_cd_noQ :
    compQPred (fun _ => false) cpaM5KindChDoneHC = true := by krfl

private theorem syncBody_noQ (cap : ℕ) :
    compQPred (fun _ => false) (syncBodyC (I := pqAuthPrimIface) cap) = true := by krfl

private theorem cpa_ro_noQ (isRoot : Bool) {Γ : List AtT} (cap : ℕ) :
    compQPred (fun _ => false) (shadowArmC (sh := shA) (cpaRoArm isRoot (Γ := Γ) cap)) = true := by
  cases isRoot
  all_goals exact (compQPred_eq_fast pqAuthPrimIface (fun _ => rfl) _).trans (by krfl)

private theorem cpa_ro_wrap_noQ (isRoot : Bool) {Γ : List AtT} (cap : ℕ) :
    compQPred (fun _ => false)
      (cpaM5WrapInlH (shadowArmC (sh := shA) (cpaRoArm isRoot (Γ := Γ) cap))) = true := by
  simp only [cpaM5WrapInlH, compQPred, Bool.and_true]
  exact cpa_ro_noQ isRoot cap

private theorem mem_gsupp_wireEval_ret {Γ t} {A : AnsPred pqAuthPrimIface}
    {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (.ret e) ρ)) : v = e.eval ρ :=
  mem_gsupp_pure hv

local macro "cpa_eval " t:term : tactic =>
  `(tactic|
    (have h := $t
     dsimp only [cpaBaseC]
     generalize evalCompR _ _ _ _ _ _ = r at h ⊢
     rcases r with _ | ⟨_, _, _ | _⟩
     all_goals exact h))

-- Keep abstract-interpreter / static-check evaluators opaque for the rest of the file so
-- unification never unfolds `evalCompR` / `compLoopCaps` on large compiled terms.
attribute [local irreducible] compLitsLeBI compLoopCaps evalCompR

private theorem cpa_short_ok {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    (hCert : checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqAuthPrimIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, CompOkAt pqAuthPrimIface w pqPrimShortRawAns AuthPTagDomQ
      ⟨(pqAuthEMF w).opX, fun _ _ => 6, fun _ _ => 0⟩ c ρ (fun _ => True) cap :=
  compOkAt_of_checkShort pqAuthPrimIface rfl hCtx (pqPrimHooksShort_sound hM)
    hCert hCaps hSm hLits ρ hF hρ

private theorem cpa_base_static (F : AuthKindFuels) {N0 : ℕ} (hN : 4096 ≤ N0) :
    (CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC fun mst u => m5InitPrin1KeyB false F.K_on mst u)) [o1] ∧
     CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0)
       (cpaBaseC fun mst u => m5InitPrin1KeyB false F.K_on mst u)) ∧
    (CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC fun mst u => m5CorruptB false F.K_on mst u)) [o1, o1] ∧
     CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0)
       (cpaBaseC fun mst u => m5CorruptB false F.K_on mst u) ∧
     checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true [o1, o1]
       (.cons (m5StShpW n0N, NatB.ofN) .nil)
       (cpaBaseC fun mst u => m5CorruptB false F.K_on mst u)) = true) ∧
    (CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC fun mst x => m5GenSpkB false F.K_on mst x)) [o1, o1] ∧
     CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0)
       (cpaBaseC fun mst x => m5GenSpkB false F.K_on mst x)) ∧
    (CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC fun mst x => m5GenOpkB false F.K_on mst x)) [o1] ∧
     CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0)
       (cpaBaseC fun mst x => m5GenOpkB false F.K_on mst x)) ∧
    (CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC fun mst sk => m5RegisterB false mst sk)) [] ∧
     CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0)
       (cpaBaseC fun mst sk => m5RegisterB false mst sk)) :=
  ⟨⟨capsOk_mapPrim_raw _ [o1] (by krfl), lits_mapPrim hN _ (by krfl)⟩,
   ⟨capsOk_mapPrim_raw _ [o1, o1] (by krfl), lits_mapPrim hN _ (by krfl),
    checkShort_mapPrim_short (a := .prod authM5StateTy .nat) (b := RSM5) _ [o1, o1] _ (by krfl)⟩,
   ⟨capsOk_mapPrim_raw _ [o1, o1] (by krfl), lits_mapPrim hN _ (by krfl)⟩,
   ⟨capsOk_mapPrim_raw _ [o1] (by krfl), lits_mapPrim hN _ (by krfl)⟩,
   ⟨capsOk_mapPrim_raw _ [] (by krfl), lits_mapPrim hN _ (by krfl)⟩⟩

private abbrev CpaSendPreDomP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkWpM (cpaPreOutShp false S) 3860000000 500 140000000 230000 0
    (evalCompR pqAuthPrimIface pqPrimHooksDom true tsSend
      (.cons ((((m5StShpW n0N, cpaMetaShp n0N), sendShM), idealShpW n0N)) .nil)
      (rawPrimLift1 (m5CpaSendPreClosedHC S F.K_on F.K_ro opk))) = true
private abbrev CpaSendPreShortP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true tsSend
    (.cons ((((m5StShpW n0N, cpaMetaShp n0N), sendShM), idealShpW n0N)) .nil)
    (rawPrimLift1 (m5CpaSendPreClosedHC S F.K_on F.K_ro opk))) = true
private abbrev CpaSendPreHonP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkHon1 (cpaPreOutShp true S) (evalCompR pqAuthPrimIface pqPrimHooksHonest true tsSend
    (.cons ((((cpaM5StShpH n0N, cpaMetaShp n0N), sendShH), cpaIdealShpH n0N)) .nil)
    (rawPrimLift1 (m5CpaSendPreClosedHC S F.K_on F.K_ro opk))) = true
private abbrev CpaSendPostDomP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkWp1 (cpaResShp false S) 3910000000 140000000 230000 0
    (evalCompR pqAuthPrimIface pqPrimHooksDom true tsSend
      (.cons ((((m5StShpW n0N, cpaMetaShp n0N), sendShW), idealShpW n0N)) .nil)
      (rawPrimLift1 (m5CpaSendPostClosedHC S F.K_on F.K_ro opk))) = true
private abbrev CpaSendPostShortP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true tsSend
    (.cons ((((m5StShpW n0N, cpaMetaShp n0N), sendShW), idealShpW n0N)) .nil)
    (rawPrimLift1 (m5CpaSendPostClosedHC S F.K_on F.K_ro opk))) = true
private abbrev CpaSendPostHonP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkHon1 (cpaResShp true S) (evalCompR pqAuthPrimIface pqPrimHooksHonest true tsSend
    (.cons ((((cpaM5StShpH n0N, cpaMetaShp n0N), sendShH), cpaIdealShpH n0N)) .nil)
    (rawPrimLift1 (m5CpaSendPostClosedHC S F.K_on F.K_ro opk))) = true

private theorem cpa_send_pre_dom_f (S : Setup) (F : AuthKindFuels) : CpaSendPreDomP S F false :=
  checkWpM_mapPrim_dom (m5CpaSendPreClosedHC S F.K_on F.K_ro false) tsSend _ _ _ _ _ _ _ (by krfl)
private theorem cpa_send_pre_dom_t (S : Setup) (F : AuthKindFuels) : CpaSendPreDomP S F true :=
  checkWpM_mapPrim_dom (m5CpaSendPreClosedHC S F.K_on F.K_ro true) tsSend _ _ _ _ _ _ _ (by krfl)
private theorem cpa_send_pre_short (S : Setup) (F : AuthKindFuels) (opk : Bool) : CpaSendPreShortP S F opk := by
  refine checkShort_mapPrim_short (m5CpaSendPreClosedHC S F.K_on F.K_ro opk) tsSend _ ?_; cases opk <;> krfl
private theorem cpa_send_pre_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) : CpaSendPreHonP S F opk := by
  refine checkHon1_mapPrim_hon (m5CpaSendPreClosedHC S F.K_on F.K_ro opk) tsSend _ _ ?_; cases opk <;> krfl
private theorem cpa_send_post_dom (S : Setup) (F : AuthKindFuels) (opk : Bool) : CpaSendPostDomP S F opk := by
  refine checkWp1_mapPrim_dom (m5CpaSendPostClosedHC S F.K_on F.K_ro opk) tsSend _ _ _ _ _ _ ?_; cases opk <;> krfl
private theorem cpa_send_post_short (S : Setup) (F : AuthKindFuels) (opk : Bool) : CpaSendPostShortP S F opk := by
  refine checkShort_mapPrim_short (m5CpaSendPostClosedHC S F.K_on F.K_ro opk) tsSend _ ?_; cases opk <;> krfl
private theorem cpa_send_post_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) : CpaSendPostHonP S F opk := by
  refine checkHon1_mapPrim_hon (m5CpaSendPostClosedHC S F.K_on F.K_ro opk) tsSend _ _ ?_; cases opk <;> krfl

private theorem cpa_send_certs (S : Setup) (F : AuthKindFuels) (opk : Bool) {N0 : ℕ}
    (hN : 2 ^ 32 ≤ N0) :
    let cPre := m5CpaSendPreClosedHC S F.K_on F.K_ro opk
    let cPost := m5CpaSendPostClosedHC S F.K_on F.K_ro opk
    (CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 cPre)) tsSend ∧
     CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 cPre) ∧
     CpaSendPreDomP S F opk ∧ CpaSendPreShortP S F opk ∧ CpaSendPreHonP S F opk) ∧
    (CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 cPost)) tsSend ∧
     CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 cPost) ∧
     CpaSendPostDomP S F opk ∧ CpaSendPostShortP S F opk ∧ CpaSendPostHonP S F opk) := by
  intro cPre cPost
  refine ⟨⟨capsOk_mapPrim_pat (S := S) cPre (ps := patSend) ?_ rfl, lits_mapPrim (by omega) cPre ?_,
      match opk with | false => cpa_send_pre_dom_f S F | true => cpa_send_pre_dom_t S F,
      cpa_send_pre_short S F opk, cpa_send_pre_hon S F opk⟩,
    ⟨capsOk_mapPrim_pat (S := S) cPost (ps := patSend) ?_ rfl, lits_mapPrim (by omega) cPost ?_,
      cpa_send_post_dom S F opk, cpa_send_post_short S F opk, cpa_send_post_hon S F opk⟩⟩
  all_goals cases opk <;> krfl

private abbrev CpaRecvDomP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkWp1 (t := embedTy RSM5) (respOnOutW, m5StShpW nNext) 2600000000 900000000 200000 0
    (evalCompR pqAuthPrimIface pqPrimHooksDom true (tsRecv opk)
      (.cons (((m5StShpW n0N, recvShW), idealShpW n0N)) .nil)
      (rawPrimLift1 (m5CpaRecvClosedHC S F.K_on F.K_ro opk))) = true
private def cpaRecvShLen32 : RShp authRecvQAtomicTy :=
  (NatB.ofN, (NatB.ofN, (NatB.ofN,
    ((b32, (b32, ((), ((.any, ()), ((), bMaxM))))), (b32, (bMaxM, bMaxM))))))

private abbrev CpaRecvShort32P (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true (tsRecv opk)
    (.cons (((m5StShpW n0N, cpaRecvShLen32), idealShpW n0N)) .nil)
    (rawPrimLift1 (m5CpaRecvClosedHC S F.K_on F.K_ro opk))) = true
private abbrev CpaRecvHonP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkHon1 (t := embedTy RSM5) (respRecvOutH S, cpaM5StShpH nNext)
    (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsRecv opk)
      (.cons (((cpaM5StShpH n0N, recvShH), cpaIdealShpH n0N)) .nil)
      (rawPrimLift1 (m5CpaRecvClosedHC S F.K_on F.K_ro opk))) = true
private abbrev CpaRecvHonShortP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkHon1 (t := embedTy RSM5) (respRecvShortKemOutH S, cpaM5StShpH nNext)
    (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsRecv opk)
      (.cons (((cpaM5StShpH n0N, recvShShortH), cpaIdealShpH n0N)) .nil)
      (rawPrimLift1 (m5CpaRecvClosedHC S F.K_on F.K_ro opk))) = true

private theorem cpa_recv_dom_f (S : Setup) (F : AuthKindFuels) : CpaRecvDomP S F false :=
  checkWp1_mapPrim_dom (m5CpaRecvClosedHC S F.K_on F.K_ro false) _ _ _ _ _ _ _ (by krfl)
private theorem cpa_recv_dom_t (S : Setup) (F : AuthKindFuels) : CpaRecvDomP S F true :=
  checkWp1_mapPrim_dom (m5CpaRecvClosedHC S F.K_on F.K_ro true) _ _ _ _ _ _ _ (by krfl)
private theorem cpa_recv_short32_f (S : Setup) (F : AuthKindFuels) : CpaRecvShort32P S F false :=
  checkShort_mapPrim_short (m5CpaRecvClosedHC S F.K_on F.K_ro false) _ _ (by krfl)
private theorem cpa_recv_short32_t (S : Setup) (F : AuthKindFuels) : CpaRecvShort32P S F true :=
  checkShort_mapPrim_short (m5CpaRecvClosedHC S F.K_on F.K_ro true) _ _ (by krfl)
private theorem cpa_recv_hon_f (S : Setup) (F : AuthKindFuels) : CpaRecvHonP S F false :=
  checkHon1_mapPrim_hon (m5CpaRecvClosedHC S F.K_on F.K_ro false) _ _ _ (by krfl)
private theorem cpa_recv_hon_t (S : Setup) (F : AuthKindFuels) : CpaRecvHonP S F true :=
  checkHon1_mapPrim_hon (m5CpaRecvClosedHC S F.K_on F.K_ro true) _ _ _ (by krfl)
private theorem cpa_recv_honShort (S : Setup) (F : AuthKindFuels) (opk : Bool) : CpaRecvHonShortP S F opk := by
  refine checkHon1_mapPrim_hon (m5CpaRecvClosedHC S F.K_on F.K_ro opk) _ _ _ ?_; cases opk <;> krfl

private theorem cpa_recv_certs (S : Setup) (F : AuthKindFuels) (opk : Bool) {N0 : ℕ}
    (hN : 2 ^ 32 ≤ N0) :
    let c := m5CpaRecvClosedHC S F.K_on F.K_ro opk
    CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 c)) (tsRecv opk) ∧
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 c) ∧
    TagsSmall N0 (tsRecv opk) ∧ CpaRecvDomP S F opk ∧
    CpaRecvShort32P S F opk ∧
    CpaRecvHonP S F opk ∧ CpaRecvHonShortP S F opk := by
  intro c
  refine ⟨capsOk_mapPrim_pat (S := S) c (ps := patRecv opk) ?_ ?_,
    lits_mapPrim (by omega) c ?_, tagsSmall_of_smallB (by omega) _ ?_,
    match opk with | false => cpa_recv_dom_f S F | true => cpa_recv_dom_t S F,
    match opk with | false => cpa_recv_short32_f S F | true => cpa_recv_short32_t S F,
    match opk with | false => cpa_recv_hon_f S F | true => cpa_recv_hon_t S F,
    cpa_recv_honShort S F opk⟩
  all_goals cases opk <;> krfl

private abbrev CpaRoCertP (S : Setup) (F : AuthKindFuels) (isRoot : Bool) (N0 : ℕ) : Prop :=
  let roA := cpaRoArm isRoot (Γ := [authQueryAtomicTy]) F.K_cap
  CapsOk F (compLoopCaps pqAuthPrimIface roA) [cK, cK] ∧
  CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) roA ∧
  checkWp2 respOffOutW ((m5StShpW nNext, roBothAvlShpW nNext), cpaMetaShp nNext) 600000 0 0 15000000
    (evalCompR pqAuthPrimIface pqPrimHooksDom true [cK, cK]
      (.cons (roInShp isRoot) (.cons ((m5StShpW n0N, roBothAvlShpW n0N), cpaMetaShp n0N)
        (.cons (authQueryOffShpC S) .nil))) roA) = true ∧
  checkHon2 (respBaseOutH S) ((cpaM5StShpH nNext, roBothAvlShpW nNext), cpaMetaShp nNext)
    (evalCompR pqAuthPrimIface pqPrimHooksHonest true [cK, cK]
      (.cons (roInShp isRoot) (.cons ((cpaM5StShpH n0N, roBothAvlShpW n0N), cpaMetaShp n0N)
        (.cons (authQueryOffShpC S) .nil))) roA) = true

private theorem cpa_ro_cert_f (S : Setup) (F : AuthKindFuels) {N0 : ℕ} (hN : 2 ^ 32 ≤ N0) :
    CpaRoCertP S F false N0 :=
  ⟨capsOk_of_rawEq ((compLoopCaps_eq_acc pqAuthPrimIface _).trans (by krfl)),
   compNatLitsOk_prim_of_leBI (by omega) _ ((compLitsLeBI_eq_fast pqAuthPrimIface rfl 4096 _).trans (by krfl)),
   checkWp2_at_of_fast pqAuthPrimIface pqPrimHooksDom authAtomicSmpEval (fun _ _ => rfl) (cpaRoArm false F.K_cap) [cK, cK] _ _ _ 600000 0 0 15000000 (by krfl),
   checkHon2_at_of_fast pqAuthPrimIface pqPrimHooksHonest authAtomicSmpEval (fun _ _ => rfl) (cpaRoArm false F.K_cap) [cK, cK] _ _ _ (by krfl)⟩
private theorem cpa_ro_cert_t (S : Setup) (F : AuthKindFuels) {N0 : ℕ} (hN : 2 ^ 32 ≤ N0) :
    CpaRoCertP S F true N0 :=
  ⟨capsOk_of_rawEq ((compLoopCaps_eq_acc pqAuthPrimIface _).trans (by krfl)),
   compNatLitsOk_prim_of_leBI (by omega) _ ((compLitsLeBI_eq_fast pqAuthPrimIface rfl 4096 _).trans (by krfl)),
   checkWp2_at_of_fast pqAuthPrimIface pqPrimHooksDom authAtomicSmpEval (fun _ _ => rfl) (cpaRoArm true F.K_cap) [cK, cK] _ _ _ 600000 0 0 15000000 (by krfl),
   checkHon2_at_of_fast pqAuthPrimIface pqPrimHooksHonest authAtomicSmpEval (fun _ _ => rfl) (cpaRoArm true F.K_cap) [cK, cK] _ _ _ (by krfl)⟩
private theorem cpa_ro_cert (S : Setup) (F : AuthKindFuels) (isRoot : Bool) {N0 : ℕ}
    (hN : 2 ^ 32 ≤ N0) : CpaRoCertP S F isRoot N0 :=
  match isRoot with | false => cpa_ro_cert_f S F hN | true => cpa_ro_cert_t S F hN

private theorem syncBody_eval_fast (cap : ℕ) (qry) :
    checkWp1A (roBothAvlShpW nNext) 759800 0 0 22274000
      (evalAtCompFast pqAuthPrimIface authAtomicSmpEval qry true (syncBodyC (I := pqAuthPrimIface) cap) tsSync
        (fAtEnvOfREnv (.cons (((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N))) .nil))) = true := by krfl

private theorem syncBody_certs (F : AuthKindFuels) {N0 : ℕ} (hN : 2 ^ 32 ≤ N0) :
    let si : RShp SyncInTy :=
      ((nNext, (bMaxM, (b32, (b32, b32)))), ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N))
    CapsOk F (compLoopCaps pqAuthPrimIface (syncBodyC (I := pqAuthPrimIface) F.K_cap)) tsSync ∧
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (syncBodyC (I := pqAuthPrimIface) F.K_cap) ∧
    TagsSmall N0 tsSync ∧
    checkWp1 (roBothAvlShpW nNext) 759800 0 0 22274000
      (evalCompR pqAuthPrimIface pqPrimHooksDom true tsSync (.cons si .nil)
        (syncBodyC (I := pqAuthPrimIface) F.K_cap)) = true ∧
    checkWp1 (roBothAvlShpW nNext) 759800 0 0 22274000
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true tsSync (.cons si .nil)
        (syncBodyC (I := pqAuthPrimIface) F.K_cap)) = true :=
  let sb := syncBodyC (I := pqAuthPrimIface) F.K_cap
  ⟨capsOk_of_rawEq ((compLoopCaps_eq_acc pqAuthPrimIface sb).trans (by krfl)),
   compNatLitsOk_prim_of_leBI (by omega) sb
     ((compLitsLeBI_eq_fast pqAuthPrimIface rfl 4096 sb).trans (by krfl)),
   tagsSmall_of_smallB (by omega) tsSync rfl,
   checkWp1_at_of_fast pqAuthPrimIface pqPrimHooksDom authAtomicSmpEval (fun _ _ => rfl)
     sb tsSync _ (roBothAvlShpW nNext) 759800 0 0 22274000 (syncBody_eval_fast F.K_cap _),
   checkWp1_at_of_fast pqAuthPrimIface pqPrimHooksHonest authAtomicSmpEval (fun _ _ => rfl)
     sb tsSync _ (roBothAvlShpW nNext) 759800 0 0 22274000 (syncBody_eval_fast F.K_cap _)⟩

private theorem compQPred_of_queriesIn {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {p : I.Tag → Bool} (h : ∀ g, U g → p g = true)
    {Γ t} (c : Comp pqAtomicOps I Γ t) (hc : QueriesIn U c) : compQPred p c = true := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => exact h g hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQPred, Bool.and_eq_true]
      exact ⟨ih1 hc.1, ih2 hc.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

private theorem authPTagInRangeB_of_prop (g : AuthPTag) (h : AuthPTagInRange tightWidths g) :
    authPTagInRangeB tightWidths g = true := by
  rcases g with g | g
  · cases g
    all_goals
      first
      | exact rfl
      | exact decide_eq_true h
  · cases g
    all_goals
      first
      | exact rfl
      | exact decide_eq_true h

private theorem cpa_inRange_all (S : Setup) (b : QueryBudget) :
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).init = true ∧
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).handlePre = true ∧
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).chDone = true ∧
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).resume = true ∧
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).handlePost = true ∧
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).finish = true := by
  have h := cpaM5H_inRange S b
  exact ⟨compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.init,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.handlePre,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.chDone,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.resume,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.handlePost,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.finish⟩

private theorem cpa_ops_all (S : Setup) (b : QueryBudget) :
    RedOps2 (fun o => pqAuthMFOpB o = true)
      (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b)) :=
  redOps2_of_redOps2B (O := pqAtomicOps) pqAuthMFOpB _ (by
    rw [redOps2B_canonAuthPrimR2_pqAuthMFOpB]
    exact cpaM5H_pqAuthMFOpB S b)

/-! ## §2. Unified Arm/Phase Combinators & Worst-Case / Short / Honest Semantics -/

private theorem syncBody_dom_ok {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 2 ^ 32 ≤ N0) (hM : M ≤ 116508) :
    SyncOk w M N0 F pqPrimRawAns
      (fun g u => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g u ∧ AuthPTagDomSmall g u)
      (pqPrimRawSiteDPlus w) :=
  let ⟨hCaps, hLits, hSm, hEvD, _⟩ := syncBody_certs F hN
  fun z hz hzs => cert_prim_dom1 hCtx hM hEvD hCaps hSm hLits (.cons z .nil) ⟨hz, trivial⟩
    ⟨hzs, trivial⟩ (fun _ h => h) (by
      clear * -
      omega)

private theorem syncBody_hon_ok {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 2 ^ 32 ≤ N0) :
    SyncOk w M N0 F HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w) :=
  let ⟨hCaps, hLits, hSm, _, hEvH⟩ := syncBody_certs F hN
  fun z hz hzs => compOkAt_of_checkWp1 pqAuthPrimIface rfl hCtx pqPrimHooksHonest_sound hEvH hCaps
    hSm hLits (.cons z .nil) ⟨hz, trivial⟩ ⟨hzs, trivial⟩ (fun _ h => h) (by
      clear * -
      omega)

private theorem sat_cpaM5St_ro {isH : Bool} {w M N0 : ℕ} {mst : authM5AtomicTy.denote}
    (h : SatW w M N0 (m5StShp isH nNext) mst) :
    AbsVal.Sat pqBaseAbs w _
      (RShp.toAbsVal M 0 N0 _ (nNext, (bMaxM, (b32, (b32, b32)))))
      mst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    AbsVal.Sat pqBaseAbs w _
      (RShp.toAbsVal M 0 N0 _ (nNext, ((bMaxM, bMaxM), (b32, b32))))
      mst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
  cases isH
  · have ht := (sat_r4_tail (sat_r4_tail (sat_r4_tail (sat_r4_tail h.1.1)))).2.2
    exact ⟨ht.1, ht.2.1⟩
  · have ht := (sat_r4_tail (sat_r4_tail (sat_r4_tail (sat_r4_tail h.1.1)))).2.2
    exact ⟨ht.1, ht.2.1⟩

private theorem sat_prod4_unpack {w M N0 : ℕ} {t1 t2 t3 t4 : AtT}
    {a1 : RShp t1} {a2 : RShp t2} {a3 : RShp t3} {a4 : RShp t4}
    {x : (_root_.ReductionDsl.Ty.prod (.prod (.prod t1 t2) t3) t4).denote}
    (h : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (((a1, a2), a3), a4)) x) :
    AbsVal.Sat pqBaseAbs w t1 (RShp.toAbsVal M 0 N0 t1 a1) x.1.1.1 ∧
    AbsVal.Sat pqBaseAbs w t2 (RShp.toAbsVal M 0 N0 t2 a2) x.1.1.2 ∧
    AbsVal.Sat pqBaseAbs w t3 (RShp.toAbsVal M 0 N0 t3 a3) x.1.2 ∧
    AbsVal.Sat pqBaseAbs w t4 (RShp.toAbsVal M 0 N0 t4 a4) x.2 :=
  ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem compOkAt_syncM5 {isH : Bool} {w M N0 : ℕ} {F : AuthKindFuels}
    {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} (hSync : SyncOk w M N0 F A Q W)
    {Γ : List AtT} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rsmE : Expr pqAtomicOps Γ (embedTy RSM5)) (roE : Expr pqAtomicOps Γ roBothAvlTy)
    (hrsmF : exprFitsW w sEnc rsmE ρ) (hroF : exprFitsW w sEnc roE ρ)
    (hrsmW : exprWork W.f rsmE ρ = 0) (hroW : exprWork W.f roE ρ = 0)
    (hMst : SatW w M N0 (m5StShp isH nNext) (rsmE.eval ρ).2)
    (hroS : SatW w M N0 (roBothAvlShpW n0N) (roE.eval ρ)) :
    CompOkAt pqAuthPrimIface w A Q W (syncM5ShadowRespC F.K_cap rsmE roE) ρ
      (fun p => p.1 = (rsmE.eval ρ).1 ∧ p.2.1 = (rsmE.eval ρ).2 ∧
        SatW w M N0 (roBothAvlShpW nNext) p.2.2) (45307800 + 44548000 * bits F.K_cap) :=
  let ⟨hRo, hRt⟩ := sat_cpaM5St_ro hMst
  compOkAt_syncM5ShadowResp hSync ρ hF rsmE roE hrsmF hroF hrsmW hroW hRo hRt hroS

private theorem compOkAt_syncRet {isH : Bool} {b : QueryBudget} {w M k : ℕ} {F : AuthKindFuels}
    {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {Γ : List AtT}
    {R : authRespAtomicTy.denote → Prop} {metaV : (embedTy m5CpaMetaTy).denote} {shV : shA.denote}
    (hSync : SyncOk w M (authN0 b k) F A Q W) (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rsmE : Expr pqAtomicOps Γ (embedTy RSM5)) (roE : Expr pqAtomicOps Γ roBothAvlTy)
    (hrsmF : exprFitsW w sEnc rsmE ρ) (hroF : exprFitsW w sEnc roE ρ)
    (hrsmW : exprWork W.f rsmE ρ = 0) (hroW : exprWork W.f roE ρ = 0)
    (hR : R (rsmE.eval ρ).1) (hMst : SatW w M (authN0 b k) (m5StShp isH nNext) (rsmE.eval ρ).2)
    (hRo : SatW w M (authN0 b k) (roBothAvlShpW n0N) (roE.eval ρ))
    (hMeta : SatW w M (authN0 b k) (cpaMetaShp nNext) metaV)
    (hSh : SatW w M (authN0 b k) (idealShp isH nNext) shV) :
    CompOkAt pqAuthPrimIface w A Q W (syncM5ShadowRespC F.K_cap rsmE roE) ρ
      (fun p => R p.1 ∧ SatW w 0 (authN0 b (k + 1)) (cpaSt isH n0N) ((p.2, metaV), shV))
      (45307800 + 44548000 * bits F.K_cap) :=
  compOkAt_mono
    (compOkAt_syncM5 (isH := isH) hSync ρ hF rsmE roE hrsmF hroF hrsmW hroW hMst hRo)
    (fun _ hp => ⟨hp.1.symm ▸ hR, cpaSt_step ⟨⟨⟨hp.2.1.symm ▸ hMst, hp.2.2⟩, hMeta⟩, hSh⟩⟩) le_rfl

attribute [local irreducible] syncM5ShadowRespC

private theorem compQFit_liftM5Comp1 {a b : PT} {Γ : List AtT}
    (c : Comp pqxdhOps pqPrimIface [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) {ρ : Env Γ}
    (h : compQFit pqPrimShortRawAns AuthPTagDomQ (rawPrimLift1 c) (.cons (argE.eval ρ) .nil)) :
    compQFit pqPrimShortRawAns AuthPTagDomQ (liftM5Comp1 tlAuthPrim c argE) ρ :=
  ⟨trivial, fun _ hx => by
    cases mem_gsupp_pure hx
    exact compQFit_compRename_eq _ (pullEnv_of_get _ _ _ fun _ v => by
      cases v with
      | zero => rfl
      | succ v' => nomatch v') h⟩

private theorem compOkAt_cpaInit {isH : Bool} {S : Setup} {b : QueryBudget} {w : ℕ}
    {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {w1 w2 : ℕ}
    (hLeg : CompOkAt pqAuthPrimIface w A Q W (rawPrimLift1 (m5CpaInitLegC S b.q_total))
      (.cons (t := .unit) () .nil)
      (fun x => SatW w 0 (authN0 b 0) ((), (m5StShp isH n0N, cpaMetaShp n0N)) x) w1)
    (hTail : ∀ x, ValFitsW w sEnc _ x →
      SatW w 0 (authN0 b 0) ((), (m5StShp isH n0N, cpaMetaShp n0N)) x →
      CompOkAt pqAuthPrimIface w A Q W cpaInitTailC (.cons x (.cons (t := .unit) () .nil))
        (fun u => SatW w 0 (authN0 b 0) ((), ((m5StShp isH n0N, roBothAvlShpW n0N), cpaMetaShp n0N)) u) w2) :
    CompOkAt pqAuthPrimIface w A Q W (aeadCpaM5_1KeyKindProgH S b).init (.cons () .nil)
      (fun u => SatW w 0 (authN0 b 0) (cpaSt isH n0N) u.2) (w1 + w2) := by
  have hF0 : EnvFitsW w sEnc (.cons (t := (.unit : AtT)) () .nil) := ⟨trivial, trivial⟩
  have hInitC : CompOkAt pqAuthPrimIface w A Q W (cpaM5KindInitC S b) (.cons (t := .unit) () .nil)
      (fun u => SatW w 0 (authN0 b 0) ((), ((m5StShp isH n0N, roBothAvlShpW n0N), cpaMetaShp n0N)) u)
      (w1 + w2) := by
    dsimp only [cpaM5KindInitC]
    exact compOkAt_bind hF0
      (compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaInitLegC S b.q_total) .v0 _ hF0 trivial rfl hLeg)
      fun x hfx hx => hTail x hfx hx
  dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC]
  exact compOkAt_mono
    (compOkAt_shadowInitC (cpaM5KindInitC S b) .nil (.cons (t := .unit) () .nil) hF0 hInitC
      (fun _ _ => trivial) (fun _ => rfl))
    (fun _ hu => ⟨hu.1.2, hu.2.symm ▸ ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩) le_rfl

private theorem compOkAt_cpaRes {S : Setup} {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface}
    {s : m5CpaShadowStHTy.denote} {pv : m5CpaPayloadAtomTy.denote} {y : Option Bytes}
    {P0 : (embedTy m5CpaResLegHTy).denote → Prop}
    {Pout : (authRespAtomicTy.prod m5CpaShadowStHTy).denote → Prop} {cap : ℕ}
    (hF0 : EnvFitsW w sEnc (.cons s (.cons pv (.cons (t := .opt (PB authMaxWireLen)) y .nil))))
    (hCore : CompOkAt pqAuthPrimIface w A Q W (rawPrimLift1 m5CpaResumeLegHC)
      (.cons (((s.1.1.1, s.1.2), (pv, y)), s.2) .nil) P0 cap)
    (hRet : ∀ z, P0 z → Pout (z.1.1.1, (((z.1.1.2, s.1.1.2), z.1.2), z.2))) :
    CompOkAt pqAuthPrimIface w A Q W (cpaM5KindResumeHC S) (.cons s (.cons pv (.cons y .nil)))
      Pout cap := by
  dsimp only [cpaM5KindResumeHC]
  refine compOkAt_mono (cap := cap + 0) ?_ (fun _ h => h) (by omega)
  exact compOkAt_bind (w1 := cap) hF0
    (compOkAt_liftM5Comp1_raw tlAuthPrim m5CpaResumeLegHC
      (.pair (.pair (.pair (.fst (.fst (.fst .v0))) (.snd (.fst .v0))) (.pair .v1 .v2)) (.snd .v0))
      (.cons s (.cons pv (.cons y .nil))) hF0 ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩ rfl hCore)
    fun z _ hz => compOkAt_ret ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ (hRet z hz) (by rfl)

private theorem compOkAt_cpaBaseArm {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List AtT} (av : (embedTy arg).denote) (s : m5CpaShadowStHTy.denote) (ρ : Env Γ)
    {P1 : (embedTy RSM5).denote → Prop}
    {Pout : (authRespAtomicTy.prod m5CpaShadowStHTy).denote → Prop} {cap : ℕ}
    (hCore : CompOkAt pqAuthPrimIface w A Q W (cpaBaseC step) (.cons (s.1.1.1, av) .nil) P1 cap)
    (hF : EnvFitsW w sEnc (.cons av (.cons s ρ)))
    (hRet : ∀ y, P1 y → Pout (y.1, ((y.2, s.1.1.2), s.1.2), s.2)) :
    CompOkAt pqAuthPrimIface w A Q W (shadowArmC (sh := shA) (cpaM5BaseArmC step))
      (.cons av (.cons s ρ)) Pout cap := by
  have hInner : CompOkAt pqAuthPrimIface w A Q W (cpaM5BaseArmC step) (.cons av (.cons s.1 ρ))
      (fun u => Pout (u.1, u.2, s.2)) cap := by
    unfold cpaM5BaseArmC
    refine compOkAt_mono ?_ (fun _ h => h) (by omega : cap + 0 ≤ cap)
    exact compOkAt_bind ⟨hF.1, hF.2.1.1, hF.2.2⟩
      (compOkAt_liftM5Comp1_raw tlAuthPrim
        (hsLetV (.fst (.var .zero)) fun mst =>
         hsLetV (.snd (.var (.succ .zero))) fun x =>
         step mst x)
        (.pair (.fst (.fst .v1)) .v0) (.cons av (.cons s.1 ρ))
        ⟨hF.1, hF.2.1.1, hF.2.2⟩ ⟨trivial, trivial⟩ rfl hCore)
      fun y _ hy => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩, trivial⟩ (hRet y hy) (by rfl)
  exact compOkAt_mono (compOkAt_shadowArmC (cpaM5BaseArmC step) av s.1 s.2 ρ hF hInner)
    (fun ⟨_, _, _⟩ ⟨h1, h2⟩ => by
      dsimp only at h2
      subst h2
      exact h1) le_rfl

section IrredCpaSendRecv1
attribute [local irreducible] m5CpaSendPostClosedHC m5CpaSendPreClosedHC m5CpaRecvClosedHC

private theorem compOkAt_cpaSendPost {isH : Bool} {S : Setup} {b : QueryBudget} {w M k : ℕ}
    {opk : Bool} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface}
    {R : authRespAtomicTy.denote → Prop} {w1 : ℕ}
    {xv : authSendQAtomicTy.denote} {s : m5CpaShadowStHTy.denote} {t : AuthQuery S}
    (hF : EnvFitsW w sEnc (.cons (t := authSendQAtomicTy) xv (.cons (t := m5CpaShadowStHTy) s
      (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil))))
    (hSro : SatW w M (authN0 b k) (roBothAvlShpW n0N) s.1.1.2)
    (hSync : SyncOk w M (authN0 b k) (FK S b) A Q W)
    (hCore : CompOkAt pqAuthPrimIface w A Q W
      (rawPrimLift1 (m5CpaSendPostClosedHC S (FK S b).K_on (FK S b).K_ro opk))
      (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
      (fun u => SatW w M (authN0 b k) (cpaResShp isH S) u) w1)
    (hR : ∀ r, SatW w M (authN0 b k) (if isH then respSendOutH S else respOnOutW) r → R r) :
    let F := FK S b
    CompOkAt pqAuthPrimIface w A Q W (cpaM5SendPostArmHC S F opk)
      (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (fun u => R u.1 ∧ SatW w 0 (authN0 b (k + 1)) (cpaSt isH n0N) u.2)
      (w1 + ((45307800 + 44548000 * bits F.K_cap) + 0)) := by
  intro F
  unfold cpaM5SendPostArmHC
  exact compOkAt_shadowBindC _ _ xv s.1 s.2 (.cons ((authCodec S).qenc t) .nil) hF
    (P1 := fun tv sh' => SatW w M (authN0 b k) (cpaResShp isH S) (tv, sh'))
    (P2 := fun r st1 sh' => R r ∧ SatW w 0 (authN0 b (k + 1)) (cpaSt isH n0N) (st1, sh'))
    (w1 := w1)
    (compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
      (.cons xv (.cons s.1 (.cons s.2 (.cons ((authCodec S).qenc t) .nil))))
      ⟨hF.1, hF.2.1.1, hF.2.1.2, hF.2.2⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hCore)
    fun tv _ hftv _ htv =>
      compOkAt_bind ⟨hftv, hF.1, hF.2.1.1, hF.2.2⟩
        (compOkAt_syncRet (isH := isH) hSync
          (.cons tv (.cons xv (.cons s.1 (.cons ((authCodec S).qenc t) .nil))))
          ⟨hftv, hF.1, hF.2.1.1, hF.2.2⟩ (.fst .v0) (.snd (.fst .v2))
          trivial trivial rfl rfl (hR _ htv.1.1.1) htv.1.1.2 hSro htv.1.2 htv.2)
        fun _ _ hp => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩⟩ hp (by rfl)

private theorem compOkAt_cpaSendPre {isH : Bool} {S : Setup} {b : QueryBudget} {w M k : ℕ}
    {opk : Bool} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface}
    {R : authRespAtomicTy.denote → Prop}
    {P2 : (m5CpaChOutAtomTy.prod (m5CpaPayloadAtomTy.prod m5CpaShadowStHTy)).denote → Prop} {w1 : ℕ}
    {xv : authSendQAtomicTy.denote} {s : m5CpaShadowStHTy.denote} {t : AuthQuery S}
    (hF : EnvFitsW w sEnc (.cons (t := authSendQAtomicTy) xv (.cons (t := m5CpaShadowStHTy) s
      (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil))))
    (hSro : SatW w M (authN0 b k) (roBothAvlShpW n0N) s.1.1.2)
    (hSync : SyncOk w M (authN0 b k) (FK S b) A Q W)
    (hCore : CompOkAt pqAuthPrimIface w A Q W
      (rawPrimLift1 (m5CpaSendPreClosedHC S (FK S b).K_on (FK S b).K_ro opk))
      (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
      (fun u => SatW w M (authN0 b k) (cpaPreOutShp isH S) u) w1)
    (hR : ∀ r, SatW w M (authN0 b k) (if isH then respSendOutH S else respOnOutW) r → R r)
    (hInr : ∀ ch pv, SatW w M (authN0 b k) (cpaChOutShp isH) ch →
      SatW w M (authN0 b k) (cpaPayShp isH nNext) pv → P2 (ch, (pv, s))) :
    let F := FK S b
    CompOkAt pqAuthPrimIface w A Q W (cpaM5SendPreArmHC S F opk)
      (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (Sum.elim (fun u => R u.1 ∧ SatW w 0 (authN0 b (k + 1)) (cpaSt isH n0N) u.2) P2)
      (w1 + (0 + ((45307800 + 44548000 * bits F.K_cap) + 0))) := by
  intro F
  let ρ := Env.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil))
  unfold cpaM5SendPreArmHC
  exact compOkAt_bind hF
    (compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst (.fst .v1))) (.snd (.fst .v1))) .v0) (.snd .v1))
      ρ hF ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hCore)
    fun v hfv hv =>
      compOkAt_caseSum ⟨hfv, hF⟩ (e := .v0) trivial le_rfl
        (fun a ha hfa => by
          change v = .inl a at ha
          rw [ha] at hv
          exact compOkAt_bind ⟨hfa, hfv, hF⟩
            (compOkAt_syncRet (isH := isH) hSync (.cons a (.cons v ρ)) ⟨hfa, hfv, hF⟩
              (.fst (.fst .v0)) (.snd (.fst (.fst .v3))) trivial trivial rfl rfl
              (hR _ hv.1.1.1) hv.1.1.2 hSro hv.1.2 hv.2)
            fun _ _ hp => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩, trivial⟩ hp (by rfl))
        (fun b' hb _ => by
          change v = .inr b' at hb
          rw [hb] at hv
          exact compOkAt_mono (compOkAt_ret ⟨trivial, trivial, trivial⟩ (hInr b'.1 b'.2 hv.1 hv.2)
            (by rfl)) (fun _ h => h) (Nat.zero_le _))

private theorem compOkAt_cpaRecv {isH : Bool} {S : Setup} {b : QueryBudget} {w M k : ℕ}
    {opk : Bool} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface}
    {outR : RShp authRespAtomicTy} {R : authRespAtomicTy.denote → Prop} {w1 : ℕ}
    {xv : authRecvQAtomicTy.denote} {s : m5CpaShadowStHTy.denote} {t : AuthQuery S}
    (hF : EnvFitsW w sEnc (.cons (t := authRecvQAtomicTy) xv (.cons (t := m5CpaShadowStHTy) s
      (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil))))
    (hSM : SatW w M (authN0 b k) (cpaSt isH n0N) s)
    (hSync : SyncOk w M (authN0 b k) (FK S b) A Q W)
    (hCore : CompOkAt pqAuthPrimIface w A Q W
      (rawPrimLift1 (m5CpaRecvClosedHC S (FK S b).K_on (FK S b).K_ro opk))
      (.cons ((s.1.1.1, xv), s.2) .nil)
      (fun z => SatW w M (authN0 b k) (t := embedTy RSM5) (outR, m5StShp isH nNext) z) w1)
    (hR : ∀ r, SatW w M (authN0 b k) outR r → R r) :
    let F := FK S b
    CompOkAt pqAuthPrimIface w A Q W (cpaM5RecvArmHC S F opk)
      (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (fun u => R u.1 ∧ SatW w 0 (authN0 b (k + 1)) (cpaSt isH n0N) u.2)
      ((w1 + 0) + ((45307800 + 44548000 * bits F.K_cap) + 0)) := by
  intro F
  unfold cpaM5RecvArmHC
  exact compOkAt_shadowBindC _ _ xv s.1 s.2 (.cons ((authCodec S).qenc t) .nil) hF
    (P1 := fun tv sh' =>
      SatW w M (authN0 b k) (t := .prod authRespAtomicTy authM5AtomicTy) (outR, m5StShp isH nNext) tv ∧
      SatW w M (authN0 b k) (t := shA) (idealShp isH nNext) sh')
    (P2 := fun r st1 sh' => R r ∧ SatW w 0 (authN0 b (k + 1)) (cpaSt isH n0N) (st1, sh'))
    (w1 := w1 + 0)
    (compOkAt_bind ⟨hF.1, hF.2.1.1, hF.2.1.2, hF.2.2⟩
      (compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaRecvClosedHC S F.K_on F.K_ro opk)
        (.pair (.pair (.fst (.fst .v1)) .v0) .v2)
        (.cons xv (.cons s.1 (.cons s.2 (.cons ((authCodec S).qenc t) .nil))))
        ⟨hF.1, hF.2.1.1, hF.2.1.2, hF.2.2⟩ ⟨⟨trivial, trivial⟩, trivial⟩ rfl hCore)
      fun _ _ hy => compOkAt_ret ⟨trivial, trivial⟩
        ⟨hy, sat_rshp_to_next_noM (cpaSt_props isH).2.2.2.2.2.1 (cpaSt_props isH).2.2.2.2.2.2.1 hSM.2⟩
        (by rfl))
    fun tv _ hftv _ htv =>
      compOkAt_bind ⟨hftv, hF.1, hF.2.1.1, hF.2.2⟩
        (compOkAt_syncRet (isH := isH) hSync
          (.cons tv (.cons xv (.cons s.1 (.cons ((authCodec S).qenc t) .nil))))
          ⟨hftv, hF.1, hF.2.1.1, hF.2.2⟩ .v0 (.snd (.fst .v2)) trivial trivial rfl rfl
          (hR _ htv.1.1) htv.1.2 hSM.1.1.2
          (sat_rshp_to_next_noM (cpaSt_props isH).2.2.2.1 (cpaSt_props isH).2.2.2.2.1 hSM.1.2) htv.2)
        fun _ _ hp => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩⟩ hp (by rfl)

end IrredCpaSendRecv1

private theorem cpa_sendQ_len_le {S : Setup} {n : ℕ} {t : AuthQuery S}
    (hq : ((authGame S).encQ t).length ≤ n) :
    (∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 → m0.length ≤ n / 9 ∧ m1.length ≤ n / 9) ∧
    (∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 → m0.length ≤ n / 9 ∧ m1.length ≤ n / 9) := by
  have henc : (BitCodec.encode t).length ≤ n := hq
  refine ⟨?_, ?_⟩
  all_goals
    rintro u i bu m0 m1 rfl
    change (enc (_ : Nat) ++ enc u ++ enc i ++ enc bu ++ enc m0 ++ enc m1).length ≤ n at henc
    simp only [List.length_append, enc, encode_bytes_len] at henc
    omega

private theorem cpa_sendShM_sat {S : Setup} {w n N0 : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hn : n ≤ 2 ^ 20) {t : AuthQuery S} (hq : ((authGame S).encQ t).length ≤ n)
    {xv : authSendQAtomicTy.denote}
    (ht : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inl xv)))) ∨
          (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inl xv)))))) :
    SatW w (n / 9) N0 sendShM xv := by
  have hk0 : (authGame S).kind t = 0 := by
    rcases ht with h | h
    all_goals
      cases t
      all_goals
        first
        | rfl
        | cases h
  obtain ⟨j, h3⟩ := authQueryOnShp3_sat (w := w) (M := n / 9) (idx := 0) hS hN0 hn t hk0 hq
  have hlen := cpa_sendQ_len_le hq
  have hMb : ∀ (m : Bytes), m.length ≤ n / 9 →
      SatW w (n / 9) N0 (t := PB authMaxMsgLen) linOfM m := fun m hm =>
    sat_pbDom (w := w) (by
      dsimp [linOfM, LinB.eval]
      omega)
  have hBuild : ∀ (u i : ℕ) (bu : PreKeyBundleInput) (m0 m1 : Bytes),
      xv = (u, (i, (bundleV bu, (m0, m1)))) →
      m0.length ≤ n / 9 ∧ m1.length ≤ n / 9 →
      SatW w (n / 9) N0 sendShW (u, (i, (bundleV bu, (m0, m1)))) →
      SatW w (n / 9) N0 sendShM xv := fun u i bu m0 m1 hxv hm h3' =>
    hxv ▸ ⟨h3'.1, h3'.2.1, h3'.2.2.1, hMb m0 hm.1, hMb m1 hm.2⟩
  rcases ht with h | h
  · cases t with
    | sendOPK u i bu m0 m1 =>
        cases h
        exact hBuild u.val i.val bu m0 m1 rfl (hlen.1 u i bu m0 m1 rfl) (by
          fin_cases j
          all_goals exact sat_rshp_le (by krfl) h3)
    | _ => cases h
  · cases t with
    | sendNoOPK u i bu m0 m1 =>
        cases h
        exact hBuild u.val i.val bu m0 m1 rfl (hlen.2 u i bu m0 m1 rfl) (by
          fin_cases j
          all_goals exact sat_rshp_le (by krfl) h3)
    | _ => cases h

private theorem cpa_cpaChOutW_props {w M N0 n : ℕ} (hM : M = n / 9) (hn : n ≤ 2 ^ 20)
    {ch : m5CpaChOutAtomTy.denote} (hch : SatW w M N0 (cpaChOutShp false) ch) :
    cpaChOK n ch ∧ (BitCodec.encode ch).length ≤ 12000000 := by
  have had : ch.1.length ≤ 1080000 := by
    have h0 : ch.1.length ≤ (bC 1080000).eval M := hch.1.1
    dsimp [bC, LinB.eval, LinB.const] at h0
    omega
  have hm0 : ch.2.1.length ≤ n / 9 := by
    have h0 : ch.2.1.length ≤ linOfM.eval M := hch.2.1.1
    dsimp [linOfM, LinB.eval] at h0
    omega
  have hm1 : ch.2.2.length ≤ n / 9 := by
    have h1 : ch.2.2.length ≤ linOfM.eval M := hch.2.2.1
    dsimp [linOfM, LinB.eval] at h1
    omega
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [encode_prod_length, encode_prod_length, bytes_encode_length, bytes_encode_length,
    bytes_encode_length]
  omega

private theorem cpa_optCt_dom_sat {S : Setup} {w M N0 n : ℕ} (hn : n ≤ 2 ^ 20)
    {y : Option Bytes} (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    SatW w M N0 (t := .opt (PB authMaxWireLen)) (.any, bC 145636) y := by
  cases y with
  | none => trivial
  | some ct =>
      have hct : (BitCodec.encode ct).length + 1 ≤ authNIO n := hy
      rw [bytes_encode_length] at hct
      have hnio : authNIO n ≤ 2 ^ 20 + 2 ^ 18 := by
        unfold authNIO
        omega
      exact sat_pbDom (w := w) (by
        dsimp [bC, LinB.const, LinB.eval]
        omega)

private def cpaOnWorkBound (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (9100 * (authM5CpaSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))

private def cpaOffWorkBound (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000)

private theorem cpa_onWork_le {S : Setup} {b : QueryBudget} {n c0 cM cOn cRo cCap : ℕ}
    (hq1 : 1 ≤ b.q_total) (h0 : c0 ≤ 3960000000) (hM : cM ≤ 500) (hOn : cOn ≤ 900000000)
    (hRo : cRo ≤ 230000) (hCap : cCap ≤ 45000000) :
    let F := FK S b
    c0 + cM * (n / 9) + cOn * F.K_on + cRo * F.K_ro + cCap * bits F.K_cap ≤
      cpaOnWorkBound S b n := by
  dsimp only [FK]
  have hKon : (AuthKindFuels.ofBudget S b).K_on = authKindCounts b 0 :=
    AuthKindFuels.K_on_eq_M_on S b
  have hKonQ : (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total :=
    AuthKindFuels.K_on_le_q_total S b
  have hKroQ : (AuthKindFuels.ofBudget S b).K_ro ≤ b.q_total :=
    AuthKindFuels.K_ro_le_q_total S b
  have hBitsQ : bits (AuthKindFuels.ofBudget S b).K_cap ≤ b.q_total + 3 :=
    ofBudget_bits_K_cap_le S b
  have hm1 := Nat.mul_le_mul_right (n / 9) hM
  have hm2 := Nat.mul_le_mul_right (AuthKindFuels.ofBudget S b).K_on hOn
  have hm3 := Nat.mul_le_mul_right (AuthKindFuels.ofBudget S b).K_ro hRo
  have hm4 := Nat.mul_le_mul_right (bits (AuthKindFuels.ofBudget S b).K_cap) hCap
  have hdiv : 500 * (n / 9) ≤ 150 * (n + 1) := by
    clear * -
    omega
  refine le_min (by
    clear * - hq1 h0 hKonQ hKroQ hBitsQ hm1 hm2 hm3 hm4 hdiv
    omega) ?_
  dsimp only [cpaOnWorkBound, authM5CpaSplitNums]
  rw [← hKon]
  clear * - h0 hm1 hm2 hm3 hm4 hdiv
  omega

private theorem cpa_offWork_le {S : Setup} {b : QueryBudget} {n : ℕ} :
    let F := FK S b
    600000 + 15000000 * (2 * bits F.K_cap + 2) ≤ cpaOffWorkBound S b n := by
  dsimp only [FK]
  have hBitsQ := ofBudget_bits_K_cap_le S b
  exact le_min (by omega) (by
    dsimp only [cpaOffWorkBound, authM5CpaSplitNums]
    omega)

section IrredCpaInitRes
attribute [local irreducible] wireEval gsupp exactX compFitsW m5CpaResumeLegHC

private theorem cpa_init_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 := hw0OfSide hs
    let Rd := canonAuCpaM5R2 S b w hw0
    PrimPhaseOk hw0 Rd.init (.cons () .nil) (fun v => SatW w 0 (authN0 b 0) (cpaSt false n0N) v.2)
      1000000000 ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR (wireEval Rd.init (.cons () .nil)),
      SatW w 0 (authN0 b 0) (cpaSt true n0N) v.2) := by
  intro hw0 Rd
  change PrimPhaseOk hw0
    (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).init)) _ _ _ ∧ _
  have hCtx := auth_ctx hs (M := 0) (k := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hN := authN0_ge32 b 0
  have hqN : min b.q_total S.N_send_tot ≤ authN0 b 0 := by
    unfold authN0
    omega
  have hF0 : EnvFitsW w sEnc (.cons (t := (.unit : AtT)) () .nil) := ⟨trivial, trivial⟩
  have hCapLeg := capsOk_mapPrim_raw (F := FK S b) (m5CpaInitLegC S b.q_total) [] (by krfl)
  have hCapTail : CapsOk (FK S b) (compLoopCaps pqAuthPrimIface cpaInitTailC) [] :=
    capsOk_of_rawEq (by krfl)
  have hLitLeg := lits_cpaInitLeg hqN (by omega)
  have hLitTail := compNatLitsOk_prim_of_leBI (N0 := authN0 b 0) (by omega) cpaInitTailC lits_cpaInitTail
  have hRaw : DomOk w (aeadCpaM5_1KeyKindProgH S b).init (.cons () .nil)
      (fun u => SatW w 0 (authN0 b 0) (cpaSt false n0N) u.2) 1000000000 :=
    compOkAt_mono (compOkAt_cpaInit (isH := false)
      (cert_prim_dom1 hCtx (Nat.zero_le _)
        (checkWp1_mapPrim_dom (m5CpaInitLegC S b.q_total) [] () _ 900000 0 0 0 (by krfl))
        hCapLeg trivial hLitLeg (.cons () .nil) hF0 ⟨trivial, trivial⟩ (cap := 900000) (fun _ h => h)
        (by omega))
      (fun x hfx hx => cert_prim_dom1 hCtx (Nat.zero_le _)
        (checkWp1_at_of_fast pqAuthPrimIface pqPrimHooksDom authAtomicSmpEval (fun _ _ => rfl)
          cpaInitTailC [] (.cons ((), (m5StShpW n0N, cpaMetaShp n0N)) (.cons () .nil))
          ((), ((m5StShpW n0N, roBothAvlShpW n0N), cpaMetaShp n0N)) 700000 0 0 0 (by krfl))
        hCapTail trivial hLitTail (.cons x (.cons () .nil)) ⟨hfx, hF0⟩ ⟨hx, trivial, trivial⟩
        (cap := 700000) (fun _ h => h) (by omega)))
      (fun _ h => h) (by decide)
  have hAll := prim_reSamp_dom_short hs (aeadCpaM5_1KeyKindProgH S b).init (.cons () .nil)
    (cpa_inRange_all S b).1 (cpa_ops_all S b).init hF0 hRaw
    (compQFit_of_noQueriesB (aeadCpaM5_1KeyKindProgH S b).init (cpa_init_noQ S b) (.cons () .nil))
  refine ⟨hAll, ?_⟩
  obtain ⟨_, hLegH⟩ := cert_prim_hon1 hCtx
    (checkHon1_mapPrim_hon (m5CpaInitLegC S b.q_total) [] () _ (by krfl))
    hCapLeg trivial hLitLeg (.cons () .nil) hF0 ⟨trivial, trivial⟩
  have hTailH : ∀ x, ValFitsW w sEnc _ x →
      SatW w 0 (authN0 b 0) ((), (m5StShp true n0N, cpaMetaShp n0N)) x →
      HonOk w cpaInitTailC (.cons x (.cons (t := .unit) () .nil))
        (fun u => SatW w 0 (authN0 b 0) ((), ((m5StShp true n0N, roBothAvlShpW n0N), cpaMetaShp n0N)) u)
        700000 := fun x hfx hx =>
    compOkAt_of_checkWp1 pqAuthPrimIface rfl hCtx pqPrimHooksHonest_sound
      (checkWp1_at_of_fast pqAuthPrimIface pqPrimHooksHonest authAtomicSmpEval (fun _ _ => rfl)
        cpaInitTailC [] (.cons ((), (cpaM5StShpH n0N, cpaMetaShp n0N)) (.cons () .nil))
        ((), ((cpaM5StShpH n0N, roBothAvlShpW n0N), cpaMetaShp n0N)) 700000 0 0 0 (by krfl))
      hCapTail trivial hLitTail (.cons x (.cons () .nil)) ⟨hfx, hF0⟩ ⟨hx, trivial, trivial⟩
      (fun _ h => h) (by omega)
  exact gsupp_canonAuthPrimC_reSamp_honest hw0 _ (cpa_inRange_all S b).1
    (compOkAt_cpaInit (isH := true) hLegH hTailH).2.1

private theorem cpa_cd_all {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : m5CpaShadowStHTy.denote) (c₀ : Bool) (hS : SatW w 0 (authN0 b k) (cpaSt false n0N) s) :
    let hw0 := hw0OfSide hs
    PrimPhaseOk hw0 (canonAuCpaM5R2 S b w hw0).chDone (.cons s (.cons c₀ .nil))
      (fun v => cpaChOK n v ∧ (BitCodec.encode v).length ≤ 1000) 1000000000 := by
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx (cpaSt_props false).1 hS
  have hF0 : EnvFitsW w sEnc (.cons (t := m5CpaShadowStHTy) s (.cons (t := .bool) c₀ .nil)) :=
    ⟨hFs, trivial, trivial⟩
  have hRaw : DomOk w (aeadCpaM5_1KeyKindProgH S b).chDone (.cons s (.cons c₀ .nil))
      (fun ch => cpaChOK n ch ∧ (BitCodec.encode ch).length ≤ 1000) 1000000000 := by
    dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]
    refine compOkAt_shadowFstC cpaM5KindChDoneC s.1 s.2 (.cons c₀ .nil) hF0 ?_
    dsimp only [cpaM5KindChDoneC]
    refine compOkAt_liftM5Comp1_raw tlAuthPrim m5CpaChDoneLegC .unit
      (.cons (t := m5CpaShadowStTy) s.1 (.cons (t := .bool) c₀ .nil)) ⟨hFs.1, trivial, trivial⟩
      trivial rfl ?_
    exact cert_prim_dom1 hCtx (Nat.zero_le _)
      (checkWp1_mapPrim_dom m5CpaChDoneLegC [] () (bC 0, (bC 0, bC 0)) 30000000 0 0 0 (by krfl))
      (capsOk_mapPrim_raw (F := FK S b) m5CpaChDoneLegC [] (by krfl)) trivial
      (lits_mapPrim (by omega) m5CpaChDoneLegC (by krfl))
      (.cons () .nil) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (fun ch hc => by
        have had : ch.1.length = 0 := Nat.eq_zero_of_le_zero hc.1.1
        have hm0 : ch.2.1.length = 0 := Nat.eq_zero_of_le_zero hc.2.1.1
        have hm1 : ch.2.2.length = 0 := Nat.eq_zero_of_le_zero hc.2.2.1
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [encode_prod_length, encode_prod_length, bytes_encode_length, bytes_encode_length,
          bytes_encode_length]
        omega) (by omega)
  exact prim_reSamp_dom_short hs (aeadCpaM5_1KeyKindProgH S b).chDone (.cons s (.cons c₀ .nil))
    (cpa_inRange_all S b).2.2.1 (cpa_ops_all S b).chDone hF0 hRaw
    (compQFit_of_noQueriesB (aeadCpaM5_1KeyKindProgH S b).chDone cpa_cd_noQ (.cons s (.cons c₀ .nil)))

private theorem cpa_res_caps_eq :
    compLoopCapsPqAcc pqPrimIface m5CpaResumeLegHC [] = [] := by krfl
private theorem cpa_res_lits_eq :
    compLitsLeBPqFast pqPrimIface (psampLitsLeBFast 4096) 4096 m5CpaResumeLegHC = true := by krfl
private theorem cpa_oyDom_capsOk :
    RShp.capsOk (.opt (PB authMaxWireLen)) (.any, bC 145636) = true := by krfl
private theorem cpa_oyHon_capsOk :
    RShp.capsOk (.opt (PB authMaxWireLen)) (.any, LinB.mk 24 1) = true := by krfl
private abbrev cpaResInShpD : RShp (embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy)
    (.prod m5CpaPayloadTy (.opt (B authMaxWireLen)))) idealShadowTy)) :=
  ((((m5StShpW n0N, cpaMetaShp n0N), (cpaPayShp false n0N, (.any, bC 145636))), idealShpW n0N))
private abbrev cpaResInShpH : RShp (embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy)
    (.prod m5CpaPayloadTy (.opt (B authMaxWireLen)))) idealShadowTy)) :=
  ((((cpaM5StShpH n0N, cpaMetaShp n0N), (cpaPayShp true n0N, (.any, LinB.mk 24 1))), cpaIdealShpH n0N))
private theorem cpa_res_eval_dom (S : Setup) :
    checkWpM (cpaResShp false S) 200000000 10 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [] (.cons cpaResInShpD .nil)
        (rawPrimLift1 m5CpaResumeLegHC)) = true :=
  checkWpM_mapPrim_dom m5CpaResumeLegHC [] cpaResInShpD (cpaResShp false S) 200000000 10 0 0 0 (by krfl)
private theorem cpa_res_eval_short :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true [] (.cons cpaResInShpD .nil)
      (rawPrimLift1 m5CpaResumeLegHC)) = true :=
  checkShort_mapPrim_short m5CpaResumeLegHC [] cpaResInShpD (by krfl)
private theorem cpa_res_eval_hon (S : Setup) :
    checkHon1 (cpaResShp true S)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [] (.cons cpaResInShpH .nil)
        (rawPrimLift1 m5CpaResumeLegHC)) = true :=
  checkHon1_mapPrim_hon m5CpaResumeLegHC [] cpaResInShpH (cpaResShp true S) (by krfl)

private theorem cpa_res_all {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (pv : m5CpaPayloadAtomTy.denote) (s : m5CpaShadowStHTy.denote) (y : Option Bytes) :
    let hw0 := hw0OfSide hs
    let c := (canonAuCpaM5R2 S b w hw0).resume
    (SatW w 0 (authN0 b k) (cpaSt false n0N) s →
      SatW w (n / 9) (authN0 b k) (cpaPayShp false n0N) pv →
      ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      PrimPhaseOk hw0 c (.cons s (.cons pv (.cons y .nil)))
        (fun v => SatW w (n / 9) (authN0 b k) respOnOutW v.1 ∧
          SatW w 0 (authN0 b (k + 1)) (cpaSt false n0N) v.2) (authM5CpaXR n)) ∧
    (∀ {M : ℕ} {ch : Bytes × Bytes × Bytes} {t : AuthQuery S}, M ≤ 116508 →
      ((∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
       (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M)) →
      ch.2.1.length ≤ M → ch.2.2.length ≤ M →
      SatW w 0 (authN0 b k) (cpaSt true n0N) s → SatW w M (authN0 b k) (cpaPayShp true n0N) pv →
      CpaIn₂Honest ch y →
      ∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR (wireEval c (.cons s (.cons pv (.cons y .nil)))),
        RespFitR t (authRdec (projVal authRT v.1)) ∧
        SatW w 0 (authN0 b (k + 1)) (cpaSt true n0N) v.2) := by
  intro hw0 c
  change (_ → _ → _ → PrimPhaseOk hw0
    (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).resume)) _ _ _) ∧ _
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hN := authN0_ge32 b k
  have hCaps := capsOk_mapPrim_raw (F := FK S b) m5CpaResumeLegHC [] cpa_res_caps_eq
  have hLits := lits_mapPrim (N0 := authN0 b k) (by clear * - hN; omega) m5CpaResumeLegHC cpa_res_lits_eq
  have hMkF0 : ∀ {isH : Bool} {M : ℕ} {oyShp : RShp (.opt (PB authMaxWireLen))},
      RegimeCtx w M (authN0 b k) (FK S b) → RShp.capsOk _ oyShp = true →
      SatW w M (authN0 b k) (cpaSt isH n0N) s → SatW w M (authN0 b k) (cpaPayShp isH n0N) pv →
      SatW w M (authN0 b k) oyShp y →
      EnvFitsW w sEnc (.cons (t := m5CpaShadowStHTy) s (.cons (t := m5CpaPayloadAtomTy) pv
        (.cons (t := .opt (PB authMaxWireLen)) y .nil))) :=
    fun {isH _ _} hCtx hOyC hSM hPv hOy =>
      ⟨valFitsW_of_sat_rshp hCtx (cpaSt_props isH).1 hSM,
       valFitsW_of_sat_rshp hCtx (cpaPay_props isH).1 hPv,
       valFitsW_of_sat_rshp hCtx hOyC hOy, trivial⟩
  constructor
  · intro hS hPv hy
    have hM : n / 9 ≤ 116508 := by clear * - hn; omega
    have hCtx := auth_ctx hs (M := n / 9) (k := k) (by clear * - hM; omega) (hk.trans (Nat.le_succ _))
    have hSM := sat_rshp_mono_noM (M2 := n / 9) (cpaSt_props false).2.1 le_rfl hS
    have ⟨hSM1, hSM2, hSM3, hSM4⟩ := sat_prod4_unpack hSM
    have hOy := cpa_optCt_dom_sat (w := w) (M := n / 9) (N0 := authN0 b k) hn hy
    have hF0 := hMkF0 hCtx cpa_oyDom_capsOk hSM hPv hOy
    have hFenv : EnvFitsW w sEnc (.cons (t := embedTy
        (((_root_.ReductionDsl.Ty.prod authM5StateTy m5CpaMetaTy).prod
          (_root_.ReductionDsl.Ty.prod m5CpaPayloadTy
            (_root_.SignalPqxdh.LegacyCosted.B authMaxWireLen).opt)).prod idealShadowTy))
        (((s.1.1.1, s.1.2), (pv, y)), s.2) .nil) :=
      ⟨⟨⟨⟨hF0.1.1.1.1, hF0.1.1.2⟩, ⟨hF0.2.1, hF0.2.2.1⟩⟩, hF0.1.2⟩, trivial⟩
    have hSenv : AbsEnv.Sat pqBaseAbs w (REnv.toAbsEnv (n / 9) 0 (authN0 b k)
        (.cons cpaResInShpD .nil))
        (.cons (((s.1.1.1, s.1.2), (pv, y)), s.2) .nil) :=
      ⟨⟨⟨⟨hSM1, hSM3⟩, ⟨hPv, hOy⟩⟩, hSM4⟩, trivial⟩
    let wRes := 200000000 + 10 * (n / 9)
    have hCoreD := cert_prim_domM hCtx hM (cpa_res_eval_dom S)
      hCaps trivial hLits (.cons (((s.1.1.1, s.1.2), (pv, y)), s.2) .nil) hFenv hSenv
      (cap := wRes) (fun _ h => h) (by dsimp only [wRes]; clear * -; omega)
    have hRaw : DomOk w (aeadCpaM5_1KeyKindProgH S b).resume (.cons s (.cons pv (.cons y .nil)))
        (fun v => SatW w (n / 9) (authN0 b k) respOnOutW v.1 ∧
          SatW w 0 (authN0 b (k + 1)) (cpaSt false n0N) v.2) (authM5CpaXR n) :=
      compOkAt_mono (compOkAt_cpaRes hF0 hCoreD fun _ hz =>
        let ⟨hz1, hz2, hz3, hz4⟩ := sat_prod4_unpack hz
        ⟨hz1, cpaSt_step_keepRo hz2 hSM2 hz3 hz4⟩)
        (fun _ h => h) (by
          unfold authM5CpaXR
          have := authNIO_ge_n n
          clear * - this hM
          omega)
    obtain ⟨_, hShortQ⟩ := cpa_short_ok hCtx hM cpa_res_eval_short hCaps trivial hLits
      (.cons (((s.1.1.1, s.1.2), (pv, y)), s.2) .nil) hFenv hSenv
    exact prim_reSamp_dom_short hs (aeadCpaM5_1KeyKindProgH S b).resume
      (.cons s (.cons pv (.cons y .nil))) (cpa_inRange_all S b).2.2.2.1 (cpa_ops_all S b).resume
      hF0 hRaw (compOkAt_cpaRes hF0 hShortQ (Pout := fun _ => True) fun _ _ => trivial).2.2.1
  · intro M ch t hM' ht hch0 hch1 hSH hPvH hyH
    refine gsupp_canonAuthPrimC_reSamp_honest hw0 _ (cpa_inRange_all S b).2.2.2.1 ?_
    have hCtxH := auth_ctx hs (M := M) (k := k) (by clear * - hM'; omega) (hk.trans (Nat.le_succ _))
    have hSHM := sat_rshp_mono_noM (M2 := M) (cpaSt_props true).2.1 le_rfl hSH
    have ⟨hSH1, hSH2, hSH3, hSH4⟩ := sat_prod4_unpack hSHM
    have hOyH : SatW w M (authN0 b k) (t := .opt (PB authMaxWireLen)) (.any, LinB.mk 24 1) y := by
      cases y with
      | none => trivial
      | some ct =>
          have hct := hyH ct rfl
          exact sat_pbDom (w := w) (by
            dsimp [LinB.eval]
            clear * - hct hch0 hch1
            omega)
    have hF0 := hMkF0 hCtxH cpa_oyHon_capsOk hSHM hPvH hOyH
    obtain ⟨_, hCoreH⟩ := cert_prim_hon1 hCtxH (cpa_res_eval_hon S)
      hCaps trivial hLits (.cons (((s.1.1.1, s.1.2), (pv, y)), s.2) .nil)
      ⟨⟨⟨⟨hF0.1.1.1.1, hF0.1.1.2⟩, ⟨hF0.2.1, hF0.2.2.1⟩⟩, hF0.1.2⟩, trivial⟩
      ⟨⟨⟨⟨hSH1, hSH3⟩, ⟨hPvH, hOyH⟩⟩, hSH4⟩, trivial⟩
    exact (compOkAt_cpaRes hF0 hCoreH fun _ hz =>
      let ⟨hz1, hz2, hz3, hz4⟩ := sat_prod4_unpack hz
      ⟨respSendOutH_to_respFitR ht hz1,
       cpaSt_step_keepRo hz2 hSH2 hz3 hz4⟩).2.1

end IrredCpaInitRes

private theorem cpa_fin_all {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : m5CpaShadowStHTy.denote) (c₀ : Bool) (y : Option Bytes)
    (hS : SatW w 0 (authN0 b k) (cpaSt false n0N) s)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    let hw0 := hw0OfSide hs
    let Rd := canonAuCpaM5R2 S b w hw0
    let Ans := pqPrimReSampAns w hw0
    compFitsW w sEnc Ans Rd.finish (.cons s (.cons c₀ (.cons y .nil))) ∧
    compQFit (I := kiPrJ w hw0) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd.finish
      (.cons s (.cons c₀ (.cons y .nil))) ∧
    compQFit (I := kiPrJ w hw0) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd.finish
      (.cons s (.cons c₀ (.cons y .nil))) ∧
    exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd.finish
      (.cons s (.cons c₀ (.cons y .nil))) ≤ authM5CpaXF b n := by
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx (cpaSt_props false).1 hS
  have hFy : ValFitsW w sEnc (.opt (PB authMaxWireLen)) y :=
    valFitsW_of_sat_rshp hCtx cpa_oyDom_capsOk
      (cpa_optCt_dom_sat (w := w) (M := 0) (N0 := authN0 b k) hs.2.2.1 hy)
  let ρ1 : Env [m5CpaShadowStTy, (.bool : AtT), (.opt (PB authMaxWireLen) : AtT)] :=
    .cons s.1 (.cons c₀ (.cons y .nil))
  have hF0 : EnvFitsW w sEnc (.cons (t := m5CpaShadowStHTy) s
      (.cons (t := .bool) c₀ (.cons (t := .opt (PB authMaxWireLen)) y .nil))) :=
    ⟨hFs, trivial, hFy, trivial⟩
  have hF1 : EnvFitsW w sEnc ρ1 := ⟨hFs.1, trivial, hFy, trivial⟩
  have hAf : exprFitsW w sEnc
      (Expr.pair (.fst (.fst .v0)) (.pair .v1 (.snd (.snd (.snd .v0)))) : Expr pqAtomicOps _ _)
      ρ1 := ⟨trivial, ⟨trivial, trivial⟩⟩
  let F := FK S b
  have hKon : F.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  have hCaps := capsOk_mapPrim_pat (S := S) (F := F) (finalizeAuthM5ClosedKC false S F.K_on)
    (ps := patFin) (by krfl) rfl
  have hLits := lits_mapPrim (N0 := authN0 b k) (by omega) (finalizeAuthM5ClosedKC false S F.K_on)
    (by krfl)
  have hSm := tagsSmall_of_smallB (N0 := authN0 b k) (by omega) tsFin rfl
  let inShpF : RShp (embedTy (.prod authM5StateTy (.prod .bool .bool))) :=
    (m5StShpW n0N, (BoolAbs.top, BoolAbs.top))
  have hCoreD := compOkAt_of_checkFin pqAuthPrimIface rfl hCtx
    (pqPrimHooksDom_sound_plus hCtx.hw192 (Nat.zero_le _))
    (checkFin_mapPrim_dom (finalizeAuthM5ClosedKC false S F.K_on) tsFin inShpF 1000 72000000 1000000
      (by krfl))
    hCaps hSm hLits (.cons (s.1.1.1, (c₀, s.1.2.2.2)) .nil) ⟨⟨hFs.1.1.1, trivial, trivial⟩, trivial⟩
    ⟨⟨hS.1.1.1, trivial, trivial⟩, trivial⟩ (cap := authM5CpaXF b n) (by
      unfold authM5CpaXF
      rw [hKon]
      have hsq : authKindCounts b 0 * authKindCounts b 0 ≤
          authKindCounts b 0 * (authKindCounts b 0 + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hlin : authKindCounts b 0 ≤ authKindCounts b 0 * (authKindCounts b 0 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      clear * - hsq hlin
      omega)
  have hWrapFin : ∀ {A : AnsPred pqAuthPrimIface}
      {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
      {W : SiteD pqAtomicOps pqAuthPrimIface} {cap : ℕ},
      CompOkAt pqAuthPrimIface w A Q W (rawPrimLift1 (finalizeAuthM5ClosedKC false S F.K_on))
        (.cons (s.1.1.1, (c₀, s.1.2.2.2)) .nil) (fun _ => True) cap →
      CompOkAt pqAuthPrimIface w A Q W (aeadCpaM5_1KeyKindProgH S b).finish
        (.cons s (.cons c₀ (.cons y .nil))) (fun _ => True) cap := fun hCore => by
    dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC]
    refine compOkAt_shadowFstC (cpaM5KindFinishC S F) s.1 s.2 (.cons c₀ (.cons y .nil)) hF0 ?_
    dsimp only [cpaM5KindFinishC]
    exact compOkAt_liftM5Comp1_raw tlAuthPrim (finalizeAuthM5ClosedKC false S F.K_on)
      (.pair (.fst (.fst .v0)) (.pair .v1 (.snd (.snd (.snd .v0))))) ρ1 hF1 hAf rfl hCore
  obtain ⟨_, hCoreS⟩ := cpa_short_ok hCtx (Nat.zero_le _)
    (checkShort_mapPrim_short (finalizeAuthM5ClosedKC false S F.K_on) tsFin inShpF (by krfl))
    hCaps hSm hLits (.cons (s.1.1.1, (c₀, s.1.2.2.2)) .nil)
    ⟨⟨hFs.1.1.1, trivial, trivial⟩, trivial⟩ ⟨⟨hS.1.1.1, trivial, trivial⟩, trivial⟩
  have hAll := prim_reSamp_dom_short hs (aeadCpaM5_1KeyKindProgH S b).finish
    (.cons s (.cons c₀ (.cons y .nil))) (cpa_inRange_all S b).2.2.2.2.2 (cpa_ops_all S b).finish hF0
    (hWrapFin hCoreD) (hWrapFin hCoreS).2.2.1
  exact ⟨hAll.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2⟩

private theorem pullEnv_cons3_eq {t0 t1 t2 : AtT} {Γ Δ : List AtT}
    {f : ∀ ⦃a⦄, Var (t0 :: t1 :: t2 :: Γ) a → Var Δ a} {ρ : Env Δ}
    {x0 : t0.denote} {x1 : t1.denote} {x2 : t2.denote} {ρ' : Env Γ}
    (h0 : ρ.get (f .zero) = x0) (h1 : ρ.get (f (.succ .zero)) = x1)
    (h2 : ρ.get (f (.succ (.succ .zero))) = x2)
    (h3 : ∀ {a} (v : Var Γ a), ρ.get (f (.succ (.succ (.succ v)))) = ρ'.get v) :
    pullEnv ρ f = .cons x0 (.cons x1 (.cons x2 ρ')) :=
  pullEnv_of_get ρ f _ fun _ v => by
    cases v with
    | zero => exact h0
    | succ v =>
        cases v with
        | zero => exact h1
        | succ v =>
            cases v with
            | zero => exact h2
            | succ v => exact h3 v

private theorem compQFit_shadowBindC_sync {a σR sh t r : AtT} {Γ : List AtT}
    (pre : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqAuthPrimIface (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (s : (σR.prod sh).denote) (ρ : Env Γ)
    (hPre : compQFit pqPrimShortRawAns AuthPTagDomQ pre (.cons av (.cons s.1 (.cons s.2 ρ))))
    (hPost : ∀ z, compQFit pqPrimShortRawAns AuthPTagDomQ post (.cons z (.cons av (.cons s.1 ρ)))) :
    compQFit pqPrimShortRawAns AuthPTagDomQ (shadowBindC pre post) (.cons av (.cons s ρ)) := by
  unfold shadowBindC
  refine ⟨trivial, fun _ h1 => ?_⟩
  cases mem_gsupp_pure h1
  refine ⟨trivial, fun _ h2 => ?_⟩
  cases mem_gsupp_pure h2
  refine ⟨compQFit_compRename_eq _ (pullEnv_cons3_eq rfl rfl rfl (fun _ => rfl)) hPre,
    fun z _ => ⟨⟨trivial, fun _ ht => by
      cases mem_gsupp_pure ht
      exact compQFit_compRename_eq _ (pullEnv_cons3_eq rfl rfl rfl (fun _ => rfl)) (hPost z.1)⟩,
      fun _ _ => trivial⟩⟩

/-! ### §2a. Unified Step Context & Worst-Case / Short / Honest Arm Closers -/

private abbrev CpaCtx (isH : Bool) (S : Setup) (b : QueryBudget) (w n k : ℕ)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) : Prop :=
  UnboundedAuthSide S b w n ∧ k ≤ 2 * b.q_total + 1 ∧
    ((authGame S).encQ t).length ≤ n ∧ SatW w 0 (authN0 b k) (cpaSt isH n0N) s

private noncomputable abbrev cpaEnv {S : Setup} (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) :
    Env [m5CpaShadowStHTy, (authCodec S).Q] :=
  .cons s (.cons ((authCodec S).qenc t) .nil)

private theorem cpaCtx_ctx {isH S b w n k s t} (C : CpaCtx isH S b w n k s t) {M : ℕ}
    (hM : M ≤ 2 ^ 17) : RegimeCtx w M (authN0 b k) (FK S b) :=
  auth_ctx C.1 hM (C.2.1.trans (Nat.le_succ _))

private theorem cpaCtx_hSM {isH S b w n k s t} (C : CpaCtx isH S b w n k s t) {M : ℕ} :
    SatW w M (authN0 b k) (cpaSt isH n0N) s :=
  sat_rshp_mono_noM (cpaSt_props isH).2.1 le_rfl C.2.2.2

private theorem cpaCtx_hFs {isH S b w n k s t} (C : CpaCtx isH S b w n k s t) :
    ValFitsW w sEnc m5CpaShadowStHTy s :=
  valFitsW_of_sat_rshp (cpaCtx_ctx C (Nat.zero_le _)) (cpaSt_props isH).1 C.2.2.2

private theorem cpaCtx_hFq {isH S b w n k s t} (C : CpaCtx isH S b w n k s t) :
    ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) :=
  auth_q_fit C.1 C.2.2.1

private theorem cpaCtx_hF {isH S b w n k s t} (C : CpaCtx isH S b w n k s t) :
    EnvFitsW w sEnc (cpaEnv s t) :=
  ⟨cpaCtx_hFs C, cpaCtx_hFq C, trivial⟩

private abbrev CpaDomP1 (S : Setup) (b : QueryBudget) (w n k : ℕ) (t : AuthQuery S)
    (u : (authRespAtomicTy.prod m5CpaShadowStHTy).denote) : Prop :=
  SatW w (n / 9) (authN0 b k) (if (authGame S).kind t = 0 then respOnOutW else respOffOutW) u.1 ∧
  SatW w 0 (authN0 b (k + 1)) (cpaSt false n0N) u.2

private abbrev CpaDomP2 (S : Setup) (b : QueryBudget) (w n k : ℕ) (t : AuthQuery S)
    (u : (m5CpaChOutAtomTy.prod (m5CpaPayloadAtomTy.prod m5CpaShadowStHTy)).denote) : Prop :=
  (authGame S).kind t = 0 ∧ cpaChOK n u.1 ∧ (BitCodec.encode u.1).length ≤ 12000000 ∧
  SatW w (n / 9) (authN0 b (k + 1)) (cpaPayShp false n0N) u.2.1 ∧
  SatW w 0 (authN0 b (k + 1)) (cpaSt false n0N) u.2.2

private abbrev CpaDomCap (S : Setup) (b : QueryBudget) (n : ℕ) (t : AuthQuery S) : ℕ :=
  if (authGame S).kind t = 0 then cpaOnWorkBound S b n else cpaOffWorkBound S b n

private theorem cpa_onCap_le {S : Setup} {b : QueryBudget} {n : ℕ} {t : AuthQuery S}
    (hk0 : (authGame S).kind t = 0) (hq1 : 1 ≤ b.q_total) {w c0 cM cOn cRo cCap : ℕ}
    (hw : w ≤ c0 + cM * (n / 9) + cOn * (FK S b).K_on + cRo * (FK S b).K_ro +
      cCap * bits (FK S b).K_cap)
    (h0 : c0 ≤ 3960000000) (hM : cM ≤ 500) (hOn : cOn ≤ 900000000)
    (hRo : cRo ≤ 230000) (hCap : cCap ≤ 45000000) : w ≤ CpaDomCap S b n t := by
  dsimp only [CpaDomCap]
  simp only [hk0, ↓reduceIte]
  exact hw.trans (cpa_onWork_le hq1 h0 hM hOn hRo hCap)

private abbrev CpaHonP1 (S : Setup) (b : QueryBudget) (w k : ℕ) (t : AuthQuery S)
    (u : (authRespAtomicTy.prod m5CpaShadowStHTy).denote) : Prop :=
  RespFitR t (authRdec (projVal authRT u.1)) ∧ SatW w 0 (authN0 b (k + 1)) (cpaSt true n0N) u.2

private abbrev CpaHonP2 (S : Setup) (b : QueryBudget) (w n k : ℕ) (t : AuthQuery S)
    (u : (m5CpaChOutAtomTy.prod (m5CpaPayloadAtomTy.prod m5CpaShadowStHTy)).denote) : Prop :=
  cpaChOK n u.1 ∧ ∃ M ≤ 116508,
    ((∃ u' i bu m0 m1, t = .sendOPK u' i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
     (∃ u' i bu m0 m1, t = .sendNoOPK u' i bu m0 m1 ∧ m0.length = M ∧ m1.length = M)) ∧
    u.1.2.1.length ≤ M ∧ u.1.2.2.length ≤ M ∧
    SatW w M (authN0 b (k + 1)) (cpaPayShp true n0N) u.2.1 ∧
    SatW w 0 (authN0 b (k + 1)) (cpaSt true n0N) u.2.2

private def CpaDetPure {Γ : List AtT} {t : AtT}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) (v : t.denote) : Prop :=
  (∀ A Q, compQFit A Q c ρ) ∧ wireEval c ρ = pure v

private theorem cpaDet_ret {Γ a} (e : Expr pqxdhOps Γ a) (ρ : Env (embedCtx Γ)) :
    CpaDetPure (mapComp tlAuthPrim (.ret e)) ρ ((mapExpr e).eval ρ) :=
  ⟨fun _ _ => trivial, rfl⟩

private theorem cpaDet_letV {Γ a b} (e : Expr pqxdhOps Γ b)
    (k : Var (b :: Γ) b → Comp pqxdhOps pqPrimIface (b :: Γ) a) (ρ : Env (embedCtx Γ)) (v : (embedTy a).denote)
    (h : CpaDetPure (mapComp tlAuthPrim (k .zero)) (.cons ((mapExpr e).eval ρ) ρ) v) :
    CpaDetPure (mapComp tlAuthPrim (letV e k)) ρ v :=
  ⟨fun A Q => ⟨trivial, fun _ hx => (mem_gsupp_pure hx).symm ▸ h.1 A Q⟩,
   by change pure ((mapExpr e).eval ρ) >>= _ = pure v; rw [pure_bind]; exact h.2⟩

private theorem cpaDet_iteT {Γ a} (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps pqPrimIface Γ a)
    (ρ : Env (embedCtx Γ)) (v : (embedTy a).denote)
    (hb : (mapExpr b).eval ρ = true) (hc : CpaDetPure (mapComp tlAuthPrim c) ρ v) :
    CpaDetPure (mapComp tlAuthPrim (.ite b c d)) ρ v :=
  ⟨fun A Q => by dsimp only [mapComp, compQFit]; rw [hb]; exact hc.1 A Q,
   by dsimp only [mapComp, wireEval]; rw [hb]; exact hc.2⟩

private theorem compQFit_bind_let {Γ a b} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {e : Expr pqAtomicOps Γ a} {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b} {ρ : Env Γ}
    (hk : compQFit A Q k (.cons (e.eval ρ) ρ)) :
    compQFit A Q (.bind (.ret e) k) ρ :=
  ⟨trivial, fun _ hx => (mem_gsupp_pure hx).symm ▸ hk⟩

private theorem compQFit_bind_det {Γ a b} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a} {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    {ρ : Env Γ} {v : a.denote} (hc : CpaDetPure c ρ v) (hk : compQFit A Q k (.cons v ρ)) :
    compQFit A Q (.bind c k) ρ :=
  ⟨hc.1 A Q, fun _ hx => by rw [hc.2] at hx; exact (mem_gsupp_pure hx).symm ▸ hk⟩

private theorem cpa_prepRecv_early_ne32 (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    (ρ : Env (embedCtx Δ))
    (hne : ¬((ρ.get (embedVar (Ext.wk x))).2.2.2.1.1.length = 32 ∧
      (ρ.get (embedVar (Ext.wk x))).2.2.2.1.2.1.length = 32 ∧
      (ρ.get (embedVar (Ext.wk x))).2.2.2.2.1.length = 32)) :
    CpaDetPure (mapComp tlAuthPrim (prepareAuthM5RecvHC false S K_on opk mst x sh)) ρ none := by
  have hFalse : ∀ (b1 b2 b3 : Bool) (h1 h2 e1 : Bytes),
      ¬(h1.length = 32 ∧ h2.length = 32 ∧ e1.length = 32) →
      (!(((((b1 && b2) && b3) && decide (h1.length = 32)) && decide (h2.length = 32)) &&
        decide (e1.length = 32))) = true := by
    intro _ _ _ h1 h2 e1 h
    by_cases c1 : h1.length = 32
    · by_cases c2 : h2.length = 32
      · simp [decide_eq_false (fun c3 => h ⟨c1, c2, c3⟩)]
      · simp [decide_eq_false c2]
    · simp [decide_eq_false c1]
  unfold prepareAuthM5RecvHC
  refine cpaDet_letV _ _ _ _ (cpaDet_letV _ _ _ _ ?_)
  rw [ite_eq_right Bool.false_ne_true]
  dsimp only [id]
  exact cpaDet_letV _ _ _ _ (cpaDet_letV _ _ _ _ (cpaDet_letV _ _ _ _
    (cpaDet_iteT _ _ _ _ _ (hFalse _ _ _ _ _ _ hne) (cpaDet_ret _ _))))

section CpaRecvEarly
attribute [local irreducible] prepareAuthM5RecvHC

private theorem cpa_recv_ne32_qfit (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5AtomicTy.denote) (xv : authRecvQAtomicTy.denote) (sh : shA.denote)
    (hne : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32)) :
    compQFit pqPrimShortRawAns AuthPTagDomQ (rawPrimLift1 (m5CpaRecvClosedHC S K_on K_ro opk))
      (.cons ((mst, xv), sh) .nil) := by
  unfold rawPrimLift1 m5CpaRecvClosedHC m5CpaRecvHC
  iterate 3 refine compQFit_bind_let ?_
  let ρ3 : Env (embedCtx [idealShadowTy, recvQTy, authM5StateTy,
      (_root_.ReductionDsl.Ty.prod authM5StateTy recvQTy).prod idealShadowTy]) :=
    .cons sh (.cons xv (.cons mst (.cons ((mst, xv), sh) .nil)))
  change compQFit _ _ _ ρ3
  exact compQFit_bind_det (cpa_prepRecv_early_ne32 S K_on opk
    (Γ₁ := [authM5StateTy, (_root_.ReductionDsl.Ty.prod authM5StateTy recvQTy).prod idealShadowTy])
    (Γ₂ := [recvQTy, authM5StateTy, (_root_.ReductionDsl.Ty.prod authM5StateTy recvQTy).prod idealShadowTy])
    (Γ₃ := [idealShadowTy, recvQTy, authM5StateTy, (_root_.ReductionDsl.Ty.prod authM5StateTy recvQTy).prod idealShadowTy])
    (Δ := [idealShadowTy, recvQTy, authM5StateTy, (_root_.ReductionDsl.Ty.prod authM5StateTy recvQTy).prod idealShadowTy])
    .zero .zero .zero ρ3 hne) trivial
end CpaRecvEarly

private theorem cpaRecvShLen32_sat {w M N0 : ℕ} {xv : authRecvQAtomicTy.denote}
    (hxw : SatW w M N0 recvShW xv)
    (h32 : xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32) :
    SatW w M N0 cpaRecvShLen32 xv :=
  ⟨hxw.1, hxw.2.1, hxw.2.2.1,
   ⟨⟨sat_pbDom (w := w) (by dsimp only [b32, bC, LinB.const, LinB.eval]; clear * - h32; omega),
     sat_pbDom (w := w) (by dsimp only [b32, bC, LinB.const, LinB.eval]; clear * - h32; omega),
     hxw.2.2.2.1.2.2⟩,
    sat_pbDom (w := w) (by dsimp only [b32, bC, LinB.const, LinB.eval]; clear * - h32; omega),
    hxw.2.2.2.2.2⟩⟩

private theorem recvSh3_le_recvShW (i : Fin 3) : RShp.le _ (recvSh3 i) recvShW = true := by
  fin_cases i <;> krfl

section IrredCpaSendRecv2
attribute [local irreducible] m5CpaSendPostClosedHC m5CpaSendPreClosedHC m5CpaRecvClosedHC

private theorem cpa_sendBoth_domShort {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : m5CpaShadowStHTy.denote} {t : AuthQuery S} (C : CpaCtx false S b w n k s t)
    (hq1 : 1 ≤ b.q_total) (opk : Bool) (xv : authSendQAtomicTy.denote)
    (ht : if opk then (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inl xv))))
          else (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inl xv))))))
    (hk0 : (authGame S).kind t = 0) :
    let F := FK S b
    let ρ := Env.cons xv (cpaEnv s t)
    (DomOk w (cpaM5SendPostArmHC S F opk) ρ (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5SendPostArmHC S F opk) ρ) ∧
    (DomOk w (cpaM5SendPreArmHC S F opk) ρ (Sum.elim (CpaDomP1 S b w n k t) (CpaDomP2 S b w n k t))
        (CpaDomCap S b n t) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5SendPreArmHC S F opk) ρ) := by
  intro F ρ
  have hn : n ≤ 2 ^ 20 := C.1.2.2.1
  have hM : n / 9 ≤ 116508 := by clear * - hn; omega
  have hCtx := cpaCtx_ctx C (M := n / 9) (by clear * - hM; omega)
  have hN := authN0_ge32 b k
  have hFv : ValFitsW w sEnc authSendQAtomicTy xv := by
    have hq := cpaCtx_hFq C
    cases opk
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at ht
      rw [ht] at hq
      exact hq
  have hF0 : EnvFitsW w sEnc ρ := ⟨hFv, cpaCtx_hF C⟩
  have hxvM : SatW w (n / 9) (authN0 b k) sendShM xv :=
    cpa_sendShM_sat (w := w) C.1.2.2.2.1 hN hn C.2.2.1 (by
      cases opk
      · exact Or.inr ht
      · exact Or.inl ht)
  have hMtoW : ∀ (m : Bytes), SatW w (n / 9) (authN0 b k) (t := PB authMaxMsgLen) linOfM m →
      SatW w (n / 9) (authN0 b k) (t := PB authMaxMsgLen) bMaxM m := fun _ hm =>
    sat_pbDom (w := w) (by
      have h1 : _ ≤ linOfM.eval (n / 9) := hm.1
      dsimp [linOfM, LinB.eval, bMaxM, bC, LinB.const] at h1 ⊢
      clear * - h1 hM; omega)
  have hxvW : SatW w (n / 9) (authN0 b k) sendShW xv :=
    ⟨hxvM.1, hxvM.2.1, hxvM.2.2.1, hMtoW _ hxvM.2.2.2.1, hMtoW _ hxvM.2.2.2.2⟩
  have hSm := tagsSmall_of_smallB (N0 := authN0 b k) (by clear * - hN; omega) tsSend rfl
  obtain ⟨⟨hPreC, hPreL, hPreD, hPreS, _⟩, ⟨hPostC, hPostL, hPostD, hPostS, _⟩⟩ :=
    cpa_send_certs S F opk hN
  have hSM := cpaCtx_hSM C (M := n / 9)
  have hFs := cpaCtx_hFs C
  have hEnvF : EnvFitsW w sEnc
      (.cons (t := embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy))
        (((s.1.1.1, s.1.2), xv), s.2) .nil) :=
    ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFv⟩, hFs.2⟩, trivial⟩
  have hR : ∀ r, SatW w (n / 9) (authN0 b k) respOnOutW r →
      SatW w (n / 9) (authN0 b k) (if (authGame S).kind t = 0 then respOnOutW else respOffOutW) r :=
    fun _ h => by
      simp only [hk0, ↓reduceIte]
      exact h
  let wPost := 3910000000 + 140000000 * F.K_on + 230000 * F.K_ro
  let wPre := 3860000000 + 500 * (n / 9) + 140000000 * F.K_on + 230000 * F.K_ro
  have hPostDom : DomOk w (cpaM5SendPostArmHC S F opk) ρ (CpaDomP1 S b w n k t) (CpaDomCap S b n t) :=
    compOkAt_mono
      (compOkAt_cpaSendPost (isH := false) (b := b) (k := k) (opk := opk) hF0 hSM.1.1.2
        (syncBody_dom_ok hCtx hN hM)
        (cert_prim_dom1 hCtx hM hPostD hPostC hSm hPostL _ hEnvF
          ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxvW⟩, hSM.2⟩, trivial⟩ (cap := wPost) (fun _ h => h) (by
            dsimp only [wPost, F, FK]; clear * -; omega))
        hR)
      (fun _ h => h)
      (cpa_onCap_le hk0 hq1 (c0 := 3955307800) (cM := 0) (cOn := 140000000) (cRo := 230000)
        (cCap := 44548000) (by
          dsimp only [wPost, F]; clear * -; omega) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hPostShort : compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5SendPostArmHC S F opk) ρ :=
    compQFit_shadowBindC_sync _ _ xv s _
      (compQFit_liftM5Comp1 (m5CpaSendPostClosedHC S F.K_on F.K_ro opk) _
        (cert_prim_short hCtx hM hPostS hPostC hSm hPostL _ hEnvF
          ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxvW⟩, hSM.2⟩, trivial⟩))
      fun _ => ⟨compQFit_syncM5ShadowResp _ (syncBody_noQ _) _ _ _, fun _ _ => trivial⟩
  have hPreDom : DomOk w (cpaM5SendPreArmHC S F opk) ρ
      (Sum.elim (CpaDomP1 S b w n k t) (CpaDomP2 S b w n k t)) (CpaDomCap S b n t) :=
    compOkAt_mono
      (compOkAt_cpaSendPre (isH := false) (b := b) (k := k) (opk := opk) hF0 hSM.1.1.2
        (syncBody_dom_ok hCtx hN hM)
        (cert_prim_domM hCtx hM hPreD hPreC hSm hPreL _ hEnvF
          ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxvM⟩, hSM.2⟩, trivial⟩ (cap := wPre) (fun _ h => h) (by
            dsimp only [wPre, F, FK]; clear * -; omega))
        hR
        (fun ch pv hch hpv =>
          let ⟨hc1, hc2⟩ := cpa_cpaChOutW_props rfl hn hch
          ⟨hk0, hc1, hc2, sat_rshp_step_sameM (cpaPay_props false).2 (authN0_succ b k).le hpv,
           sat_rshp_mono_noM (cpaSt_props false).2.1 (authN0_mono_succ b k) C.2.2.2⟩))
      (fun _ h => h)
      (cpa_onCap_le hk0 hq1 (c0 := 3905307800) (cM := 500) (cOn := 140000000) (cRo := 230000)
        (cCap := 44548000) (by
          dsimp only [wPre, F]; clear * -; omega) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hPreShort : compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5SendPreArmHC S F opk) ρ := by
    unfold cpaM5SendPreArmHC
    refine ⟨compQFit_liftM5Comp1 (m5CpaSendPreClosedHC S F.K_on F.K_ro opk) _
      (cert_prim_short hCtx hM hPreS hPreC hSm hPreL _ hEnvF
        ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxvM⟩, hSM.2⟩, trivial⟩), fun v _ => ?_⟩
    cases v with
    | inl _ => exact ⟨compQFit_syncM5ShadowResp _ (syncBody_noQ _) _ _ _, fun _ _ => trivial⟩
    | inr _ => trivial
  exact ⟨⟨hPostDom, hPostShort⟩, ⟨hPreDom, hPreShort⟩⟩

private theorem cpa_recv_domShort {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : m5CpaShadowStHTy.denote} {t : AuthQuery S} (C : CpaCtx false S b w n k s t)
    (hq1 : 1 ≤ b.q_total) (opk : Bool) (xv : authRecvQAtomicTy.denote) (i : Fin 3)
    (hFv : ValFitsW w sEnc authRecvQAtomicTy xv)
    (hx3 : SatW w (n / 9) (authN0 b k) (recvSh3 i) xv) (hk0 : (authGame S).kind t = 0) :
    let F := FK S b
    let ρ := Env.cons xv (cpaEnv s t)
    DomOk w (cpaM5RecvArmHC S F opk) ρ (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
    compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5RecvArmHC S F opk) ρ := by
  intro F ρ
  have hn : n ≤ 2 ^ 20 := C.1.2.2.1
  have hM : n / 9 ≤ 116508 := by clear * - hn; omega
  have hCtx := cpaCtx_ctx C (M := n / 9) (by clear * - hM; omega)
  have hN := authN0_ge32 b k
  have hFs := cpaCtx_hFs C
  have hSM := cpaCtx_hSM C (M := n / 9)
  have hF0 : EnvFitsW w sEnc ρ := ⟨hFv, cpaCtx_hF C⟩
  have hxw : SatW w (n / 9) (authN0 b k) recvShW xv := sat_rshp_le (recvSh3_le_recvShW i) hx3
  obtain ⟨hCaps, hLits, hSm, hEvD, hEvS, _, _⟩ := cpa_recv_certs S F opk hN
  let w1 := 2600000000 + 900000000 * F.K_on + 200000 * F.K_ro
  have hDom : DomOk w (cpaM5RecvArmHC S F opk) ρ (CpaDomP1 S b w n k t) (CpaDomCap S b n t) :=
    compOkAt_mono
      (compOkAt_cpaRecv (isH := false) (b := b) (k := k) (opk := opk)
        (R := fun r => SatW w (n / 9) (authN0 b k)
          (if (authGame S).kind t = 0 then respOnOutW else respOffOutW) r)
        hF0 hSM (syncBody_dom_ok hCtx hN hM)
        (cert_prim_dom1 hCtx hM hEvD hCaps hSm hLits (.cons ((s.1.1.1, xv), s.2) .nil)
          ⟨⟨⟨hFs.1.1.1, hFv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨hSM.1.1.1, hxw⟩, hSM.2⟩, trivial⟩ (cap := w1)
          (fun _ h => h) (by dsimp only [w1, F, FK]; clear * -; omega))
        (fun _ h => by
          simp only [hk0, ↓reduceIte]
          exact h))
      (fun _ h => h)
      (cpa_onCap_le hk0 hq1 (c0 := 2645307800) (cM := 0) (cOn := 900000000) (cRo := 200000)
        (cCap := 44548000) (by dsimp only [w1, F]; clear * -; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide))
  have hShort : compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5RecvArmHC S F opk) ρ :=
    compQFit_shadowBindC_sync _ _ xv s _
      ⟨compQFit_liftM5Comp1 (m5CpaRecvClosedHC S F.K_on F.K_ro opk) _ (by
          by_cases h32 : xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32
          · exact cert_prim_short hCtx hM hEvS hCaps hSm hLits (.cons ((s.1.1.1, xv), s.2) .nil)
              ⟨⟨⟨hFs.1.1.1, hFv⟩, hFs.2⟩, trivial⟩
              ⟨⟨⟨hSM.1.1.1, cpaRecvShLen32_sat hxw h32⟩, hSM.2⟩, trivial⟩
          · exact cpa_recv_ne32_qfit S F.K_on F.K_ro opk s.1.1.1 xv s.2 h32),
       fun _ _ => trivial⟩
      fun _ => ⟨compQFit_syncM5ShadowResp _ (syncBody_noQ _) _ _ _, fun _ _ => trivial⟩
  exact ⟨hDom, hShort⟩

end IrredCpaSendRecv2

private theorem cpa_baseArm_domShort {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : m5CpaShadowStHTy.denote} {t : AuthQuery S} (C : CpaCtx false S b w n k s t)
    (hq1 : 1 ≤ b.q_total) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (argShp : RShp (embedTy arg)) (ts : List FuelTag) (c0 : ℕ)
    (hD : checkWp2 (t1 := embedTy authRespTy) (t2 := embedTy authM5StateTy) respOnOutW (m5StShpW nNext)
      c0 0 0 0 (evalCompR pqAuthPrimIface pqPrimHooksDom true ts
        (.cons (m5StShpW n0N, argShp) .nil) (cpaBaseC step)) = true)
    (hSh : checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true ts
      (.cons (m5StShpW n0N, argShp) .nil) (cpaBaseC step)) = true)
    (hCp : CapsOk (FK S b) (compLoopCaps pqAuthPrimIface (cpaBaseC step)) ts)
    (hSm : TagsSmall (authN0 b k) ts)
    (hL : CompNatLitsOk pqAuthPrimIface (authN0 b k) (AuthAtomicSmpOk (authN0 b k)) (cpaBaseC step))
    (hc0 : c0 ≤ 3960000000) (av : (embedTy arg).denote)
    (hFv : ValFitsW w sEnc (embedTy arg) av) (ha : SatW w (n / 9) (authN0 b k) argShp av)
    (hk0 : (authGame S).kind t = 0) :
    DomOk w (shadowArmC (sh := shA) (cpaM5BaseArmC step)) (.cons av (cpaEnv s t))
      (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
    compQFit pqPrimShortRawAns AuthPTagDomQ (shadowArmC (sh := shA) (cpaM5BaseArmC step))
      (.cons av (cpaEnv s t)) := by
  have hn : n ≤ 2 ^ 20 := C.1.2.2.1
  have hM : n / 9 ≤ 116508 := by omega
  have hCtx := cpaCtx_ctx C (M := n / 9) (by omega)
  have hSM := cpaCtx_hSM C (M := n / 9)
  have hCoreD := cert_prim_dom2 hCtx hM hD hCp hSm hL
    (.cons (s.1.1.1, av) .nil) ⟨⟨(cpaCtx_hFs C).1.1.1, hFv⟩, trivial⟩ ⟨⟨hSM.1.1.1, ha⟩, trivial⟩
    (cap := c0) (by omega)
  obtain ⟨_, hCoreS⟩ := cpa_short_ok hCtx hM hSh hCp hSm hL (.cons (s.1.1.1, av) .nil)
    ⟨⟨(cpaCtx_hFs C).1.1.1, hFv⟩, trivial⟩ ⟨⟨hSM.1.1.1, ha⟩, trivial⟩
  refine ⟨compOkAt_mono (compOkAt_cpaBaseArm step av s (.cons ((authCodec S).qenc t) .nil) hCoreD
      ⟨hFv, cpaCtx_hF C⟩
    fun _ hy => ⟨by
      simp only [hk0, ↓reduceIte]
      exact hy.1,
      cpaSt_step_keepMst hy.2 hSM⟩)
    (fun _ h => h)
    (cpa_onCap_le hk0 hq1 (c0 := c0) (cM := 0) (cOn := 0) (cRo := 0) (cCap := 0)
      (by omega) hc0 (by decide) (by decide) (by decide) (by decide)),
    (compOkAt_cpaBaseArm step av s (.cons ((authCodec S).qenc t) .nil) hCoreS
      ⟨hFv, cpaCtx_hF C⟩ (Pout := fun _ => True) fun _ _ => trivial).2.2.1⟩

private theorem cpa_roArm_both {isH : Bool} {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : m5CpaShadowStHTy.denote} {t : AuthQuery S} (C : CpaCtx isH S b w n k s t)
    (isRoot : Bool) (hk1 : (authGame S).kind t = 1)
    (x : (roInTy isRoot).denote) (hFv : ValFitsW w sEnc (roInTy isRoot) x)
    (hx : SatW w (if isH then 0 else n / 9) (authN0 b k) (roInShp isRoot) x) :
    let arm := shadowArmC (sh := shA) (cpaRoArm isRoot (Γ := [authQueryAtomicTy]) (FK S b).K_cap)
    (isH = false →
      DomOk w arm (.cons x (cpaEnv s t)) (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ arm (.cons x (cpaEnv s t))) ∧
    (isH = true → ∀ u ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval arm (.cons x (cpaEnv s t))),
      CpaHonP1 S b w k t u) := by
  have hn : n ≤ 2 ^ 20 := C.1.2.2.1
  have hN := authN0_ge32 b k
  have hk1_ne : (authGame S).kind t ≠ 0 := by
    rw [hk1]
    decide
  obtain ⟨hCp, hL, hEvD, hEvH⟩ := cpa_ro_cert S (FK S b) isRoot hN
  have hSm := tagsSmall_of_smallB (N0 := authN0 b k) (by omega) [cK, cK] rfl
  refine ⟨fun hF => ?_, fun hT => ?_⟩
  · subst hF
    have hM : n / 9 ≤ 116508 := by omega
    have hCtx := cpaCtx_ctx C (M := n / 9) (by omega)
    have hSM := cpaCtx_hSM C (M := n / 9)
    have hOff := authQueryOffShpC_sat (w := w) (M := n / 9) (idx := 0) (N0 := authN0 b k) hn t hk1 C.2.2.1
    have hInner := cert_prim_dom2 hCtx hM hEvD hCp hSm hL
      (.cons x (.cons s.1 (.cons ((authCodec S).qenc t) .nil))) ⟨hFv, (cpaCtx_hFs C).1, cpaCtx_hFq C, trivial⟩
      ⟨hx, hSM.1, hOff, trivial⟩ (cap := 600000 + 15000000 * (2 * bits (FK S b).K_cap + 2)) (by
        dsimp only [FK]
        clear * -
        omega)
    exact ⟨compOkAt_mono (compOkAt_shadowArmC _ x s.1 s.2 (.cons ((authCodec S).qenc t) .nil)
        ⟨hFv, cpaCtx_hF C⟩ hInner)
      (fun ⟨_, _, _⟩ ⟨⟨h1, h2⟩, hsh⟩ => by
        change _ = s.2 at hsh
        subst hsh
        exact ⟨by
          simp only [hk1_ne, ↓reduceIte]
          exact h1,
          cpaSt_step_keepSh h2 hSM.2⟩)
      (by
        dsimp only [CpaDomCap]
        simp only [hk1_ne, ↓reduceIte]
        exact cpa_offWork_le),
      compQFit_of_noQueriesB _ (cpa_ro_noQ isRoot _) _⟩
  · subst hT
    have hOff := authQueryOffShpC_sat (w := w) (M := 0) (idx := 0) (N0 := authN0 b k) hn t hk1 C.2.2.1
    obtain ⟨_, hInner⟩ := cert_prim_hon2 (cpaCtx_ctx C (Nat.zero_le _)) hEvH hCp hSm hL
      (.cons x (.cons s.1 (.cons ((authCodec S).qenc t) .nil))) ⟨hFv, (cpaCtx_hFs C).1, cpaCtx_hFq C, trivial⟩
      ⟨hx, C.2.2.2.1, hOff, trivial⟩
    intro u hu
    obtain ⟨⟨h1, h2⟩, hsh⟩ :=
      (compOkAt_shadowArmC _ x s.1 s.2 (.cons ((authCodec S).qenc t) .nil)
        ⟨hFv, cpaCtx_hF C⟩ hInner).2.1 u hu
    rcases u with ⟨r, st1, sh1⟩
    change sh1 = s.2 at hsh
    subst hsh
    exact ⟨respBaseOutH_to_respFitR (q := t) h1, cpaSt_step_keepSh h2 C.2.2.2.2⟩

section StepDomShortWrap
attribute [local irreducible] cpaM5SendPostArmHC cpaM5SendPreArmHC cpaM5RecvArmHC
  cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC shadowArmC

private theorem cpa_step_raw_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (hq1 : 1 ≤ b.q_total)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaSt false n0N) s) :
    (DomOk w (aeadCpaM5_1KeyKindProgH S b).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)) (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ (aeadCpaM5_1KeyKindProgH S b).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil))) ∧
    (DomOk w (aeadCpaM5_1KeyKindProgH S b).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil))
        (Sum.elim (CpaDomP1 S b w n k t) (CpaDomP2 S b w n k t)) (CpaDomCap S b n t) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ (aeadCpaM5_1KeyKindProgH S b).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  have C : CpaCtx false S b w n k s t := ⟨hs, hk, hq, hS⟩
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  let F := FK S b
  have hN := authN0_ge32 b k
  have hOn3 := fun (hk0 : (authGame S).kind t = 0) =>
    authQueryOnShp3_sat (w := w) (M := n / 9) (idx := 0) hs.2.2.2.1 hN hn t hk0 hq
  have hOffC := fun (hk1 : (authGame S).kind t = 1) =>
    authQueryOffShpC_sat (w := w) (M := n / 9) (idx := 0) (N0 := authN0 b k) hn t hk1 hq
  have hSm1 := tagsSmall_of_smallB (N0 := authN0 b k) (by omega) [o1] rfl
  have hSm2 := tagsSmall_of_smallB (N0 := authN0 b k) (by omega) [o1, o1] rfl
  obtain ⟨hBInit, hBCorr, hBSpk, hBOpk, hBReg⟩ := cpa_base_static F (N0 := authN0 b k) (by omega)
  dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC, cpaM5KindHandlePreHC, cpaM5WrapInlH]
  refine dispatchAuthQ_prePost_domShort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t (cpaCtx_hF C)
    (CpaDomP1 S b w n k t) (CpaDomP2 S b w n k t) (CpaDomCap S b n t)
    (by
      rintro u rfl
      obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_baseArm_domShort C hq1 (fun mst u => m5InitPrin1KeyB false F.K_on mst u)
        NatB.ofN [o1] 20000000 (by cpa_eval eval_m5InitPrin_dom false F.K_on)
        (by cpa_eval eval_m5InitPrin_short false F.K_on) hBInit.1 hSm1 hBInit.2 (by decide)
        u.val (cpaCtx_hFq C) (by
          fin_cases i
          all_goals exact h3) rfl)
    (by
      rintro u rfl
      obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_baseArm_domShort C hq1 (fun mst u => m5CorruptB false F.K_on mst u)
        NatB.ofN [o1, o1] 1000000 (by cpa_eval eval_m5Corrupt_dom false F.K_on) hBCorr.2.2
        hBCorr.1 hSm2 hBCorr.2.1 (by decide) u.val (cpaCtx_hFq C) (by
          fin_cases i
          all_goals exact h3) rfl)
    (by
      rintro u j rfl
      obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_baseArm_domShort C hq1 (fun mst x => m5GenSpkB false F.K_on mst x)
        (NatB.ofN, NatB.ofN) [o1, o1] 85000000 (by cpa_eval eval_m5GenSpk_dom false F.K_on)
        (by cpa_eval eval_m5GenSpk_short false F.K_on) hBSpk.1 hSm2 hBSpk.2 (by decide)
        (u.val, j.val) (cpaCtx_hFq C) (by
          fin_cases i
          all_goals exact h3) rfl)
    (by
      rintro u j o rfl
      obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_baseArm_domShort C hq1 (fun mst x => m5GenOpkB false F.K_on mst x)
        (NatB.ofN, (NatB.ofN, NatB.ofN)) [o1] 20000000 (by cpa_eval eval_m5GenOpk_dom false F.K_on)
        (by cpa_eval eval_m5GenOpk_short false F.K_on) hBOpk.1 hSm1 hBOpk.2
        (by decide) (u.val, (j.val, o.val)) (cpaCtx_hFq C) (by
          fin_cases i
          all_goals exact h3) rfl)
    (by
      rintro _ _ _ _ _ rfl
      exact cpa_sendBoth_domShort C hq1 true _ rfl rfl)
    (by
      rintro _ _ _ _ _ rfl
      exact cpa_sendBoth_domShort C hq1 false _ rfl rfl)
    (by
      rintro _ _ _ _ rfl
      obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_recv_domShort C hq1 true _ i (cpaCtx_hFq C) (by
        fin_cases i
        all_goals exact h3) rfl)
    (by
      rintro _ _ _ _ rfl
      obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_recv_domShort C hq1 false _ i (cpaCtx_hFq C) (by
        fin_cases i
        all_goals exact h3) rfl)
    (by
      rintro sec rfl
      exact (cpa_roArm_both C false rfl sec (cpaCtx_hFq C) (hOffC rfl)).1 rfl)
    (by
      rintro rk dh rfl
      exact (cpa_roArm_both C true rfl (rk, dh) (cpaCtx_hFq C) (hOffC rfl)).1 rfl)
    (by
      rintro rfl
      have hR : CpaDomP1 S b w n k .revealDhSecrets
          (aNoneAtomicE.eval (.cons (t := (.unit : AtT)) () .nil), s) :=
        ⟨trivial, sat_rshp_mono_noM (cpaSt_props false).2.1 (authN0_mono_succ b k) hS⟩
      exact ⟨⟨compOkAt_ret ⟨trivial, trivial⟩ hR (Nat.zero_le _), trivial⟩,
        ⟨compOkAt_ret ⟨trivial, trivial⟩ hR (Nat.zero_le _), trivial⟩⟩)
    (by
      rintro sk rfl
      obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_baseArm_domShort C hq1 (fun mst sk => m5RegisterB false mst sk)
        bMaxM [] 80000000 (by cpa_eval eval_m5Register_dom false)
        (by cpa_eval eval_m5Register_short false) hBReg.1 trivial hBReg.2 (by decide) sk (cpaCtx_hFq C) (by
          fin_cases i
          all_goals exact h3) rfl)

end StepDomShortWrap

private theorem cpa_step_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (hq1 : 1 ≤ b.q_total)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaSt false n0N) s) :
    let hw0 := hw0OfSide hs
    let Rd := canonAuCpaM5R2 S b w hw0
    let ρ := Env.cons s (.cons ((authCodec S).qenc t) .nil)
    PrimPhaseOk hw0 Rd.handlePost ρ (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
    PrimPhaseOk hw0 Rd.handlePre ρ (Sum.elim (CpaDomP1 S b w n k t) (CpaDomP2 S b w n k t))
      (CpaDomCap S b n t) := by
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hEnv : EnvFitsW w sEnc (.cons s (.cons ((authCodec S).qenc t) .nil)) :=
    ⟨valFitsW_of_sat_rshp hCtx (cpaSt_props false).1 hS, auth_q_fit hs hq, trivial⟩
  obtain ⟨⟨hPostD, hPostS⟩, ⟨hPreD, hPreS⟩⟩ := cpa_step_raw_dom_short hs hk hq1 s t hq hS
  exact ⟨prim_reSamp_dom_short hs _ _ (cpa_inRange_all S b).2.2.2.2.1 (cpa_ops_all S b).handlePost
      hEnv hPostD hPostS,
    prim_reSamp_dom_short hs _ _ (cpa_inRange_all S b).2.1 (cpa_ops_all S b).handlePre
      hEnv hPreD hPreS⟩

/-! ### §2b. Honest-Run `gsupp` Helpers & Unequal-Length Send Branch -/

private structure InGsuppAP {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env (embedCtx Γ)) (y : (embedTy t).denote) : Prop where
  mem : y ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (mapComp tlAuthPrim c) ρ)

private theorem mem_gsuppAP_letV {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env (embedCtx Γ)}
    {y : (embedTy b).denote} (hy : InGsuppAP (letV e k) ρ y) :
    ∃ x, x = (mapExpr e).eval ρ ∧ InGsuppAP (k .zero) (.cons x ρ) y :=
  let ⟨x, hx, hy1⟩ := mem_gsupp_bind hy.mem
  ⟨x, mem_gsupp_pure hx, ⟨hy1⟩⟩

private theorem mem_gsuppAP_bind {Γ : List PT} {a b : PT} {c : Comp pqxdhOps pqPrimIface Γ a}
    {k : Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : InGsuppAP (.bind c k) ρ y) :
    ∃ x, InGsuppAP c ρ x ∧ InGsuppAP k (.cons x ρ) y :=
  let ⟨x, hx, hy1⟩ := mem_gsupp_bind hy.mem
  ⟨x, ⟨hx⟩, ⟨hy1⟩⟩

private theorem mem_gsuppAP_ite {Γ : List PT} {t : PT} {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqPrimIface Γ t} {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (hy : InGsuppAP (.ite b c d) ρ y) :
    ((mapExpr b).eval ρ = true ∧ InGsuppAP c ρ y) ∨
      ((mapExpr b).eval ρ = false ∧ InGsuppAP d ρ y) := by
  have h := hy.mem
  dsimp only [mapComp, wireEval] at h
  cases hb : (mapExpr b).eval ρ
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    exact Or.inr ⟨rfl, ⟨h⟩⟩
  · simp only [hb, ↓reduceIte] at h
    exact Or.inl ⟨rfl, ⟨h⟩⟩

private theorem mem_gsuppAP_caseOpt {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {n : Comp pqxdhOps pqPrimIface Γ b} {s : Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote} (hy : InGsuppAP (.caseOpt e n s) ρ y) :
    ((mapExpr e).eval ρ = none ∧ InGsuppAP n ρ y) ∨
      ∃ v, (mapExpr e).eval ρ = some v ∧ InGsuppAP s (.cons v ρ) y := by
  have h := hy.mem
  dsimp only [mapComp, wireEval] at h
  cases he : (mapExpr e).eval ρ with
  | none =>
      rw [he] at h
      exact Or.inl ⟨rfl, ⟨h⟩⟩
  | some v =>
      rw [he] at h
      exact Or.inr ⟨v, rfl, ⟨h⟩⟩

private theorem mem_gsupp_liftM5Comp1 {a b : PT} {Γ : List AtT}
    (c : Comp pqxdhOps pqPrimIface [a] b) (argE : Expr pqAtomicOps Γ (embedTy a))
    {ρ : Env Γ} {y : (embedTy b).denote}
    (h : y ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (liftM5Comp1 tlAuthPrim c argE) ρ)) :
    InGsuppAP c (.cons (argE.eval ρ) .nil) y := by
  unfold liftM5Comp1 at h
  obtain ⟨_, hx0, hz0⟩ := mem_gsupp_bind h
  cases mem_gsupp_pure hx0
  rw [compRename_eq_renameM, wireEval_renameM _ _ _ _ (fun _ v => (pullEnv_get _ _ v).symm)] at hz0
  exact ⟨hz0⟩

private theorem mem_gsupp_shadowBindC {a σR sh t r : AtT} {Γ : List AtT}
    (pre : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqAuthPrimIface (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ) {v : (r.prod (σR.prod sh)).denote}
    (hv : v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (shadowBindC pre post) (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)))) :
    ∃ z, z ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval pre (.cons av (.cons sR (.cons sH ρ)))) ∧
      ∃ q, q ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval post (.cons z.1 (.cons av (.cons sR ρ)))) ∧
        v = (q.1, (q.2, z.2)) := by
  unfold shadowBindC at hv
  obtain ⟨_, h1, hv⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure h1
  obtain ⟨_, h2, hv⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure h2
  obtain ⟨z, hz, hv⟩ := mem_gsupp_bind hv
  rw [compRename_eq_renameM, wireEval_renameM _ _ _ _ (fun _ v => (pullEnv_get _ _ v).symm),
    pullEnv_cons3_eq rfl rfl rfl (fun _ => rfl)] at hz
  obtain ⟨q, hq1, hq2⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure hq2
  obtain ⟨_, ht1, hq1⟩ := mem_gsupp_bind hq1
  cases mem_gsupp_pure ht1
  rw [compRename_eq_renameM, wireEval_renameM _ _ _ _ (fun _ v => (pullEnv_get _ _ v).symm),
    pullEnv_cons3_eq rfl rfl rfl (fun _ => rfl)] at hq1
  exact ⟨z, hz, q, hq1, rfl⟩

private theorem prepareAuthM5SendHC_none_of_len_ne (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) (ρ : Env (embedCtx Δ))
    (hne : (ρ.get (embedVar (Ext.wk x))).2.2.2.1.length ≠ (ρ.get (embedVar (Ext.wk x))).2.2.2.2.length)
    {p? : (embedTy (.opt preparedM5SendTy)).denote}
    (hp : InGsuppAP (prepareAuthM5SendHC false S K_on K_ro opk idealFreshAead mst x) ρ p?) :
    p? = none := by
  dsimp only [prepareAuthM5SendHC] at hp
  obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp
  obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp
  simp only [Bool.false_eq_true, ↓reduceIte, id] at hp
  obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp
  obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp
  obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp
  obtain ⟨m0, hm0, hp⟩ := mem_gsuppAP_letV hp
  obtain ⟨m1, hm1, hp⟩ := mem_gsuppAP_letV hp
  obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp
  rcases mem_gsuppAP_ite hp with ⟨_, ht⟩ | ⟨hf, _⟩
  · exact mem_gsupp_pure ht.mem
  · exfalso
    have hm0' : m0 = (ρ.get (embedVar (Ext.wk x))).2.2.2.1 := hm0
    have hm1' : m1 = (ρ.get (embedVar (Ext.wk x))).2.2.2.2 := hm1
    change (!decide (m0.length = m1.length)) = false at hf
    rw [hm0', hm1'] at hf
    exact hne (of_decide_eq_true (by simpa using hf))

private theorem m5CpaSend_hon_ne {S : Setup} {w N0 : ℕ} {F : AuthKindFuels} (opk : Bool)
    {s : m5CpaShadowStHTy.denote} {xv : authSendQAtomicTy.denote}
    (hne : xv.2.2.2.1.length ≠ xv.2.2.2.2.length) (hS : SatW w 0 N0 (cpaSt true n0N) s) :
    (∀ v, InGsuppAP (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
        (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil) v →
      ∃ u, v = .inl u ∧ u.1.1.1 = aNoneAtomicE.eval (.cons (t := (.unit : AtT)) () .nil) ∧
        u.1.1.2 = s.1.1.1 ∧ u.2 = s.2 ∧ SatW w 0 N0 (cpaMetaShp nNext) u.1.2) ∧
    (∀ v, InGsuppAP (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
        (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil) v →
      v.1.1.1 = aNoneAtomicE.eval (.cons (t := (.unit : AtT)) () .nil) ∧
        v.1.1.2 = s.1.1.1 ∧ v.2 = s.2 ∧ SatW w 0 N0 (cpaMetaShp nNext) v.1.2) := by
  have hInc := sat_cpaMeta_incSend hS.1.2
  have hIncSimp : ∀ {Γ' : List PT} {e : Expr pqxdhOps Γ' m5CpaMetaTy} {ρ' : Env (embedCtx Γ')},
      (mapExpr e).eval ρ' = s.1.2 →
      SatW w 0 N0 (cpaMetaShp nNext) ((mapExpr (cmIncSend e)).eval ρ') :=
    fun he => by
      dsimp only [cmIncSend, mapExpr, Expr.eval]
      rw [he]
      exact hInc
  have hNeBranch : ∀ {r : PT} {Γ' : List PT} {bE : Expr pqxdhOps Γ' .bool}
      {eRet : Expr pqxdhOps Γ' r} {eNone : Expr pqxdhOps (.opt preparedM5SendTy :: Γ') r}
      {cSome : Comp pqxdhOps pqPrimIface (preparedM5SendTy :: .opt preparedM5SendTy :: Γ') r}
      {iF : Expr pqxdhOps Γ' .bool} {mstV : Var Γ' authM5StateTy} {xV : Var Γ' sendQTy}
      {ρ' : Env (embedCtx Γ')} {v : (embedTy r).denote},
      (ρ'.get (embedVar xV)).2.2.2.1.length ≠ (ρ'.get (embedVar xV)).2.2.2.2.length →
      InGsuppAP (.ite bE (.ret eRet)
        (.bind (prepareAuthM5SendHC false S F.K_on F.K_ro opk iF mstV xV)
          (.caseOpt (.var .zero) (.ret eNone) cSome))) ρ' v →
      v = (mapExpr eRet).eval ρ' ∨ v = (mapExpr eNone).eval (.cons none ρ') :=
    fun {r Γ' bE eRet eNone cSome iF mstV xV ρ' v} hne' hv => by
    rcases mem_gsuppAP_ite hv with ⟨_, ht⟩ | ⟨_, hf⟩
    · exact Or.inl (mem_gsupp_pure ht.mem)
    · obtain ⟨p?, hp?, hk⟩ := mem_gsuppAP_bind hf
      have hpN := prepareAuthM5SendHC_none_of_len_ne S F.K_on F.K_ro opk iF mstV xV ρ' hne' hp?
      rcases mem_gsuppAP_caseOpt hk with ⟨_, hn⟩ | ⟨_, hs', _⟩
      · exact Or.inr (by
          have h0 : p? = none := hpN
          rw [h0] at hn
          exact mem_gsupp_pure hn.mem)
      · have : p? = some _ := hs'
        rw [hpN] at this
        exact nomatch this
  have hBoth : ∀ {r buT : PT}
      {e5 : Expr pqxdhOps [idealShadowTy, sendQTy, m5CpaMetaTy, authM5StateTy,
        .prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy] buT}
      {bE : Expr pqxdhOps [buT, idealShadowTy, sendQTy, m5CpaMetaTy, authM5StateTy,
        .prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy] .bool}
      {eRet : Expr pqxdhOps [buT, idealShadowTy, sendQTy, m5CpaMetaTy, authM5StateTy,
        .prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy] r}
      {eNone : Expr pqxdhOps (.opt preparedM5SendTy :: buT :: idealShadowTy :: sendQTy ::
        m5CpaMetaTy :: authM5StateTy ::
        [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy]) r}
      {cSome : Comp pqxdhOps pqPrimIface (preparedM5SendTy :: .opt preparedM5SendTy :: buT ::
        idealShadowTy :: sendQTy :: m5CpaMetaTy :: authM5StateTy ::
        [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy]) r}
      {iF : Expr pqxdhOps [buT, idealShadowTy, sendQTy, m5CpaMetaTy, authM5StateTy,
        .prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy] .bool}
      {v : (embedTy r).denote},
      InGsuppAP
        (letV (.fst (.fst (.fst (.var .zero)))) fun mst =>
         letV (.snd (.fst (.fst (.var (.succ .zero))))) fun mt =>
         letV (.snd (.fst (.var (.succ (.succ .zero))))) fun x =>
         letV (.snd (.var (.succ (.succ (.succ .zero))))) fun sh =>
         letV e5 fun _ =>
         .ite bE (.ret eRet)
           (.bind (prepareAuthM5SendHC false S F.K_on F.K_ro opk iF mst x)
             (.caseOpt (.var .zero) (.ret eNone) cSome)))
        (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil) v →
      ∃ mst0 meta0 x0 sh0 bu0, mst0 = s.1.1.1 ∧ meta0 = s.1.2 ∧ x0 = xv ∧ sh0 = s.2 ∧
        let ρ' := Env.cons bu0 (.cons sh0 (.cons x0 (.cons meta0 (.cons mst0
          (.cons (t := embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy))
            (((s.1.1.1, s.1.2), xv), s.2) .nil)))))
        (v = (mapExpr eRet).eval ρ' ∨ v = (mapExpr eNone).eval (.cons none ρ')) :=
    fun {_ _ _ _ _ _ _ _ _} hv => by
    obtain ⟨mst0, hmst, hv⟩ := mem_gsuppAP_letV hv
    obtain ⟨meta0, hmeta, hv⟩ := mem_gsuppAP_letV hv
    obtain ⟨x0, hx0, hv⟩ := mem_gsuppAP_letV hv
    obtain ⟨sh0, hsh, hv⟩ := mem_gsuppAP_letV hv
    obtain ⟨bu0, _, hv⟩ := mem_gsuppAP_letV hv
    have hx0' : x0 = xv := hx0
    exact ⟨mst0, meta0, x0, sh0, bu0, hmst, hmeta, hx0, hsh,
      hNeBranch (by simpa [Env.get, embedVar, hx0'] using hne) hv⟩
  constructor
  · intro v hv
    dsimp only [m5CpaSendPreClosedHC, m5CpaSendPreHC] at hv
    obtain ⟨_, _, _, _, _, hmst', hmeta', _, hsh', hret | hret⟩ := hBoth hv
    all_goals exact ⟨_, hret, rfl, hmst', hsh', hIncSimp hmeta'⟩
  · intro v hv
    dsimp only [m5CpaSendPostClosedHC, m5CpaSendPostHC] at hv
    obtain ⟨_, _, _, _, _, hmst', hmeta', _, hsh', hret | hret⟩ := hBoth hv
    all_goals
      rw [hret]
      exact ⟨rfl, hmst', hsh', hIncSimp hmeta'⟩

private theorem mem_gsupp_wireEval_bind {Γ t u} {A : AnsPred pqAuthPrimIface}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ t} {k : Comp pqAtomicOps pqAuthPrimIface (t :: Γ) u}
    {ρ : Env Γ} {v : u.denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (.bind c k) ρ)) :
    ∃ x, x ∈ gsupp pqAuthPrimIface A (wireEval c ρ) ∧
      v ∈ gsupp pqAuthPrimIface A (wireEval k (.cons x ρ)) :=
  mem_gsupp_bind hv

private theorem mem_gsupp_wireEval_caseSum_inl {Γ a b c} {A : AnsPred pqAuthPrimIface}
    {e : Expr pqAtomicOps Γ (.sum a b)} {f : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) c}
    {g : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) c} {ρ : Env Γ} {u : a.denote} {v : c.denote}
    (he : e.eval ρ = .inl u)
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (.caseSum e f g) ρ)) :
    v ∈ gsupp pqAuthPrimIface A (wireEval f (.cons u ρ)) := by
  dsimp only [wireEval] at hv
  rwa [he] at hv

section IrredCpaHon
attribute [local irreducible] wireEval gsupp

private theorem cpa_recvArm_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : m5CpaShadowStHTy.denote} {t : AuthQuery S} (C : CpaCtx true S b w n k s t)
    (opk : Bool) (k' : Fin S.N_id) (j : Fin S.N_recv) (xv : authRecvQAtomicTy.denote) (msg : PreKeyMsg)
    (hTag : (∃ o, t = .recvOPK k' j o msg ∧ xv = (k'.val, (j.val, (o.val, preKeyMsgV msg)))) ∨
      (∃ l, t = .recvNoOPK k' j l msg ∧ xv = (k'.val, (j.val, (l.val, preKeyMsgV msg)))))
    (hFxv : ValFitsW w sEnc authRecvQAtomicTy xv) :
    let F := FK S b
    ∀ u ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (cpaM5RecvArmHC S F opk) (.cons xv (cpaEnv s t))),
      CpaHonP1 S b w k t u := by
  intro F
  have hn : n ≤ 2 ^ 20 := C.1.2.2.1
  have hN := authN0_ge32 b k
  have hFs := cpaCtx_hFs C
  have hF0 : EnvFitsW w sEnc (.cons (t := authRecvQAtomicTy) xv (cpaEnv s t)) := ⟨hFxv, cpaCtx_hF C⟩
  have hM17 : msg.aeadCt.length ≤ 116508 := by
    have henc : (BitCodec.encode t).length ≤ n := C.2.2.1
    rcases hTag with ⟨o, rfl, _⟩ | ⟨l, rfl, _⟩
    all_goals
      change (enc (_ : Nat) ++ enc k' ++ enc j ++ enc _ ++
        ((enc msg.hdr.ikAPk ++ enc msg.hdr.ekAPk ++ enc msg.hdr.spkId ++ enc msg.hdr.opkId? ++
          enc msg.hdr.pqspkId ++ enc msg.hdr.kemCt) ++ enc msg.ephAPk ++
          enc msg.pqRatchetMsg ++ enc msg.aeadCt)).length ≤ n at henc
      simp only [List.length_append, enc, encode_bytes_len] at henc
      omega
  have hCtx := cpaCtx_ctx C (M := msg.aeadCt.length) (by omega)
  have hSM := cpaCtx_hSM C (M := msg.aeadCt.length)
  obtain ⟨hCaps, hLits, hSm, _, _, hEvH, hEvShort⟩ := cpa_recv_certs S F opk hN
  have hRun : ∀ (xShp : RShp authRecvQAtomicTy) (outR : RShp authRespAtomicTy),
      SatW w msg.aeadCt.length (authN0 b k) xShp xv →
      checkHon1 (t := embedTy RSM5) (outR, cpaM5StShpH nNext)
        (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsRecv opk)
          (.cons (((cpaM5StShpH n0N, xShp), cpaIdealShpH n0N)) .nil)
          (rawPrimLift1 (m5CpaRecvClosedHC S F.K_on F.K_ro opk))) = true →
      (∀ r, SatW w msg.aeadCt.length (authN0 b k) outR r → RespFitR t (authRdec (projVal authRT r))) →
      ∀ u ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (cpaM5RecvArmHC S F opk) (.cons xv (cpaEnv s t))),
        CpaHonP1 S b w k t u := fun xShp outR hxv hEv hFit => by
    obtain ⟨_, hCore⟩ := cert_prim_hon1 hCtx hEv hCaps hSm hLits (.cons ((s.1.1.1, xv), s.2) .nil)
      ⟨⟨⟨hFs.1.1.1, hFxv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨hSM.1.1.1, hxv⟩, hSM.2⟩, trivial⟩
    exact (compOkAt_cpaRecv (isH := true) (b := b) (k := k) (opk := opk) hF0
      hSM (syncBody_hon_ok hCtx hN) hCore hFit).2.1
  rcases hTag with ⟨o, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  all_goals
    by_cases hkem : 165 ≤ msg.hdr.kemCt.length
    · exact hRun recvShH (respRecvOutH S)
        (authQueryRecvShpH_sat (w := w) (M := msg.aeadCt.length) (idx := 0) C.1.2.2.2.1 hN hn _
          (by
            first
            | exact Or.inl ⟨_, _, _, _, rfl, le_rfl⟩
            | exact Or.inr ⟨_, _, _, _, rfl, le_rfl⟩) C.2.2.1)
        hEvH fun _ => respRecvOutH_to_respFitR (by
          first
          | exact Or.inl ⟨_, _, _, _, rfl, hkem, le_rfl⟩
          | exact Or.inr ⟨_, _, _, _, rfl, hkem, le_rfl⟩)
    · exact hRun recvShShortH (respRecvShortKemOutH S)
        (authQueryRecvShortKemShpH_sat (w := w) (M := msg.aeadCt.length) (idx := 0)
          C.1.2.2.2.1 hN hn _
          (by
            first
            | exact Or.inl ⟨_, _, _, _, rfl, by omega⟩
            | exact Or.inr ⟨_, _, _, _, rfl, by omega⟩) C.2.2.1)
        hEvShort fun _ => respRecvShortKemOutH_to_respFitR (q := _)

section SendHonNeWrap
attribute [local irreducible] m5CpaSendPostClosedHC m5CpaSendPreClosedHC

private theorem cpa_sendBoth_hon_ne {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : m5CpaShadowStHTy.denote} {t : AuthQuery S} (C : CpaCtx true S b w n k s t)
    (opk : Bool) (u' : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (xv : authSendQAtomicTy.denote) (hmEq : m0.length ≠ m1.length)
    (hTag : (∃ i, t = .sendOPK u' i bu m0 m1 ∧ xv = (u'.val, (i.val, (bundleV bu, (m0, m1))))) ∨
      (∃ i, t = .sendNoOPK u' i bu m0 m1 ∧ xv = (u'.val, (i.val, (bundleV bu, (m0, m1))))))
    (hFxv : ValFitsW w sEnc authSendQAtomicTy xv) :
    let F := FK S b
    let ρ := Env.cons xv (cpaEnv s t)
    (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (cpaM5SendPostArmHC S F opk) ρ),
      CpaHonP1 S b w k t v) ∧
    (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (cpaM5SendPreArmHC S F opk) ρ),
      Sum.elim (CpaHonP1 S b w k t) (CpaHonP2 S b w n k t) v) := by
  intro F ρ
  have hN := authN0_ge32 b k
  have hCtx0 := cpaCtx_ctx C (Nat.zero_le _)
  have hFs := cpaCtx_hFs C
  have hNe := m5CpaSend_hon_ne (S := S) (F := F) (xv := xv) opk
    (by
      rcases hTag with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      all_goals exact hmEq) C.2.2.2
  have hNoneFit : RespFitR t (authRdec (projVal authRT
      (aNoneAtomicE.eval (.cons (t := (.unit : AtT)) () .nil)))) := by
    rcases hTag with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    all_goals simp [RespFitR, authRdec, projVal, aNoneAtomicE, Expr.eval]
  have hMstNext : SatW w 0 (authN0 b k) (m5StShp true nNext) s.1.1.1 :=
    sat_rshp_le (cpaSt_props true).2.2.2.2.2.2.2.2.2 C.2.2.2.1.1.1
  have hShNext : SatW w 0 (authN0 b k) (idealShp true nNext) s.2 :=
    sat_rshp_to_next_noM (cpaSt_props true).2.2.2.2.2.1 (cpaSt_props true).2.2.2.2.2.2.1 C.2.2.2.2
  have hSyncOut : ∀ {Γ : List AtT} (ρ' : Env Γ) (rsmE : Expr pqAtomicOps Γ (embedTy RSM5))
      (roE : Expr pqAtomicOps Γ roBothAvlTy) {mV shV},
      EnvFitsW w sEnc ρ' → exprFitsW w sEnc rsmE ρ' → exprFitsW w sEnc roE ρ' →
      exprWork (pqPrimHonestSiteD w).f rsmE ρ' = 0 → exprWork (pqPrimHonestSiteD w).f roE ρ' = 0 →
      (rsmE.eval ρ').1 = aNoneAtomicE.eval (.cons (t := (.unit : AtT)) () .nil) →
      (rsmE.eval ρ').2 = s.1.1.1 → roE.eval ρ' = s.1.1.2 →
      shV = s.2 → SatW w 0 (authN0 b k) (cpaMetaShp nNext) mV →
      ∀ p ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (syncM5ShadowRespC F.K_cap rsmE roE) ρ'),
        CpaHonP1 S b w k t (p.1, ((p.2, mV), shV)) :=
    fun ρ' rsmE roE _ _ hF' hrsmF hroF hrsmW hroW h1 h2 hro h3 h4 =>
      (compOkAt_syncRet (isH := true) (R := fun r => RespFitR t (authRdec (projVal authRT r)))
        (syncBody_hon_ok hCtx0 hN) ρ' hF' rsmE roE hrsmF hroF hrsmW hroW
        (h1.symm ▸ hNoneFit) (h2.symm ▸ hMstNext) (hro.symm ▸ C.2.2.2.1.1.2) h4 (h3.symm ▸ hShNext)).2.1
  constructor
  · intro v hv
    unfold cpaM5SendPostArmHC at hv
    obtain ⟨z, hz, q, hq1, hvEq⟩ := mem_gsupp_shadowBindC _ _ xv s.1 s.2 _ hv
    obtain ⟨p, hpg, hqp⟩ := mem_gsupp_wireEval_bind hq1
    cases mem_gsupp_wireEval_ret hqp
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hNe.2 z (mem_gsupp_liftM5Comp1 _ _ hz)
    have hFz1 : ValFitsW w sEnc (embedTy m5CpaResLegTy) z.1 :=
      ⟨⟨hr1.symm ▸ trivial, hr2.symm ▸ hFs.1.1.1⟩, valFitsW_of_sat_rshp hCtx0 (by krfl) hr4⟩
    rw [hvEq]
    exact hSyncOut
      (.cons (t := embedTy m5CpaResLegTy) z.1 (.cons xv (.cons s.1 (.cons ((authCodec S).qenc t) .nil))))
      (.fst .v0) (.snd (.fst .v2)) ⟨hFz1, hFxv, hFs.1, cpaCtx_hFq C, trivial⟩ trivial trivial rfl
      rfl hr1 hr2 rfl hr3 hr4 p hpg
  · intro v hv
    unfold cpaM5SendPreArmHC at hv
    obtain ⟨z, hz, hvz⟩ := mem_gsupp_wireEval_bind hv
    obtain ⟨u, rfl, h1, h2, h3, h4⟩ := hNe.1 z (mem_gsupp_liftM5Comp1 _ _ hz)
    obtain ⟨p, hpg, hvp⟩ := mem_gsupp_wireEval_bind (mem_gsupp_wireEval_caseSum_inl (e := .v0) rfl hvz)
    cases mem_gsupp_wireEval_ret hvp
    have hFu : ValFitsW w sEnc (embedTy m5CpaResLegHTy) u :=
      ⟨⟨⟨h1.symm ▸ trivial, h2.symm ▸ hFs.1.1.1⟩, valFitsW_of_sat_rshp hCtx0 (by krfl) h4⟩,
        h3.symm ▸ hFs.2⟩
    exact hSyncOut (.cons u (.cons (t := embedTy m5CpaPreLegHTy) (.inl u) ρ))
      (.fst (.fst .v0)) (.snd (.fst (.fst .v3))) ⟨hFu, hFu, hFxv, cpaCtx_hF C⟩
      trivial trivial rfl rfl h1 h2 rfl h3 h4 p hpg

end SendHonNeWrap

private theorem cpa_sendBoth_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : m5CpaShadowStHTy.denote} {t : AuthQuery S} (C : CpaCtx true S b w n k s t)
    (opk : Bool) (u' : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (xv : authSendQAtomicTy.denote)
    (hTag : (∃ i, t = .sendOPK u' i bu m0 m1 ∧ xv = (u'.val, (i.val, (bundleV bu, (m0, m1))))) ∨
      (∃ i, t = .sendNoOPK u' i bu m0 m1 ∧ xv = (u'.val, (i.val, (bundleV bu, (m0, m1))))))
    (hFxv : ValFitsW w sEnc authSendQAtomicTy xv) :
    let F := FK S b
    let ρ := Env.cons xv (cpaEnv s t)
    (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (cpaM5SendPostArmHC S F opk) ρ),
      CpaHonP1 S b w k t v) ∧
    (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (cpaM5SendPreArmHC S F opk) ρ),
      Sum.elim (CpaHonP1 S b w k t) (CpaHonP2 S b w n k t) v) := by
  intro F ρ
  have hn : n ≤ 2 ^ 20 := C.1.2.2.1
  have hN := authN0_ge32 b k
  have hFs := cpaCtx_hFs C
  have hF0 : EnvFitsW w sEnc ρ := ⟨hFxv, cpaCtx_hF C⟩
  by_cases hmEq : m0.length = m1.length
  · have hlen := cpa_sendQ_len_le C.2.2.1
    have ⟨hM, htEx, hxv⟩ : m0.length ≤ n / 9 ∧
        ((∃ u'' i' bu' m0' m1',
            t = .sendOPK u'' i' bu' m0' m1' ∧ m0'.length = m0.length ∧ m1'.length = m0.length) ∨
         (∃ u'' i' bu' m0' m1',
            t = .sendNoOPK u'' i' bu' m0' m1' ∧ m0'.length = m0.length ∧ m1'.length = m0.length)) ∧
        SatW w m0.length (authN0 b k) sendShH xv := by
      rcases hTag with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
      · exact ⟨(hlen.1 _ _ _ _ _ rfl).1, Or.inl ⟨u', i, bu, m0, m1, rfl, rfl, hmEq.symm⟩,
          authQuerySendShpH_sat (w := w) (M := m0.length) (idx := 0) C.1.2.2.2.1 hN hn _
            (Or.inl ⟨u', i, bu, m0, m1, rfl, le_rfl, hmEq.ge⟩) C.2.2.1⟩
      · exact ⟨(hlen.2 _ _ _ _ _ rfl).1, Or.inr ⟨u', i, bu, m0, m1, rfl, rfl, hmEq.symm⟩,
          authQuerySendShpH_sat (w := w) (M := m0.length) (idx := 0) C.1.2.2.2.1 hN hn _
            (Or.inr ⟨u', i, bu, m0, m1, rfl, le_rfl, hmEq.ge⟩) C.2.2.1⟩
    have hM17 : m0.length ≤ 116508 := by clear * - hM hn; omega
    have hCtx := cpaCtx_ctx C (M := m0.length) (by clear * - hM17; omega)
    have hSM := cpaCtx_hSM C (M := m0.length)
    have hSm := tagsSmall_of_smallB (N0 := authN0 b k) (by clear * - hN; omega) tsSend rfl
    obtain ⟨⟨hPreC, hPreL, _, _, hPreH⟩, ⟨hPostC, hPostL, _, _, hPostH⟩⟩ := cpa_send_certs S F opk hN
    have hEnvF : EnvFitsW w sEnc
        (.cons (t := embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy))
          (((s.1.1.1, s.1.2), xv), s.2) .nil) :=
      ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
    obtain ⟨_, hCorePost⟩ := cert_prim_hon1 hCtx hPostH hPostC hSm hPostL _ hEnvF
      ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxv⟩, hSM.2⟩, trivial⟩
    obtain ⟨_, hCorePre⟩ := cert_prim_hon1 hCtx hPreH hPreC hSm hPreL _ hEnvF
      ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxv⟩, hSM.2⟩, trivial⟩
    exact ⟨(compOkAt_cpaSendPost (isH := true) (b := b) (k := k) (opk := opk)
        hF0 hSM.1.1.2 (syncBody_hon_ok hCtx hN) hCorePost
        (fun _ => respSendOutH_to_respFitR htEx)).2.1,
      (compOkAt_cpaSendPre (isH := true) (b := b) (k := k) (opk := opk)
        hF0 hSM.1.1.2 (syncBody_hon_ok hCtx hN) hCorePre
        (fun _ => respSendOutH_to_respFitR htEx)
        (fun ch pv hch hpv => by
          have hc0 : ch.2.1.length ≤ m0.length := by
            have h0 : ch.2.1.length ≤ linOfM.eval m0.length := hch.2.1.1
            simp only [linOfM, LinB.eval] at h0
            clear * - h0; omega
          have hc1 : ch.2.2.length ≤ m0.length := by
            have h1 : ch.2.2.length ≤ linOfM.eval m0.length := hch.2.2.1
            simp only [linOfM, LinB.eval] at h1
            clear * - h1; omega
          exact ⟨⟨show 9 * ch.2.1.length ≤ n by clear * - hc0 hM; omega,
              show 9 * ch.2.2.length ≤ n by clear * - hc1 hM; omega⟩,
            m0.length, hM17, htEx, hc0, hc1,
            sat_rshp_step_sameM (cpaPay_props true).2 (authN0_succ b k).le hpv,
            sat_rshp_mono_noM (cpaSt_props true).2.1 (authN0_mono_succ b k) C.2.2.2⟩)).2.1⟩
  · exact cpa_sendBoth_hon_ne C opk u' bu m0 m1 xv hmEq hTag hFxv

private theorem cpa_step_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaSt true n0N) s) :
    let hw0 := hw0OfSide hs
    let ρ := Env.cons s (.cons ((authCodec S).qenc t) .nil)
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
        (wireEval (canonAuCpaM5R2 S b w hw0).handlePost ρ), CpaHonP1 S b w k t v) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
        (wireEval (canonAuCpaM5R2 S b w hw0).handlePre ρ),
      Sum.elim (CpaHonP1 S b w k t) (CpaHonP2 S b w n k t) v) := by
  intro hw0 ρ
  let P1 := CpaHonP1 S b w k t
  let P2 := CpaHonP2 S b w n k t
  change (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
      (wireEval (reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost)) ρ), P1 v) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
      (wireEval (reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre)) ρ), Sum.elim P1 P2 v)
  have C : CpaCtx true S b w n k s t := ⟨hs, hk, hq, hS⟩
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hN := authN0_ge32 b k
  let F := FK S b
  have hBaseH : ∀ {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
      (argShp : RShp (embedTy arg)) (ts : List FuelTag),
      checkHon2 (t1 := embedTy authRespTy) (t2 := embedTy authM5StateTy) (respBaseOutH S) (m5StShpH nNext)
        (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts (.cons (m5StShpH n0N, argShp) .nil)
          (cpaBaseC step)) = true →
      CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC step)) ts → TagsSmall (authN0 b k) ts →
      CompNatLitsOk pqAuthPrimIface (authN0 b k) (AuthAtomicSmpOk (authN0 b k)) (cpaBaseC step) →
      ∀ (av : (embedTy arg).denote), ValFitsW w sEnc (embedTy arg) av →
        SatW w 0 (authN0 b k) argShp av →
        ∀ u ∈ gsupp pqAuthPrimIface HonestPrimAnsR
            (wireEval (shadowArmC (sh := shA) (cpaM5BaseArmC step)) (.cons av ρ)), P1 u :=
    fun step argShp ts hH hCp hSm hL av hFv ha => by
      obtain ⟨_, hCore⟩ := cert_prim_hon2 (cpaCtx_ctx C (Nat.zero_le _)) hH hCp hSm hL
        (.cons (s.1.1.1, av) .nil) ⟨⟨(cpaCtx_hFs C).1.1.1, hFv⟩, trivial⟩
        ⟨⟨cpaM5StH_to_m5StH0 hS.1.1.1, ha⟩, trivial⟩
      exact (compOkAt_cpaBaseArm step av s (.cons ((authCodec S).qenc t) .nil) hCore ⟨hFv, cpaCtx_hF C⟩
        fun _ hy => ⟨respBaseOutH_to_respFitR (q := t) hy.1,
          cpaSt_step_keepMst (m5StH0_to_cpaM5StH hy.2) hS⟩).2.1
  let isBaseQ : AuthQuery S → Prop := fun q =>
    match q with
    | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => False
    | _ => True
  have hBaseQ : ∀ (t' : AuthQuery S), t = t' → isBaseQ t' →
      SatW w 0 (authN0 b k) (authQueryBaseShpH S) ((authCodec S).qenc t') :=
    fun t' ht hne => authQueryBaseShpH_sat (w := w) (M := 0) (idx := 0) hs.2.2.2.1 hN hn t'
      ⟨fun _ _ _ _ _ he => cast (congrArg isBaseQ he) hne,
       fun _ _ _ _ _ he => cast (congrArg isBaseQ he) hne⟩
      ⟨fun _ _ _ _ he => cast (congrArg isBaseQ he) hne,
       fun _ _ _ _ he => cast (congrArg isBaseQ he) hne⟩ (ht ▸ hq)
  have hSm1 := tagsSmall_of_smallB (N0 := authN0 b k) (by omega) [o1] rfl
  have hSm2 := tagsSmall_of_smallB (N0 := authN0 b k) (by omega) [o1, o1] rfl
  obtain ⟨hBInit, hBCorr, hBSpk, hBOpk, hBReg⟩ := cpa_base_static F (N0 := authN0 b k) (by omega)
  have hRaw :
      (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (aeadCpaM5_1KeyKindProgH S b).handlePost ρ), P1 v) ∧
      (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (aeadCpaM5_1KeyKindProgH S b).handlePre ρ),
        Sum.elim P1 P2 v) := by
    dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC, cpaM5KindHandlePreHC, cpaM5WrapInlH]
    refine gsupp_dispatchAuthQ_prePost _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t P1 P2
      (fun u ht => by
        subst ht
        exact hBaseH (fun mst u => m5InitPrin1KeyB false F.K_on mst u) NatB.ofN [o1]
          (by cpa_eval eval_m5InitPrin_hon false F.K_on S) hBInit.1 hSm1 hBInit.2 u.val (cpaCtx_hFq C)
          (hBaseQ _ rfl trivial))
      (fun u ht => by
        subst ht
        exact hBaseH (fun mst u => m5CorruptB false F.K_on mst u) NatB.ofN [o1, o1]
          (by cpa_eval eval_m5Corrupt_hon false F.K_on S) hBCorr.1 hSm2 hBCorr.2.1 u.val (cpaCtx_hFq C)
          (hBaseQ _ rfl trivial))
      (fun u j ht => by
        subst ht
        exact hBaseH (fun mst x => m5GenSpkB false F.K_on mst x) (NatB.ofN, NatB.ofN) [o1, o1]
          (by cpa_eval eval_m5GenSpk_hon false F.K_on S) hBSpk.1 hSm2 hBSpk.2 (u.val, j.val)
          (cpaCtx_hFq C) (hBaseQ _ rfl trivial))
      (fun u j o ht => by
        subst ht
        exact hBaseH (fun mst x => m5GenOpkB false F.K_on mst x) (NatB.ofN, (NatB.ofN, NatB.ofN)) [o1]
          (by cpa_eval eval_m5GenOpk_hon false F.K_on S) hBOpk.1 hSm1 hBOpk.2
          (u.val, (j.val, o.val)) (cpaCtx_hFq C) (hBaseQ _ rfl trivial))
      (fun u' i bu m0 m1 ht => by
        subst ht
        exact cpa_sendBoth_hon C true u' bu m0 m1 _ (Or.inl ⟨i, rfl, rfl⟩) (cpaCtx_hFq C))
      (fun u' i bu m0 m1 ht => by
        subst ht
        exact cpa_sendBoth_hon C false u' bu m0 m1 _ (Or.inr ⟨i, rfl, rfl⟩) (cpaCtx_hFq C))
      (fun k' j o msg ht => by
        subst ht
        exact cpa_recvArm_hon C true k' j _ msg (Or.inl ⟨o, rfl, rfl⟩) (cpaCtx_hFq C))
      (fun k' j l msg ht => by
        subst ht
        exact cpa_recvArm_hon C false k' j _ msg (Or.inr ⟨l, rfl, rfl⟩) (cpaCtx_hFq C))
      (fun sec ht => by
        subst ht
        exact (cpa_roArm_both C false rfl sec (cpaCtx_hFq C)
          (authQueryOffShpC_sat (w := w) (M := 0) (idx := 0) (N0 := authN0 b k) hn _ rfl hq)).2 rfl)
      (fun rk dh ht => by
        subst ht
        exact (cpa_roArm_both C true rfl (rk, dh) (cpaCtx_hFq C)
          (authQueryOffShpC_sat (w := w) (M := 0) (idx := 0) (N0 := authN0 b k) hn _ rfl hq)).2 rfl)
      (fun ht =>
        have hP : P1 (aNoneAtomicE.eval (.cons (t := (.unit : AtT)) () .nil), s) :=
          ⟨by simp [ht, RespFitR, authRdec, projVal, aNoneAtomicE, Expr.eval],
           sat_rshp_mono_noM (cpaSt_props true).2.1 (authN0_mono_succ b k) hS⟩
        ⟨fun _ hv => (mem_gsupp_wireEval_ret hv).symm ▸ hP,
         fun _ hv => (mem_gsupp_wireEval_ret hv).symm ▸ hP⟩)
      (fun sk ht => by
        subst ht
        exact hBaseH (fun mst sk => m5RegisterB false mst sk) bMaxM []
          (by cpa_eval eval_m5Register_hon false S) hBReg.1 trivial hBReg.2 sk (cpaCtx_hFq C)
          (hBaseQ _ rfl trivial))
  exact ⟨gsupp_canonAuthPrimC_reSamp_honest hw0 _ (cpa_inRange_all S b).2.2.2.2.1 hRaw.1,
    gsupp_canonAuthPrimC_reSamp_honest hw0 _ (cpa_inRange_all S b).2.1 hRaw.2⟩

end IrredCpaHon

/-! ## §3. Cumulative Heap Schedule, Offline `costAtS`, Step Fuel, & Strict Challenge Decoder -/

private def auCpaDelta (S : Setup) (b : QueryBudget) (n : ℕ) (k : Fin 2) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (authM5CpaSplitNums S b) k

private def auCpaHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

private def auCpaHp1 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  pqCanonHB w (authNIO n) +
    ((70 * (authNIO n + 1) + 30000) + (35 * (canonAuCpaM5R2 S b w hw0).init.cost + 1000000000)) +
    c0 * auCpaDelta S b n 0 + c1 * auCpaDelta S b n 1

private def auCpaHpCD (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auCpaHp1 S b w hw0 n c0 c1 + (30000 + (35 * (canonAuCpaM5R2 S b w hw0).chDone.cost + 1000000000))

private def auCpaHp2 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auCpaHp1 S b w hw0 n c0 c1 +
    ((70 * (authNIO n + 1) + 30000) + (35 * (canonAuCpaM5R2 S b w hw0).resume.cost + authM5CpaXR n))

private def auCpaDeltaFin (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * (canonAuCpaM5R2 S b w hw0).finish.cost + authM5CpaXF b n)

section IrredCpaHp
attribute [local irreducible] canonAuCpaM5R2 aeadCpaM5_1KeyKindProgH

private theorem nat_hp2_split {hB tI tC tR p0 p1 tF hM : ℕ}
    (h : hB + tI + tC + tR + p0 + p1 + tF ≤ hM) :
    hB + tI + p0 + p1 + tC + tF ≤ hM ∧ hB + tI + p0 + p1 + tR + tF ≤ hM := by omega

private theorem auCpaHp_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let hw0 := hw0OfSide hs
    auCpaHpCD S b w hw0 n c0 c1 + auCpaDeltaFin S b w hw0 n ≤ auCpaHm S b n ∧
    auCpaHp2 S b w hw0 n c0 c1 + auCpaDeltaFin S b w hw0 n ≤ auCpaHm S b n := by
  intro hw0
  have h := canonAuCpaM5_hp_le_hm S b (n := n) hw0
    (q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2) hc0 hc1
  dsimp only [auCpaHpCD, auCpaHp2, auCpaHp1, auCpaDeltaFin, auCpaDelta, auCpaHm, authM5CpaXR,
    pqCanon2Hp, pqCanon2HpRes] at h ⊢
  exact nat_hp2_split h

end IrredCpaHp

private theorem cpa_valFitsW_y {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {y : Option Bytes}
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    ValFitsW w sEnc (.opt (PB authMaxWireLen) : AtT) y := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hs.2.2.2.2
  have hF : Fits w (authNIO n) := by
    unfold canonSpace at hsp
    unfold Fits
    omega
  exact valFitsW_of_layNoNat (optPbLay authMaxWireLen) rfl y
    (fits_mono (by
      rw [optPb_layEnc]
      exact hy) hF)

private theorem lay_ndesSlopeTD_le {t : AtT} (L : Lay t) {w nIO len : ℕ}
    (hs : laySlope L + 2 ≤ 70) (hc : layConst L ≤ 29000) (hw192 : w ≤ 192) (hlen : len ≤ nIO + 1) :
    ndesSlopeTD L w len ≤ 70 * (nIO + 1) + 30000 := by
  have hm := Nat.mul_le_mul hs hlen
  simp only [ndesSlopeTD]
  omega

private theorem boolLay_ndesSlopeTD_le {w : ℕ} (hw192 : w ≤ 192) (bv : Bool) :
    ndesSlopeTD boolLay w (BitCodec.encode bv).length ≤ 30000 := by
  have hlen : (BitCodec.encode bv).length = 1 := by
    cases bv
    all_goals rfl
  rw [hlen]
  simp only [boolLay, ndesSlopeTD, laySlope, layConst]
  omega

private theorem cpaChSer_time_le (w : ℕ) (a b c : ℕ+) (x : Bytes × Bytes × Bytes) :
    (pbTripleSer w a b c [true]).time x ≤ 48 * (BitCodec.encode x).length + 270 := by
  rw [← pbTripleSer_bits w a b c [true] x]
  simpa [pbTripleSer, tyNodes] using flatSer_time_bits_le (S := pqAtomicSig) (w := w) regLen_ge13
    (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩ [true] x

private theorem lawful_cpaCh : LawfulBitCodec (Bytes × Bytes × Bytes) :=
  lawfulBitCodec_prod lawful_bytes (lawfulBitCodec_prod lawful_bytes lawful_bytes)

private noncomputable def cpaImpossibleCh : Bytes × Bytes × Bytes :=
  (List.replicate 12000001 0, [], [])

private noncomputable def cpaStrictDecCh (S : Setup) (bs : List Bool) : Bytes × Bytes × Bytes :=
  match (cpaWire (authGame S)).cCh.decode bs with
  | some (c, _) => c
  | none => cpaImpossibleCh

private theorem cpaStrictDecCh_encode (S : Setup) (c : Bytes × Bytes × Bytes) :
    cpaStrictDecCh S (BitCodec.encode c) = c := by
  unfold cpaStrictDecCh
  have hd : (cpaWire (authGame S)).cCh.decode (BitCodec.encode c) = some (c, []) := by
    change BitCodec.decode (BitCodec.encode c) = some (c, [])
    simpa only [List.append_nil] using lawful_cpaCh c []
  rw [hd]

private theorem cpaCh_decode_some_of_strictDec (S : Setup) {bs : List Bool}
    {c : Bytes × Bytes × Bytes} (hEq : cpaStrictDecCh S bs = c)
    (hlen : (BitCodec.encode c).length ≤ 12000000) :
    ∃ tail, (cpaWire (authGame S)).cCh.decode bs = some (c, tail) := by
  unfold cpaStrictDecCh at hEq
  rcases hd : (cpaWire (authGame S)).cCh.decode bs with _ | ⟨c', tail⟩
  · simp only [hd] at hEq
    subst hEq
    rw [encode_prod_length] at hlen
    have h1 : (BitCodec.encode cpaImpossibleCh.1).length = 9 * 12000001 + 1 := by
      simpa only [cpaImpossibleCh, List.length_replicate] using
        bytes_encode_length (List.replicate 12000001 (0 : UInt8))
    rw [h1] at hlen
    omega
  · simp only [hd] at hEq
    subst hEq
    exact ⟨tail, rfl⟩

private theorem cpaM5TS_all_le_max (n : ℕ) :
    let nIO := authNIO n
    10000 ≤ pqCanonTSMax nIO ∧ 150000 ≤ pqCanonTSMax nIO ∧
    (30 * (nIO + 1) + 40000000) ≤ pqCanonTSMax nIO ∧
    (26 * (n + 1) + 3400000000) ≤ pqCanonTSMax nIO ∧
    (26 * (nIO + 1) + 3400000000) ≤ pqCanonTSMax nIO := by
  have hn := authNIO_ge_n n
  unfold pqCanonTSMax
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem cpa_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : m5CpaShadowStHTy.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (authM5CpaSplitNums S b).cOff ∧
    35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (authM5CpaSplitNums S b).cOff := by
  let F := FK S b
  let ρ : Env [m5CpaShadowStHTy, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  have hOffEq : (aeadCpaM5_1KeyKindProgH_splitCert S b).cOff = (authM5CpaSplitNums S b).cOff :=
    congrArg ArmSplitNums.cOff (authM5CpaSplitNums_eq S b)
  refine ⟨Nat.mul_le_mul_left 35
            (le_trans (le_of_eq ((costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0) _ ρ).trans ?_))
              (hOffEq ▸ (aeadCpaM5_1KeyKindProgH_splitCert S b).pre_off_le st t h1)),
          Nat.mul_le_mul_left 35
            (le_trans (le_of_eq ((costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0) _ ρ).trans ?_))
              (hOffEq ▸ (aeadCpaM5_1KeyKindProgH_splitCert S b).post_off_le st t h1))⟩
  · dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
    exact prim_dispatch_canonPrim_costAtS_off st t h1 _ _ _ _ _ _ _ _ _ _ _ _
      (cpa_ro_wrap_noQ false F.K_cap) (cpa_ro_wrap_noQ true F.K_cap)
  · dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
    exact prim_dispatch_canonPrim_costAtS_off st t h1 _ _ _ _ _ _ _ _ _ _ _ _
      (cpa_ro_noQ false F.K_cap) (cpa_ro_noQ true F.K_cap)

private def cpaTB (S : Setup) (b : QueryBudget) (n hCost : ℕ) (t : AuthQuery S) : ℕ :=
  if (authGame S).kind t = 0 then
    min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10725 * (authM5CpaSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
  else
    min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10035 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000)

private def cpaTS {S : Setup} (n : ℕ) (t : AuthQuery S) : ℕ :=
  if (authGame S).kind t = 0 then 26 * (n + 1) + 3400000000 else 150000

section IrredCpaSched
attribute [local irreducible] canonAuCpaM5R2 aeadCpaM5_1KeyKindProgH authM5CpaSplitNums

private theorem auCpa_stepSched {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (rem : Fin 2 → ℕ) (kk : Fin 2) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (t : AuthQuery S) (hk : (authGame S).kind t = kk.val) (hCost cAdd : ℕ) (hcAdd : cAdd ≤ 15)
    (cAt xVal : ℕ) (hUnif : cAt ≤ hCost)
    (hOn : (authGame S).kind t = 0 → 35 * cAt ≤ 1575 * (authM5CpaSplitNums S b).cOn)
    (hOff : authQueryKind t = 1 → 35 * cAt ≤ 35 * (authM5CpaSplitNums S b).cOff)
    (hX : xVal ≤ if (authGame S).kind t = 0 then cpaOnWorkBound S b n else cpaOffWorkBound S b n) :
    let tD := 70 * (n + 1) + 30000
    let tB := cpaTB S b n hCost t
    let tS := cpaTS n t
    tS ≤ pqCanonTSMax (authNIO n) ∧
    35 * cAt + xVal ≤ tB ∧
    ((tD + 5) + tB + (cAdd + (2 + 2 * tS)) + 1 ≤
      stepFuel w ((tD + 5) + (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (cAdd + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1) (authM5CpaKs S b n) (authGame S) t) ∧
    (auCpaHp1 S b w hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) + (tD + tB + 2) ≤
      auCpaHp1 S b w hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
        (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1)) ∧
    (auCpaHp2 S b w hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) + (tD + tB) ≤
      auCpaHp2 S b w hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
        (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1)) := by
  intro tD tB tS
  obtain ⟨_, _, _, hU0, hU1⟩ := kStep_upd b rem kk hrem hr0 hr1
  have hts0 := cpaM5TS_all_le_max n
  have hu := Nat.mul_le_mul_left 35 hUnif
  have hKBounds :
      tS ≤ pqCanonTSMax (authNIO n) ∧ 35 * cAt + xVal ≤ tB ∧
      tB ≤ 35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)) ∧
      tS ≤ 26 * (n + 1) + 3400000000 ∧
      (tD + 5) + tB + (cAdd + (2 + 2 * tS)) + 1 ≤
        (authM5CpaKs S b n).getD ((authGame S).kind t)
          ((tD + 5) + (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
            (cAdd + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1) ∧
      tD + tB + 2 ≤ auCpaDelta S b n kk := by
    by_cases hkk : kk = 0
    · subst hkk
      have h0 : (authGame S).kind t = 0 := hk
      have hc := hOn h0
      simp only [h0, ↓reduceIte, cpaOnWorkBound] at hX
      have h1 := le_trans hX (Nat.min_le_left _ _)
      have h2 := le_trans hX (Nat.min_le_right _ _)
      have htB : tB = min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10725 * (authM5CpaSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)) := by
        dsimp only [tB, cpaTB]
        simp only [h0, ↓reduceIte]
      have htS : tS = 26 * (n + 1) + 3400000000 := by
        dsimp only [tS, cpaTS]
        simp only [h0, ↓reduceIte]
      have hb1 := htB ▸ Nat.min_le_left _ _
      have hb2 := htB ▸ Nat.min_le_right _ _
      refine ⟨htS ▸ hts0.2.2.2.1, htB ▸ le_min (by omega) (by omega), hb1, htS ▸ le_rfl, ?_, ?_⟩
      · rw [htS, h0]
        dsimp only [authM5CpaKs, pqCanonKindList, tD]
        simp only [List.getD_cons_zero]
        clear * - hb2 hcAdd
        omega
      · dsimp only [auCpaDelta, pqCanonDelta, tD]
        clear * - hb2
        omega
    · obtain rfl := fin2_eq_one_of_ne_zero hkk
      have h0ne : (authGame S).kind t ≠ 0 := by
        rw [hk]
        decide
      have hc := hOff (Fin.ext ((authGame_kind_eq t).symm.trans hk))
      simp only [h0ne, ↓reduceIte, cpaOffWorkBound] at hX
      have h1 := le_trans hX (Nat.min_le_left _ _)
      have h2 := le_trans hX (Nat.min_le_right _ _)
      have htB : tB = min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10035 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000) := by
        dsimp only [tB, cpaTB]
        simp only [h0ne, ↓reduceIte]
      have htS : tS = 150000 := by
        dsimp only [tS, cpaTS]
        simp only [h0ne, ↓reduceIte]
      have hb1 := htB ▸ Nat.min_le_left _ _
      have hb2 := htB ▸ Nat.min_le_right _ _
      refine ⟨htS ▸ hts0.2.1, htB ▸ le_min (by omega) (by omega), hb1,
        by
          rw [htS]
          omega,
        ?_, ?_⟩
      · rw [htS, hk, Fin.val_one]
        dsimp only [authM5CpaKs, pqCanonKindList, tD]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        clear * - hb2 hcAdd
        omega
      · dsimp only [auCpaDelta, pqCanonDelta, tD]
        clear * - hb2
        omega
  obtain ⟨hts, hcw, hb1, htsP, hK, hD⟩ := hKBounds
  have hD1Step : ∀ (base : ℕ),
      base + (authKindCounts b 0 - rem 0) * auCpaDelta S b n 0 +
          (authKindCounts b 1 - rem 1) * auCpaDelta S b n 1 + (tD + tB + 2) ≤
        base + (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0) * auCpaDelta S b n 0 +
          (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1) * auCpaDelta S b n 1 :=
    fun base => by
      by_cases h0 : kk = 0
      · subst h0
        obtain ⟨_, _, e0, e1⟩ := hU0 rfl
        rw [e0, e1, Nat.add_mul, Nat.one_mul]
        clear * - hD
        omega
      · obtain rfl := fin2_eq_one_of_ne_zero h0
        obtain ⟨e0, e1⟩ := hU1 rfl
        rw [e0, e1, Nat.add_mul, Nat.one_mul]
        clear * - hD
        omega
  have hD1 : auCpaHp1 S b w hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) +
        (tD + tB + 2) ≤
      auCpaHp1 S b w hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
        (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1) :=
    hD1Step (pqCanonHB w (authNIO n) +
      ((70 * (authNIO n + 1) + 30000) + (35 * (canonAuCpaM5R2 S b w hw0).init.cost + 1000000000)))
  have hD2Lift : ∀ (a a' r : ℕ), a + (tD + tB + 2) ≤ a' → (a + r) + (tD + tB) ≤ a' + r :=
    fun _ _ _ h => by
      clear * - h
      omega
  refine ⟨hts, hcw, le_min (by
      clear * - hb1 htsP
      omega) (hK.trans (Nat.le_add_right _ _)), hD1, hD2Lift _ _ _ hD1⟩

end IrredCpaSched

private theorem cpaIn2Honest_encode_le_authNIO {S : Setup} {n : ℕ} {ch : Bytes × Bytes × Bytes}
    (hch : cpaChOK n ch) {c? : Option Bytes} (hc : CpaIn₂Honest ch c?) :
    ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n := by
  have h18 : n + 2 ^ 18 ≤ authNIO n := le_max_left _ _
  cases c? with
  | none =>
      change (1 : ℕ) ≤ authNIO n
      omega
  | some ct =>
      have := hc ct rfl
      obtain ⟨hc1, hc2⟩ := hch
      change (BitCodec.encode ct).length + 1 ≤ authNIO n
      rw [encode_bytes_len ct]
      omega

/-! ## §4. `Auth2StagePack`, `Auth2StageHonestPack`, & Exported Closed Certificates -/

private theorem cpa_qBounds (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    let Rd := canonAuCpaM5R2 S b w hw0
    let qCap := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot))
    Rd.init.queries (fun _ => 1) (fun _ => 0) ≤ qCap ∧
    Rd.chDone.queries (fun _ => 1) (fun _ => 0) ≤ qCap ∧
    Rd.resume.queries (fun _ => 1) (fun _ => 0) ≤ qCap ∧
    Rd.finish.queries (fun _ => 1) (fun _ => 0) ≤ qCap ∧
    Rd.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 ∧
    Rd.handlePost.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 ∧
    (∀ s t, (authGame S).kind t = 1 → ∀ A (Q : ∀ g : AuthPTag, g.dom.denote → Prop) Q_cap,
      GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
    (∀ s t, (authGame S).kind t = 1 → ∀ A (Q : ∀ g : AuthPTag, g.dom.denote → Prop) Q_cap,
      GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval Rd.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))) := by
  have hQFix : ∀ {Γ τ} (c : Comp pqAtomicOps pqAuthPrimIface Γ τ),
      c.cost ≤ (aeadCpaM5_1KeyKindProgH S b).totalCost b.q_total →
      c.cost ≤ (aeadCpaM5_1KeyKindProgH_splitCert S b).cFix →
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)).queries (fun _ => 1) (fun _ => 0) ≤
        min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
    fun c hU hF => by
      rw [canonPrimReSamp_queries_unit]
      have hle := queries_unit_le_cost one_le_authPTag_qCost c
      have ht := aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
      change _ ≤ stepCostBudgetRAM S b at ht
      have hsp := (aeadCpaM5_1KeyKindProgH_splitCert S b).split_le
      have hfix := (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le
      exact le_min (by
          clear * - hle hU ht
          omega)
        (by
          clear * - hle hF hsp hfix
          omega)
  have hQOn0 : ∀ {Γ τ} (c : Comp pqAtomicOps pqAuthPrimIface Γ τ),
      c.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
        23 * min (FK S b).K_on S.N_dh + 33 →
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)).queries (fun _ => 1) (fun _ => 0) ≤
        pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := fun c hq => by
    rw [canonPrimReSamp_queries_unit]
    change c.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
    have hKon : (FK S b).K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
    dsimp only [pqCanonQKind, Matrix.cons_val_zero]
    rw [hKon] at hq
    have hmin := Nat.min_le_left (min b.q_on b.q_total) S.N_dh
    clear * - hq hmin
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (reSampC _ (canonAuthPrimC tightWidths (cpaM5KindInitHC S b))).queries _ _ ≤ _
    rw [canonPrimReSamp_queries_unit]
    exact (cpaM5KindInitHC_queries_eq S b).le.trans (Nat.zero_le _)
  · change (reSampC _ (canonAuthPrimC tightWidths cpaM5KindChDoneHC)).queries _ _ ≤ _
    rw [canonPrimReSamp_queries_unit]
    exact cpaM5KindChDoneHC_queries_eq.le.trans (Nat.zero_le _)
  · exact hQFix (aeadCpaM5_1KeyKindProgH S b).resume
      (by
        unfold TwoStageCostedReduction.totalCost
        omega)
      (by
        have hf := (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le
        omega)
  · exact hQFix (aeadCpaM5_1KeyKindProgH S b).finish
      (by
        unfold TwoStageCostedReduction.totalCost
        omega)
      (by
        have hf := (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le
        omega)
  · exact hQOn0 _ (cpaM5KindHandlePreHC_queries_le S (FK S b))
  · exact hQOn0 _ (cpaM5KindHandlePostHC_queries_le S (FK S b))
  · exact fun s t hk A Q Q_cap =>
      prim_kind1_guarded hw0 (cpaM5KindHandlePreHC S (FK S b)) _ _ _ _ _ _ _ _ _ _ _ _ rfl
        (cpa_ro_wrap_noQ false (FK S b).K_cap) (cpa_ro_wrap_noQ true (FK S b).K_cap) A Q Q_cap s t hk
  · exact fun s t hk A Q Q_cap =>
      prim_kind1_guarded hw0 (cpaM5KindHandlePostHC S (FK S b)) _ _ _ _ _ _ _ _ _ _ _ _ rfl
        (cpa_ro_noQ false (FK S b).K_cap) (cpa_ro_noQ true (FK S b).K_cap) A Q Q_cap s t hk

section ExportedClosed
attribute [local irreducible] cpaM5KindInitHC cpaM5KindChDoneHC cpaM5KindResumeHC
  cpaM5KindFinishHC cpaM5KindHandlePreHC cpaM5KindHandlePostHC pqBaseSampFn pqAuthEMF
  pqECNatAuthPrimG authM5CpaSplitNums wireEval gsupp exactX compFitsW compQFit

set_option linter.style.haveILetI false in
private noncomputable def auCpaM5Pack {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Auth2StagePack S b hs (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b))
      (cpaWire (authGame S)) (canonAuCpaM5NatRC2 S b hs.1.1 n)
      (authM5CpaKs S b n) (authM5CpaKs S b n) (cpaChOK n) := by
  have hw0 := hw0OfSide hs
  have hw64 := hs.1.1
  have hw192 := hs.1.2
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  let Rd := canonAuCpaM5R2 S b w hw0
  let rc := canonAuCpaM5NatRC2 S b hw64 n
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let Ans := pqPrimReSampAns w hw0
  let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
  let TR := arm2T 35 w (pqAuthEMF w) EC Rd rc (authM5CpaKs S b n) (authM5CpaKs S b n)
  let hb := pqCanonHB w (authNIO n)
  let hm := auCpaHm S b n
  let hGen := canonAuCpaM5G_redGenOK2HT S b hw64 hw192
  have hPh := cpaM5H_phases_le S b hw64 hw0
  have hFinAll : GsuppFiniteAll (kiPrJ w hw0) Ans := auPrim_gsuppFinite hw0
  have hLay : ∀ {room}, room ≤ 2000000 → LayoutOK (pqCanonFB w (authNIO n)) hb 3 room :=
    fun h => pqCanonLayoutOK h
  have hLayInit := hLay hPh.1.2
  have hLayPre := hLay hPh.2.1.2
  have hLayCD := hLay hPh.2.2.1.2
  have hLayRes := hLay hPh.2.2.2.1.2
  have hLayPost := hLay hPh.2.2.2.2.1.2
  have hLayFin := hLay hPh.2.2.2.2.2.2
  clear hPh hLay
  let hp1Of (rem : Fin 2 → ℕ) : ℕ :=
    auCpaHp1 S b w hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1)
  let hp2Of (rem : Fin 2 → ℕ) : ℕ :=
    auCpaHp2 S b w hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1)
  let updRem (rem : Fin 2 → ℕ) (kk : Fin 2) : Fin 2 → ℕ := Function.update rem kk (rem kk - 1)
  let cpaTD : ℕ := 70 * (n + 1) + 30000
  let hInv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → m5CpaShadowStHTy.denote → Prop :=
    fun _ rem snap s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (hp1Of rem) hm m5CpaShadowStHTy snap s
  let hReach₁ : (Fin 2 → ℕ) → m5CpaShadowStHTy.denote → Prop := fun rem s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧ SatW w 0 (authN0 b (kStep b rem)) (cpaSt false n0N) s
  let hReach₂ : (Fin 2 → ℕ) → m5CpaShadowStHTy.denote → Prop := fun rem s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧ SatW w 0 (authN0 b (kStep b rem + 1)) (cpaSt false n0N) s
  let hInvD : Bool → RAMSnapshot numRegs → m5CpaShadowStHTy.denote → Prop := fun _ snap s =>
    NatInvAt w sEnc hb (auCpaHpCD S b w hw0 n (authKindCounts b 0) (authKindCounts b 1)) hm m5CpaShadowStHTy snap s
  let hInvP : (Fin 2 → ℕ) → AuthQuery S → RAMSnapshot numRegs → m5CpaPayloadAtomTy.denote →
      m5CpaShadowStHTy.denote → Prop := fun rem _ snap pv s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (hp1Of rem) hm (.prod m5CpaPayloadAtomTy m5CpaShadowStHTy) snap (pv, s)
  let hReachP : (Fin 2 → ℕ) → m5CpaPayloadAtomTy.denote → m5CpaShadowStHTy.denote → Prop :=
    fun rem pv s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      SatW w (n / 9) (authN0 b (kStep b rem)) (cpaPayShp false n0N) pv ∧
      SatW w 0 (authN0 b (kStep b rem)) (cpaSt false n0N) s
  let hInv₂ : Option Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → m5CpaShadowStHTy.denote → Prop :=
    fun _ _ rem snap s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (hp2Of rem) hm m5CpaShadowStHTy snap s
  have hCD_at : ∀ (B : ℕ) (_ : Sp ≤ B) (dec : List Bool → Bytes × Bytes × Bytes)
      (_ : ∀ c : Bytes × Bytes × Bytes, (BitCodec.encode c).length ≤ 12000000 → dec (BitCodec.encode c) = c)
      (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : m5CpaShadowStHTy.denote) (c₀ : Bool),
      hInv₁ k rem snap s → hReach₁ rem s → (∀ a ∈ snap.touched, a < B) →
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc Ans TR.chDoneP TR.tCD snap
        ((cpaWire (authGame S)).cAOut.encode c₀) Rd.chDone (.cons s (.cons c₀ .nil)) id
        (fun p chV => dec p.1 = chV ∧ hInvD c₀ p.2 s) ∧
      (∀ {outB c}, some (outB, c) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none TR.chDoneP TR.tCD snap
          ((cpaWire (authGame S)).cAOut.encode c₀)) → ∀ a ∈ c.touched, a < B) :=
    fun B hSpB dec hOut _ rem snap s c₀ ⟨_, _, hN⟩ ⟨_, _, hS⟩ hTch => by
      have hall := cpa_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hS
      have hts := (cpaM5TS_all_le_max n).2.2.1
      have hΔ : auCpaHp1 S b w hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) +
          (30000 + (35 * Rd.chDone.cost + 1000000000)) ≤
          auCpaHpCD S b w hw0 n (authKindCounts b 0) (authKindCounts b 1) := by
        dsimp only [auCpaHpCD, auCpaHp1, Rd]
        have h0 := Nat.mul_le_mul_right (auCpaDelta S b n 0) (Nat.sub_le (authKindCounts b 0) (rem 0))
        have h1 := Nat.mul_le_mul_right (auCpaDelta S b n 1) (Nat.sub_le (authKindCounts b 1) (rem 1))
        clear * - h0 h1
        omega
      exact natCD_phaseOKG_and_touched_at (B := B) hw0 RAMMacros.none sEnc Ans (pqAuthEMF w) EC
        (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.chDone)
        (auCpaHp1 S b w hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
        (auCpaHpCD S b w hw0 n (authKindCounts b 0) (authKindCounts b 1)) hm
        1000000000 (35 * Rd.chDone.cost + 1000000000) 30000 (30 * (authNIO n + 1) + 40000000) TR.tCD
        ((pqCanonHm_add_ts_le S b hts).trans hSpB) boolLay (layW_bool w) rfl
        (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [])
        (pbTripleSer_t w authMaxAdLen authMaxMsgLen authMaxMsgLen []) Rd.chDone
        (hGen.chDone (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.chDone)) le_rfl dec
        (fun ch => (BitCodec.encode ch).length ≤ 1000) (fun v => imp_comp (fun h => h.2) (hall.2.1 v))
        (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2) hLayCD hΔ
        (Nat.le_of_add_right_le (auCpaHp_le_hm hs le_rfl le_rfl).1)
        (fun ch hch => by
          have ht := pbTripleSer_time_le w authMaxAdLen authMaxMsgLen authMaxMsgLen ch
          clear * - ht hch
          omega)
        (fun ch hch => by
          rw [pbTripleSer_bits]
          exact hOut ch (hch.trans (by decide)))
        snap hTch hN ((cpaWire (authGame S)).cAOut.encode c₀)
        (au2Stage_inOK hs (by
          change (BitCodec.encode c₀).length ≤ _
          cases c₀
          all_goals simp [BitCodec.encode]))
        (bool_layEnc c₀).symm (bool_layOK c₀) trivial (boolLay_ndesSlopeTD_le hw192 c₀)
        (Nat.add_le_add_left hall.2.2.2.2 _) le_rfl hall.1
  have hFin_at : ∀ (B : ℕ) (_ : Sp ≤ B) (hp_cur : ℕ) (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot numRegs) (s : m5CpaShadowStHTy.denote) (c₀ : Bool) (y : Option Bytes),
      NatInvAt w sEnc hb hp_cur hm m5CpaShadowStHTy snap s →
      hReach₂ rem s → ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      hp_cur + auCpaDeltaFin S b w hw0 n ≤ hm → (∀ a ∈ snap.touched, a < B) →
      let bs := (cpaWire (authGame S)).cAOut.encode c₀ ++ (cpaWire (authGame S)).cIn₂.encode y
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc Ans TR.finishP TR.tFin snap bs
        Rd.finish (.cons s (.cons c₀ (.cons y .nil))) id (fun p o => p.1 = (boolSer w []).bits o) ∧
      (∀ {outB c}, some (outB, c) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none TR.finishP TR.tFin snap bs) →
        ∀ a ∈ c.touched, a < B) :=
    fun B hSpB hp_cur rem snap s c₀ y hN ⟨_, _, hS⟩ hy hΔ hTch => by
      have hall := cpa_fin_all hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s c₀ y hS hy
      have hts := (cpaM5TS_all_le_max n).2.2.1
      have hbsLen : ((cpaWire (authGame S)).cAOut.encode c₀ ++ (cpaWire (authGame S)).cIn₂.encode y).length ≤
          authNIO n + 1 := by
        rw [List.length_append]
        have hc1 : ((cpaWire (authGame S)).cAOut.encode c₀).length = 1 := by
          cases c₀
          all_goals rfl
        clear * - hc1 hy
        omega
      let LBY := fin2PairLay (optPbLay authMaxWireLen)
      let hLBY := layW_fin2Pair (layW_optPb (w := w) (by
        clear * - hw64
        omega) authMaxWireLen)
      let pc := natFin2PC hw0 (pqCanonFB w (authNIO n)) (compReq (pqAuthEMF w) EC Rd.finish)
        (authM5CpaXF b n) (compLen (pqAuthEMF w) EC Rd.finish)
        (70 * (authNIO n + 1) + 30000) (30 * (authNIO n + 1) + 40000000) LBY hLBY (boolSer w []) 3
      have hg := hGen.finish (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.finish)
      have hbyEnc : (cpaWire (authGame S)).cAOut.encode c₀ ++ (cpaWire (authGame S)).cIn₂.encode y =
          layEnc sEnc LBY (c₀, y) := by
        rw [fin2Pair_layEnc, optPb_layEnc]
        rfl
      have hbyOK := fin2Pair_layOK (optPbLay authMaxWireLen) (b := c₀) (optPb_layOK authMaxWireLen y)
      have hbyFit : ValFitsW w sEnc (.prod .bool (.opt (PB authMaxWireLen))) (c₀, y) :=
        ⟨trivial, cpa_valFitsW_y hs hy⟩
      have hTd := lay_ndesSlopeTD_le LBY (by decide) (by decide) hw192 hbsLen
      have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 hts hs.2.2.2.2
      have hIn := au2Stage_inOK hs hbsLen
      have htB := Nat.add_le_add_left hall.2.2.2 (35 * Rd.finish.cost)
      have hdsBits := desSerOKG_of_V (I := kiPrJ w hw0) (O := pqAtomicOps) (A := Ans) (cm := Rd.finish)
        (natDesSerOK_fin2VR_at (I := kiPrJ w hw0) hw0 RAMMacros.none sEnc
          (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.finish)
          hp_cur hm (authM5CpaXF b n) (compLen (pqAuthEMF w) EC Rd.finish)
          (35 * Rd.finish.cost + authM5CpaXF b n) (70 * (authNIO n + 1) + 30000)
          (30 * (authNIO n + 1) + 40000000) LBY hLBY rfl (boolSer w [])
          (compileComp w (pqAuthEMF w) EC Rd.finish pc.offs pc.dst pc.pre.length) (hg.toGenOKCF.1 _ _ _)
          (fun bs' o => bs' = (boolSer w []).bits o) (fun _ => True)
          (fun v => v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.finish (.cons s (.cons c₀ (.cons y .nil)))))
          (fun _ _ => trivial) hW hLayFin (by decide) hΔ
          (fun o _ => boolSer_tS_le w (authNIO n) o) (fun _ _ => rfl) snap s hN _ hIn hbyEnc hbyOK
          hbyFit hTd)
      have hPhaseBits := phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap _
        (.cons s (.cons c₀ (.cons y .nil))) htB le_rfl id (fun p o => p.1 = (boolSer w []).bits o)
        hdsBits hall.1
      have hFinBoth := natFin2_phaseOKG_and_touched_at (B := B) hw0 RAMMacros.none sEnc Ans
        (pqAuthEMF w) EC (pqCanonFB w (authNIO n)) hb 3
        (compReq (pqAuthEMF w) EC Rd.finish) hp_cur hm (authM5CpaXF b n)
        (35 * Rd.finish.cost + authM5CpaXF b n) (70 * (authNIO n + 1) + 30000)
        (30 * (authNIO n + 1) + 40000000) TR.tFin
        ((pqCanonHm_add_ts_le S b hts).trans hSpB) LBY hLBY rfl (boolSer w []) (boolSer_t w [])
        Rd.finish hg le_rfl (cpaWire (authGame S)).cOut.decodeOut (fun _ => True) (fun _ _ => trivial)
        hW hLayFin (by decide) hΔ
        (fun o _ => boolSer_tS_le w (authNIO n) o)
        (fun o _ => by
          cases o
          all_goals rfl)
        snap hTch hN _ hIn hbyEnc hbyOK hbyFit hTd htB le_rfl hall.1
      exact ⟨phaseOKG_congr_prog rfl hPhaseBits, fun ho => hFinBoth.2 ho⟩
  have hFinPair : ∀ (hp_cur : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : m5CpaShadowStHTy.denote) (c₀ : Bool) (y : Option Bytes),
      NatInvAt w sEnc hb hp_cur hm m5CpaShadowStHTy snap s →
      hReach₂ rem s → ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      hp_cur + auCpaDeltaFin S b w hw0 n ≤ hm →
      let bs := (cpaWire (authGame S)).cAOut.encode c₀ ++ (cpaWire (authGame S)).cIn₂.encode y
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc Ans TR.finishP TR.tFin snap bs
        Rd.finish (.cons s (.cons c₀ (.cons y .nil))) id
        (fun p o => (cpaWire (authGame S)).cOut.decodeOut p.1 = o) ∧
      (∀ (_ : ∀ a ∈ snap.touched, a < Sp) {outB c}, some (outB, c) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none TR.finishP TR.tFin snap bs) →
        (∀ a ∈ c.touched, a < Sp) ∧ ∃ o tail, (cpaWire (authGame S)).cOut.decode outB = some (o, tail)) :=
    fun hp_cur rem snap s c₀ y hN hR hy hΔ =>
      ⟨phaseOKG_rel_mono (fun _ o heq => by
          rw [heq]
          cases o
          all_goals rfl)
        (hFin_at (max Sp (snap.touched.sup id + 1)) (Nat.le_max_left _ _) hp_cur rem snap s c₀ y
          hN hR hy hΔ (snap_touched_lt_max Sp snap)).1,
       fun hT {outB _} =>
        let hS := hFin_at Sp le_rfl hp_cur rem snap s c₀ y hN hR hy hΔ hT
        and_imp_intro hS.2 (phaseOKG_out_elim_imp hS.1 fun v _ hrel =>
          ⟨v, [], by
            dsimp only [id] at hrel
            rw [hrel]
            cases v
            all_goals rfl⟩)⟩
  have hRespPser : ∀ (t : AuthQuery S) (k' : ℕ) (r : authRespAtomicTy.denote),
      SatW w (n / 9) (authN0 b k') (if (authGame S).kind t = 0 then respOnOutW else respOffOutW) r →
      NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        (if (authGame S).kind t = 0 then 36000000 else 2720) := fun t _ r hr => by
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte] at hr ⊢
      exact respOnOutW_noDh_and_len t hr
    · simp only [h0, ↓reduceIte] at hr ⊢
      exact respOffOutW_noDh_and_len t hr
  have hRespTime : ∀ (t : AuthQuery S) (r : authRespAtomicTy.denote),
      NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        (if (authGame S).kind t = 0 then 36000000 else 2720) →
      30 + (authRSer w [true]).time r ≤ cpaTS n t ∧
      5 + (authRSer w []).time r + 5 ≤ cpaTS n t := fun t r hr => by
    have h1 := authRSer_pre_tS_le w t hr.1 hr.2
    have h2 := authRSer_tS_le w t hr.1 hr.2
    dsimp only [cpaTS]
    by_cases h0 : (authGame S).kind t = 0
    all_goals
      simp only [h0, ↓reduceIte] at h1 h2 ⊢
      clear * - h1 h2
      exact ⟨by omega, by omega⟩
  have hQtd : ∀ (t : AuthQuery S), ((authGame S).encQ t).length ≤ n →
      ndesSlopeTD _ w ((authGame S).encQ t).length ≤ cpaTD := fun t hq =>
    (authQ_ndesSlopeTD_le t hq).trans (by
      dsimp only [cpaTD]
      clear * - hw192
      omega)
  have hqb := cpa_qBounds S b hw0
  refine
    { hGame := rfl
      hAIn := fun bs => ⟨(), bs, rfl⟩
      Inv₁ := hInv₁
      Reach₁ := hReach₁
      InvD := hInvD
      InvP := hInvP
      ReachP := hReachP
      Inv₂ := hInv₂
      Reach₂ := hReach₂
      reach1_to_reach2 := fun rem _ ⟨h0, h1, hS⟩ =>
        ⟨h0, h1, sat_rshp_mono_noM (cpaSt_props false).2.1 (authN0_mono_succ b (kStep b rem)) hS⟩
      qInit := hqb.1
      qCD := hqb.2.1
      qRes := hqb.2.2.1
      qFin := hqb.2.2.2.1
      qPre0 := hqb.2.2.2.2.1
      qPost0 := hqb.2.2.2.2.2.1
      qPre1 := fun s t hk => hqb.2.2.2.2.2.2.1 s t hk _ _ _
      qPost1 := fun s t hk => hqb.2.2.2.2.2.2.2 s t hk _ _ _
      totalQ := ((totalQueries_reSampR2 _ _ _ _ _).trans (canonAuthPrimR2_totalQueries tightWidths
        (fun t => by
          rcases t with t | t
          · cases t
            all_goals rfl
          · cases t
            all_goals rfl) _ _)).trans_le
        (aeadCpaM5_1KeyKindProgH_q_prim S b)
      dslInit := fun x₁ _ => by
        cases x₁
        have hall := (cpa_init_all hs).1
        have h0 : kStep b (authKindCounts b) = 0 := by simp [kStep]
        exact ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun h => ⟨le_rfl, le_rfl, h0.symm ▸ h⟩) (hall.2.1 v)⟩
      dslCD := fun rem s c₀ ⟨_, _, hS⟩ =>
        let hall := cpa_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hS
        ⟨hall.2.2.1, hall.2.2.2.1⟩
      dslPre := fun rem s t kk _ hrem hq ⟨hr0, hr1, hS⟩ => by
        have hall := (cpa_step_dom_short hs ((kStep_le_two_q b rem).trans (Nat.le_succ _))
          (q_total_pos_of_rem hrem hr0 hr1) s t hq hS).2
        obtain ⟨hr0', hr1', hks', _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        refine ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun hv' => ?_) (hall.2.1 v)⟩
        rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
        · exact ⟨hr0', hr1', hks'.symm ▸ hv'.2⟩
        · exact ⟨hr0', hr1', hks'.symm ▸ hv'.2.2.2.1, hks'.symm ▸ hv'.2.2.2.2⟩
      dslRes := fun rem pv s ⟨hr0, hr1, hPv, hS⟩ y hy =>
        let hall := (cpa_res_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) pv s y).1 hS hPv hy
        ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun h => ⟨hr0, hr1, h.2⟩) (hall.2.1 v)⟩
      dslPost := fun rem s t kk _ hrem hq ⟨hr0, hr1, hS⟩ => by
        have hall := (cpa_step_dom_short hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1)
          (q_total_pos_of_rem hrem hr0 hr1) s t hq hS).1
        obtain ⟨hr0', hr1', hks', _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        exact ⟨hall.2.2.1, hall.2.2.2.1,
          fun v => imp_comp (fun h => ⟨hr0', hr1', (congrArg (· + 1) hks').symm ▸ h.2⟩) (hall.2.1 v)⟩
      dslFin := fun rem s c₀ ⟨_, _, hS⟩ y hy =>
        let hall := cpa_fin_all hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s c₀ y hS hy
        ⟨hall.2.1, hall.2.2.1⟩
      ramInit := fun x₁ hx₁ => by
        cases x₁
        have hall := (cpa_init_all hs).1
        have hts := (cpaM5TS_all_le_max n).1
        have hHp0 : hp1Of (authKindCounts b) = auCpaHp1 S b w hw0 n 0 0 := by
          dsimp only [hp1Of]
          rw [Nat.sub_self, Nat.sub_self]
        have hinit := natInit_phaseOKG_and_touched_at (B := Sp) hw0 RAMMacros.none sEnc Ans
          (pqAuthEMF w) EC (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.init)
          (auCpaHp1 S b w hw0 n 0 0) hm 1000000000 (35 * Rd.init.cost + 1000000000)
          (70 * (authNIO n + 1) + 30000) 10000 TR.tInit (pqCanonHm_add_ts_le S b hts)
          unitLay (layW_unit w) rfl (unitSer w []) (unitSer_t w []) Rd.init
          (hGen.init (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.init)) le_rfl
          (cpaWire (authGame S)).cAIn.decodeOut (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2)
          hLayInit
          (show _ ≤ _ + 0 * _ + 0 * _ from
            (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
          (Nat.le_of_add_right_le (Nat.le_of_add_right_le (auCpaHp_le_hm hs (Nat.zero_le _) (Nat.zero_le _)).1))
          ((cpaWire (authGame S)).cIn₁.encode ()) (au2Stage_inOK hs (hx₁.trans (Nat.le_succ _)))
          (unit_layEnc ()).symm (unit_layOK ()) trivial
          (lay_ndesSlopeTD_le unitLay (by decide) (by decide) hw192 (hx₁.trans (Nat.le_succ _)))
          (unitSer_tS_le w) (fun () => rfl)
          (Nat.add_le_add_left hall.2.2.2.2 _) le_rfl hall.1
        exact ⟨phaseOKG_rel_mono (fun _ _ h => ⟨h.1, le_rfl, le_rfl, hHp0.symm ▸ h.2⟩) hinit.1, hinit.2⟩
      ramCD := fun k rem snap s c₀ hI hR =>
        ⟨(hCD_at (max Sp (snap.touched.sup id + 1)) (Nat.le_max_left _ _)
            (cpaWire (authGame S)).cCh.decodeOut
            (fun c _ => nativeWire_decodeOut_encode lawful_cpaCh ([], [], []) c)
            k rem snap s c₀ hI hR (snap_touched_lt_max Sp snap)).1,
         fun hT {outB _} =>
          let hS := hCD_at Sp le_rfl (cpaStrictDecCh S) (fun c _ => cpaStrictDecCh_encode S c)
            k rem snap s c₀ hI hR hT
          and_imp_intro hS.2 (phaseOKG_out_elim_imp hS.1 fun v =>
            imp_comp (fun hlen hrel =>
              let ⟨tail, hd⟩ := cpaCh_decode_some_of_strictDec S hrel.1 (hlen.2.trans (by decide))
              ⟨v, tail, hd, hlen.1⟩)
              ((cpa_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hR.2.2).2.1 v))⟩
      ramDone := fun c₀ snap s rem hI hR y hy =>
        hFinPair (auCpaHpCD S b w hw0 n (authKindCounts b 0) (authKindCounts b 1)) rem snap s c₀ y
          hI hR hy (auCpaHp_le_hm hs le_rfl le_rfl).1
      ramPre := fun k rem snap s t kk hk hrem hq ⟨hr0, hr1, hN⟩ ⟨_, _, hS⟩ => by
        obtain ⟨hr0', hr1', _, _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        have hall := (cpa_step_dom_short hs ((kStep_le_two_q b rem).trans (Nat.le_succ _))
          (q_total_pos_of_rem hrem hr0 hr1) s t hq hS).2
        obtain ⟨hts, hExB, hFuel, hΔ, _⟩ := auCpa_stepSched hw0 rem kk hrem hr0 hr1 t hk
          Rd.handlePre.cost 15 le_rfl
          (costAtS Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))
          (exactX Ans (pqAuthEMF w) EC Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))
          (costAtS_le_cost Rd.handlePre _)
          (fun h0 => (canonAuCpaM5_costAtS_on_le S b w hw0 s t (Fin.ext h0)).1)
          (fun h1 => (cpa_costAtS_off_le S b w hw0 s t h1).1) hall.2.2.2.2
        exact mkRamPrePair hs Rd (cpaWire (authGame S)).cCh (cpaChOK n) Sp
          (hp1Of rem) (hp1Of (updRem rem kk)) hm 0 (cpaTB S b n Rd.handlePre.cost t) cpaTD (cpaTS n t)
          (26 * (n + 1) + 3400000000)
          (stepFuel w (phaseFuel 35 rc.pre Rd.handlePre) (authM5CpaKs S b n) (authGame S) t)
          (pqCanonHm_add_ts_le S b hts) (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2)
          hLayPre
          (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true])
          (pbTripleSer_t w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]) (cpaStrictDecCh S)
          (hGen.handlePreAt (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.handlePre)) t s snap hq hN hΔ
          (Nat.le_of_add_right_le (Nat.le_of_add_right_le (auCpaHp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2))
          (Sum.elim (fun r => NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤
              (if (authGame S).kind t = 0 then 36000000 else 2720))
            (fun ch => (authGame S).kind t = 0 ∧ cpaChOK n ch ∧ (BitCodec.encode ch).length ≤ 12000000))
          (fun r s' => imp_comp (fun h => hRespPser t _ r h.1) (hall.2.1 (.inl (r, s'))))
          (fun ch pv s' => imp_comp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (hall.2.1 (.inr (ch, pv, s'))))
          (fun _ hr => hr.1) (fun r hr => (hRespTime t r hr).1)
          (fun ch ⟨h0, _, hclen⟩ => by
            have ht := cpaChSer_time_le w authMaxAdLen authMaxMsgLen authMaxMsgLen ch
            dsimp only [cpaTS]
            simp only [h0, ↓reduceIte]
            clear * - ht hclen
            omega)
          (fun ch _ => by
            rw [pbTripleSer_bits]
            exact nativeWire_decodeOut_encode lawful_cpaCh ([], [], []) ch)
          (fun ch _ => by
            rw [pbTripleSer_bits]
            exact cpaStrictDecCh_encode S ch)
          (fun ch chB hp hch => let ⟨tail, hd⟩ := cpaCh_decode_some_of_strictDec S hch hp.2.2
            ⟨ch, tail, hd, hp.2.1⟩)
          (hQtd t hq)
          hExB hFuel hall.1 (hInv₁ k (updRem rem kk)) (hInvP (updRem rem kk) t)
          (fun _ _ h => ⟨hr0', hr1', h⟩) (fun _ _ _ h => ⟨hr0', hr1', h⟩)
      ramRes := fun rem t snap pv s ⟨hr0, hr1, hN⟩ ⟨_, _, hPv, hS⟩ y hy => by
        have hall := (cpa_res_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) pv s y).1 hS hPv hy
        have hts := (cpaM5TS_all_le_max n).2.2.2.2
        exact mkRamResPair hs Rd.resume (cpaWire (authGame S)).cIn₂ Sp (hp1Of rem) (hp2Of rem)
          hm (authM5CpaXR n) (70 * (authNIO n + 1) + 30000) (26 * (authNIO n + 1) + 3400000000) TR.tRes
          (pqCanonHm_add_ts_le S b hts) (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2)
          hLayRes
          (optPbLay authMaxWireLen) (layW_optPb (w := w) (by
            clear * - hw64
            omega) authMaxWireLen) rfl
          (hGen.resume (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.resume))
          t pv s y snap hy hN le_rfl
          (Nat.le_of_add_right_le (auCpaHp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2)
          (fun v => imp_comp (fun h => respOnOutW_noDh_and_len t h.1) (hall.2.1 v))
          (fun r hr => (authRSer_tS_le w t hr.1 hr.2).trans (by
            clear * -
            omega))
          (optPb_layEnc authMaxWireLen y).symm (optPb_layOK authMaxWireLen y) (cpa_valFitsW_y hs hy)
          (lay_ndesSlopeTD_le _ (by decide) (by decide) hw192 (hy.trans (Nat.le_succ _)))
          hall.2.2.2.2 le_rfl hall.1 (hInv₂ y b.q_total rem) (fun _ _ h => ⟨hr0, hr1, h⟩)
      ramPostFin := fun y _ rem snap s ⟨_, _, hN⟩ hR hy c₀ =>
        hFinPair (hp2Of rem) rem snap s c₀ y hN hR hy (auCpaHp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2
      ramPost := fun y k rem snap s t kk hk hrem hq ⟨hr0, hr1, hN⟩ ⟨_, _, hS⟩ _ => by
        obtain ⟨hr0', hr1', _, _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        have hall := (cpa_step_dom_short hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1)
          (q_total_pos_of_rem hrem hr0 hr1) s t hq hS).1
        obtain ⟨hts, hExB, hFuel, _, hΔ⟩ := auCpa_stepSched hw0 rem kk hrem hr0 hr1 t hk
          Rd.handlePost.cost 7 (by decide)
          (costAtS Rd.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))
          (exactX Ans (pqAuthEMF w) EC Rd.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))
          (costAtS_le_cost Rd.handlePost _)
          (fun h0 => (canonAuCpaM5_costAtS_on_le S b w hw0 s t (Fin.ext h0)).2)
          (fun h1 => (cpa_costAtS_off_le S b w hw0 s t h1).2) hall.2.2.2.2
        exact mkRamPostPair hs Rd.handlePost Sp (hp2Of rem) (hp2Of (updRem rem kk))
          hm 0 (cpaTB S b n Rd.handlePost.cost t) cpaTD (cpaTS n t) (26 * (n + 1) + 3400000000)
          (stepFuel w (phaseFuel 35 rc.post Rd.handlePost) (authM5CpaKs S b n) (authGame S) t)
          (pqCanonHm_add_ts_le S b hts) (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2)
          hLayPost
          (hGen.handlePostAt (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.handlePost)) t s snap hq hN hΔ
          (Nat.le_of_add_right_le (auCpaHp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2)
          (fun r => NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤
            (if (authGame S).kind t = 0 then 36000000 else 2720))
          (fun v => imp_comp (fun h => hRespPser t _ v.1 h.1) (hall.2.1 v))
          (fun _ hr => hr.1) (fun r hr => (hRespTime t r hr).2)
          (hQtd t hq)
          hExB hFuel hall.1 (hInv₂ y k (updRem rem kk)) (fun _ _ h => ⟨hr0', hr1', h⟩) }

private noncomputable def auCpaM5HonestPack {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Auth2StageHonestPack S b hs (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b))
      (cpaWire (authGame S)) (cpaChOK n) UnitInHonest CpaIn₂Honest where
  HSt := fun rem s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    SatW w 0 (authN0 b (kStep b rem)) (cpaSt true n0N) s
  HSt₂ := fun rem s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    SatW w 0 (authN0 b (kStep b rem + 1)) (cpaSt true n0N) s
  HPause := fun rem ch t pv s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    ∃ M ≤ 116508,
      ((∃ u' i bu m0 m1, t = .sendOPK u' i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
       (∃ u' i bu m0 m1, t = .sendNoOPK u' i bu m0 m1 ∧ m0.length = M ∧ m1.length = M)) ∧
      ch.2.1.length ≤ M ∧ ch.2.2.length ≤ M ∧
      SatW w M (authN0 b (kStep b rem)) (cpaPayShp true n0N) pv ∧
      SatW w 0 (authN0 b (kStep b rem)) (cpaSt true n0N) s
  hIn₁_fit := fun x _ => by
    cases x
    exact Nat.zero_le _
  hIn₂_fit := fun _ _ hch hy => cpaIn2Honest_encode_le_authNIO hch hy
  hInit := fun x _ v => by
    cases x
    have h0 : kStep b (authKindCounts b) = 0 := by simp [kStep]
    exact imp_comp (fun h => ⟨le_rfl, le_rfl, h0.symm ▸ h⟩) ((cpa_init_all hs).2 v)
  hPre := fun rem s t kk _ hrem ⟨hr0, hr1, hS⟩ hq v =>
    let ⟨hr0', hr1', hks', _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
    imp_comp (fun hv' => by
      rcases v with ⟨_, _⟩ | ⟨_, _, _⟩
      · exact ⟨hv'.1, hr0', hr1', hks'.symm ▸ hv'.2⟩
      · obtain ⟨hch, M, hM, ht, hc0, hc1, hpv, hst⟩ := hv'
        exact ⟨hch, hr0', hr1', M, hM, ht, hc0, hc1, hks'.symm ▸ hpv, hks'.symm ▸ hst⟩)
      ((cpa_step_hon hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s t hq hS).2 v)
  hRes := fun rem _ _ pv s _ ⟨hr0, hr1, M, hM, ht, hc0, hc1, hPv, hS⟩ y hy v =>
    imp_comp (fun ⟨hR, hSt⟩ => ⟨hR, hr0, hr1, hSt⟩)
      ((cpa_res_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) pv s y).2
        hM ht hc0 hc1 hS hPv hy v)
  hPost := fun rem s t kk _ hrem ⟨hr0, hr1, hS⟩ hq v =>
    let ⟨hr0', hr1', hks', _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
    imp_comp (fun hv' => ⟨hv'.1, hr0', hr1', (congrArg (· + 1) hks').symm ▸ hv'.2⟩)
      ((cpa_step_hon hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s t hq hS).1 v)

private theorem mem_support_of_mem_support_simulateQ {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (impl : QueryImpl spec₁ (OracleComp spec₂)) {α : Type}
    (oa : OracleComp spec₁ α) {x : α} (hx : x ∈ support (simulateQ impl oa)) :
    x ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hx
  | query_bind q k ih =>
      rw [simulateQ_bind, simulateQ_query, mem_support_bind_iff] at hx
      obtain ⟨u, _, hxu⟩ := hx
      rw [mem_support_bind_iff]
      exact ⟨u, mem_support_query q u, ih u hxu⟩

private theorem allGameQueriesM5_of_fit {S : Setup} {n : ℕ}
    (oa : OracleComp (unifSpec + authSpec S) Bool) (hFit : AllGameQueriesFit n oa) :
    AllGameQueriesM5 (fun t : AuthQuery S => match t with
      | .sendOPK _ _ _ m0 m1 | .sendNoOPK _ _ _ m0 m1 =>
          9 * m0.length + 256 ≤ authNIO n ∧ 9 * m1.length + 256 ≤ authNIO n
      | _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
      rcases q with uq | t
      · simp only [AllGameQueriesM5, construct_query_bind]
        simp only [AllGameQueriesFit, construct_query_bind] at hFit
        exact fun u => ih u (hFit u)
      · simp only [AllGameQueriesM5, construct_query_bind]
        simp only [AllGameQueriesFit, construct_query_bind] at hFit
        refine ⟨?_, fun u => ih u (hFit.2 u)⟩
        have hlen := cpa_sendQ_len_le hFit.1
        have hnio : n + 256 ≤ authNIO n := by
          dsimp only [authNIO]
          omega
        cases t with
        | sendOPK u i bu m0 m1 =>
            have hm := hlen.1 u i bu m0 m1 rfl
            omega
        | sendNoOPK u i bu m0 m1 =>
            have hm := hlen.2 u i bu m0 m1 rfl
            omega
        | _ => trivial

/-- Stage-1 plaintext-length bound for `AuthM5WBase.authM5_cpa_adv_eq`. -/
theorem auCpaM5_hChooseLen {S : Setup} {b : QueryBudget} {n : ℕ}
    {A : BoundedAdv (AuthAdversary S) b} (hFit : AllGameQueriesFit n A.1.run) (P : Primitives) :
    ∀ cm ∈ support (simulateQ (primBaseImpl P)
      ((aeadCpaM5_1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false)),
      9 * cm.1.2.1.length + 256 ≤ authNIO n ∧ 9 * cm.1.2.2.length + 256 ≤ authNIO n := by
  intro cm hcm
  exact aeadCpaM5_1KeyKindProg_choose_msgs_pred S b
    (fun bs => 9 * bs.length + 256 ≤ authNIO n)
    (by
      simp only [List.length_nil, authNIO]
      omega)
    b.q_total A.1.run (allGameQueriesM5_of_fit A.1.run hFit) cm
    (mem_support_of_mem_support_simulateQ (primBaseImpl P) _ hcm)

/-- **Closed `KernelSim2Q`** for Audit-M5 `Auth.cpa` (`0` open hypotheses). -/
theorem auCpaM5_kernelSim2Q_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (hw0OfSide hs))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) (authM5CpaRed S b w n) w b.q_total A.1.run () := by
  rw [authM5CpaRed_of_ge64 S b hs.1.1 n]
  exact (auCpaM5Pack hs).kernelSim2Q (fun _ h => h) (Nat.zero_le _) hFit (authAdv_isGameKindB_bounds A)

/-- **Closed `Arm2ChainHonest`** for Audit-M5 `Auth.cpa` (`0` open hypotheses). -/
theorem auCpaM5_chainHonest_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Arm2ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      UnitInHonest CpaIn₂Honest (cpaWire (authGame S)) (authM5CpaTrans S b hs.1.1 n) (cpaChOK n) :=
  (auCpaM5Pack hs).chainHonest (auCpaM5HonestPack hs)

/-- **Closed primitive query-cap** (`primQueryBudget S b`) for Audit-M5 `Auth.cpa` (`0` open hypotheses). -/
theorem auCpaM5_queryCap_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Arm2QueryCap b w n (authNIO n) (authKindCounts b) (primQueryBudget S b)
      (cpaWire (authGame S)) (authM5CpaTrans S b hs.1.1 n) (AuthAdvOK S b) :=
  (auCpaM5Pack hs).queryCap (advOK := AuthAdvOK S b)

end ExportedClosed

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaSim
