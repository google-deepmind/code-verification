/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`AuthReds` in exported signature)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly
-- proof-setup: allow-public-import (`AuthShcrCH`, `AuthShcrQC`, `canonAuthHeadlineReds` in signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
-- proof-setup: allow-public-import (`KernelSim2Q` in exported signature)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
-- proof-setup: allow-public-import (`AuthDomShort` in exported signature)
public import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg
-- proof-setup: allow-public-import (`shcrYOK` in exported signature)
public import Computational.Proofs.WordRAM.Form1.AdvTransfer
-- proof-setup: allow-public-import (`pqAuthPrimAnsBridge` in exported signature)
public import Computational.Proofs.WordRAM.Native.PqAnsBridge
-- proof-setup: allow-public-import (`auAuthPrimCapG`, `nativeAnsAG` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedHs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalAtBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Closed Word-RAM Certificates for `Auth.shcr` via `PqAuthRegime*` (`PqCanonAuthShcrSim`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Closes all three `Auth.shcr` certificates required by `AuthM5SigShcrCert`:
- `authShcrCH_closed (S : Setup) : AuthShcrCH S`
- `authShcrQC_closed (S : Setup) : AuthShcrQC S`
- `authShcr_kernelSim2Q_closed` (`KernelSim2Q` at `AuthDomShort (2 ^ 17)^3`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim

open Classical (propDecidable)
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits RAMMacros RAMSnapshot ramRunPhase
  stepFuel)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops PB Ty Var atomicPureOps bits
  bundleV pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  PreKeyBundleInput PreKeyMsg Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted (B authRT authRdec pqPrimIface pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts authPrimIfacePrimQueryWeight authQueryKind
  stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame shcrWire)
open _root_.SignalPqxdh.Security.ReductionDsl (authRespTy authStateTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext RS bindV buPqspkB caseOptV eCaseOpt
  initRecTy letV pauseTy pdBu preCheckC preCheckHC recvQTy recvRecTy sendQTy shcrGenSpkB
  shcrGenSpkB_queries shcrInit1KeyC shcrStTy tryPauseC tryPauseC_queries v)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename_queries embedCtx embedTy
  mapComp mapComp_queries_le mapExpr projVal tlAuthPrim tlAuthPrim_primW)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
  (shcrAuth1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy corruptKB dispatchAuthQ
  genOpkKB initPrin1KeyKB registerKB roBaseShadowArmC roBothAvlTy roRootBaseShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow0
  liftAuthPrim1 shcrAcceptKB shcrAuth1KeyKindProgH shcrBaseArmC shcrKindChDoneC shcrKindFinishC
  shcrKindHandlePostC shcrKindHandlePreC shcrKindInitC shcrKindResumeC shcrResumeKC shcrSendKC
  syncShcrShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH
  renaming shcrSendKC → shcrSendKC_hs
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostShcrH
  (shcrAcceptKB_queries_prim_le shcrSendKC_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (dispatchAuthQ_queries_le roBaseShadowArmC_queries_zero roRootBaseShadowArmC_queries_zero
  syncRoBothC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedHs
  (corruptKB_queries_prim_le genOpkKB_queries_prim_le initPrin1KeyKB_queries_prim_le
  registerKB_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
  (shcrKindChDoneC_queries_prim_le shcrKindFinishC_queries_prim_le shcrKindInitC_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
  (shcrKindResumeC_queries_prim_le)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsVal BoolAbs OptTag)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (wireEval_renameM)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (RedOps2 redOps2_of_redOps2B)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (shcrAH_phases_le)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (pbSer_t unitSer_t)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (shcrYOK)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange PBT canonAuthPrimC
  canonAuthPrimR2 canonAuthPrimR2_totalQueries pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (AuthPTagMax shcrAH_inRange
  shcrAH_max32768)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage (Auth2StageHonestPack
  Auth2StagePack CapPat and_imp_intro au2Stage_inOK auPrim_gsuppFinite authN0 authN0_ge32
  authN0_mono_succ authN0_succ auth_ctx auth_q_fit capsOk_of_patEq cert_prim_dom1 cert_prim_dom2
  cert_prim_hon1 cert_prim_hon2 cert_prim_short compNatLitsOk_prim_of_leBI compOkAt_post_mono
  compOkAt_syncRoBoth compOkAt_wrapInl compReq_auCapG_eq dispatchAuthQ_prePost_domShort
  fin2_eq_one_of_ne_zero gsupp_bind_ret_inl gsupp_dispatchAuthQ_prePost hw0OfSide imp_comp kStep
  kStep_le_two_q kStep_upd mkRamPostPair mkRamPrePair mkRamResPair phaseOKG_out_elim_imp
  prim_dispatch_canonPrim_costAtS_off prim_kind1_guarded prim_reSamp_dom_short sat_rshp_le
  sat_rshp_mono_noM sat_rshp_step tagsSmall_of_smallB valFitsW_of_sat_rshp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (CompOkAt SyncInTy authPTagInRangeB
  authStShpH authStShpW auth_lits_corrupt auth_lits_genOpk auth_lits_initPrin auth_lits_register
  b1568 b29 b3168 b32 bC bits_K_cap_le_three_q_succ bits_le_div16_add_7 cK
  canonAuthPrimC_costAtS_le_add_queries capsOk_of_rawEq checkHon1 checkHon2 checkShort checkWp1
  checkWp2 compLitsLeB compLitsLeBI compNatLitsOk_of_leB compOkAt_bind compOkAt_caseOpt
  compOkAt_compRename_eq compOkAt_liftAuthPrim1_raw compOkAt_mono compOkAt_of_checkWp1 compOkAt_ret
  compQFit_compRename_eq compQFit_of_noQueriesB compQPred compRename_eq_renameM eval_corrupt_dom
  eval_corrupt_hon eval_genOpk_dom eval_genOpk_hon eval_genOpk_short eval_initPrin_dom
  eval_initPrin_hon eval_initPrin_short eval_register_dom eval_register_hon eval_register_short
  exprNatLitsOk_of_leB gsupp_canonAuthPrimC_reSamp_honest n0N nNext nonCanonOverhead o1 o1p
  prinShpH prinShpW r1 rawPrimLift1 recvSh3 recvShH recvShShortH recvShW respOffOutW
  respOffOutW_noDh_and_len respOnOutW respOnOutW_noDh_and_len roBothAvlShpW sendShH sendShW
  sentinelDecBytes sentinelDecBytes_decode_some sentinelDecBytes_encode sidShp snap_touched_lt_max
  syncBodyC tsSync)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk compLoopCaps
  evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (BaseShp FuelTag LinB NatB RShp
  ioCapR_ok pbDom pqBaseAbs pqLevPred sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk RegimeCtx TagsSmall)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk AuthPTagDomQ
  AuthPTagDomSmall HonestPrimAnsR RespFitR authAdv_isGameKindB_bounds authAtomicSmpEval
  authQueryBaseShpH authQueryBaseShpH_sat authQueryOffShpC authQueryOffShpC_sat authQueryOnShp3
  authQueryOnShp3_sat authQueryRecvShpH_sat authQueryRecvShortKemShpH_sat authQuerySendShpH_sat
  bMaxM bundleShp canonPrimReSamp_queries_unit linOfM pqPrimHonestSiteD pqPrimHooksDom
  pqPrimHooksHonest pqPrimHooksHonest_sound pqPrimHooksShort pqPrimRawAns pqPrimRawSiteDPlus
  pqPrimReSampAns pqPrimShortRawAns pqPrimShortReSampAns respBaseOutH respBaseOutH_to_respFitR
  respRecvOutH respRecvOutH_to_respFitR respRecvShortKemOutH respRecvShortKemOutH_to_respFitR
  respSendOutH respSendOutH_to_respFitR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampIn2 clampPhase1
  clampPhase3 queries_clampPhase1 queries_clampPhase3 redOps2B_pqAuthMFOpB_clampIn2
  redQueriesIn2_clampIn2 renClamp1 renClamp3 totalQueries_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n canonAuthNatFuels
  costAtS_reSampC pqCanonKindList stepCostBudgetRAM_floor stepCostBudgetRAM_quad_lb
  stepCostBudgetSplitRAM_decomp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthShcrCH AuthShcrQC
  canonAuthHeadlineFuels canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64 canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace shcrIn₁_fit
  shcrIn₂_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOps2B_canonAuthPrimR2_pqAuthMFOpB
  shcrAH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (shcrAuth1KeyKindProgH_splitCert
  shcrAuth1KeyKindProgH_splitCert_cOff shcrAuth1KeyKindProgH_splitCert_cOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonAuShcrG_redGenOK2HT
  canonAuShcr_hp_le_hm natCD_phaseOKG_and_touched_at natFin2_phaseOKG_and_touched_at
  natInit_phaseOKG_and_touched_at pqCanon2HpRes pqCanonDelta pqCanonFB pqCanonHB pqCanonHm
  pqCanonHm_add_ts_le pqCanonHm_auth_natWidthAt pqCanonLayoutOK pqCanonTSMax
  q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalAtBase (checkHon2_at_of_fast
  checkWp1_at_of_fast checkWp2_at_of_fast compLitsLeBI_eq_fast compLoopCaps_eq_acc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase (AtT PT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks (checkHon1_mapPrim_hon
  checkHon2_mapPrim_hon checkShort_mapPrim_short checkWp1_mapPrim_dom checkWp2_mapPrim_dom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase (compLitsLeBI_mapPrim
  compLitsLeBPqFast compLitsLeBPq_eq_fast compLoopCapsPqAcc compLoopCapsPq_eq_acc
  compLoopCaps_mapPrim compQPred_eq_fast psampLitsLeBFast psampLitsLeB_eq_fast)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG
  pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (pqEMF_opX_pbytesTakeK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AuthAdvOK ShcrIn₁Honest
  ShcrIn₂Honest UnboundedAuthSide authNIO)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le authRSer_pre_tS_le
  authRSer_tS_le layW_bool layW_fin2Pair layW_pbPair unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authRSer boolLay
  bool_layEnc bool_layOK fin2PairLay fin2Pair_layEnc fin2Pair_layOK flatSer_time_bits_le
  nativeWire_decodeOut_encode pbPairLay pbPair_layEnc pbPair_layOK pbSer pbSer_bits pbSer_time_le
  regLen_ge13 unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (flatSer)

attribute [local instance] propDecidable

/-! ## §1. `Shcr` Shapes, Clamping, & Fast Static Certificates -/

private abbrev ShcrStTy : AtT := Ty.prod (embedTy shcrStTy) roBothAvlTy
private abbrev ShcrPauseTy : AtT := embedTy pauseTy
private abbrev ShcrIn1Ty : AtT := Ty.prod (PB 1568) (PB 3168)
private abbrev ShcrIn2Ty : AtT := Ty.prod (PB 32) (PB 1568)
private abbrev FK (S : Setup) (b : QueryBudget) : AuthKindFuels := AuthKindFuels.ofBudget S b
private abbrev SatW (w M N0 : ℕ) {t} (s : RShp t) (v : t.denote) : Prop :=
  AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s) v
private abbrev DomOk (w : ℕ) {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :=
  CompOkAt pqAuthPrimIface w pqPrimRawAns
    (fun g u => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g u ∧ AuthPTagDomSmall g u)
    (pqPrimRawSiteDPlus w) c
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

private abbrev shcrBaseC {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS) :=
  rawPrimLift1 (a := .prod authStateTy arg)
    (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a => step st a)
private abbrev sendCore (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy] (.prod authRespTy shcrStTy) :=
  letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
    shcrSendKC S K_on K_ro opk st a
private abbrev recvCore (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy recvQTy] (.prod authRespTy shcrStTy) :=
  letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
    shcrAcceptKB S K_on K_ro opk st a
private abbrev genSpkCore (S : Setup) (K_on : ℕ) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy (.prod .nat .nat)] (.prod authRespTy shcrStTy) :=
  letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x =>
    shcrGenSpkB S K_on st x
private abbrev resCore (F : AuthKindFuels) :
    Comp pqxdhOps pqPrimIface
      [.prod shcrStTy (.prod pauseTy (.prod (B 32) (B 1568)))] (.prod authRespTy shcrStTy) :=
  letV (.fst (.var .zero)) fun st =>
  letV (.fst (.snd (.var (.succ .zero)))) fun d =>
  letV (.snd (.snd (.var (.succ (.succ .zero))))) fun sc => shcrResumeKC F.K_on1 F.K_ro sc d st
private abbrev tryPauseWrap (S : Setup) (K : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy] (.opt (.prod (B 1568) pauseTy)) :=
  letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
  bindV (tryPauseC S K opk s x) fun p =>
  .ret (eCaseOpt (v p) .noneE fun d => .someE (.pair (buPqspkB (pdBu (v d))) (v d)))
private abbrev roInTy (isRoot : Bool) : AtT := if isRoot then .prod (PB 32) (PB 32) else PB 192
private abbrev roInShp (isRoot : Bool) : RShp (roInTy isRoot) :=
  match isRoot with
  | false => bMaxM
  | true => (bMaxM, bMaxM)
private abbrev roArm (isRoot : Bool) (cap : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [roInTy isRoot, ShcrStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy ShcrStTy) :=
  match isRoot with
  | false => .bind (roBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))
  | true => .bind (roRootBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))

private def shcrStShp (isH : Bool) (nL : NatB) : RShp (embedTy shcrStTy) :=
  let initRec : RShp (embedTy initRecTy) := (n0N, (sidShp, (bMaxM, (bMaxM, bMaxM))))
  let recvRec : RShp (embedTy recvRecTy) :=
    if isH then (n0N, (n0N, (b1568, (b3168, (bMaxM, bMaxM)))))
    else (n0N, (n0N, (b29, (b29, (bMaxM, bMaxM)))))
  (if isH then authStShpH nL else authStShpW nL, ((OptTag.any, (n0N, n0N)), (b1568, (b3168, (nL,
    ((nL, initRec), ((nL, recvRec), (n0N, bMaxM))))))))
private abbrev stShp (isH : Bool) (nL : NatB) : RShp ShcrStTy :=
  (shcrStShp isH nL, roBothAvlShpW nL)
private def pauseShp (isH : Bool) : RShp ShcrPauseTy :=
  let pr := if isH then prinShpH else prinShpW
  let mb := if isH then linOfM else bMaxM
  (sidShp, (bundleShp bMaxM, ((mb, mb), (pr, ((OptTag.any, (n0N, pr)), mb)))))

private theorem stShp_props (isH : Bool) :
    RShp.capsOk ShcrStTy (stShp isH n0N) = true ∧
    RShp.noM ShcrStTy (stShp isH n0N) = true ∧
    RShp.leShift 1560 ShcrStTy (stShp isH nNext) (stShp isH n0N) = true ∧
    RShp.le ShcrStTy (stShp isH n0N) (stShp isH nNext) = true := by
  cases isH
  · exact ⟨by krfl, by krfl, by krfl, by krfl⟩
  · exact ⟨by krfl, by krfl, by krfl, by krfl⟩

private theorem stShp_step {isH : Bool} {w M : ℕ} {b : QueryBudget} {k : ℕ} {s : ShcrStTy.denote}
    (h : SatW w M (authN0 b k) (stShp isH nNext) s) :
    SatW w 0 (authN0 b (k + 1)) (stShp isH n0N) s :=
  sat_rshp_step (stShp_props isH).2.2.1 (stShp_props isH).2.1 (authN0_succ b k).le h

private theorem sat_pauseH_to_W {w M N0 : ℕ} (hM : M ≤ 116508) {pv : ShcrPauseTy.denote}
    (hpv : SatW w M N0 (pauseShp true) pv) : SatW w 0 N0 (pauseShp false) pv := by
  have hLin : ∀ {k : ℕ+} {bs : Bytes},
      SatW w M N0 (t := PBT k) linOfM bs → SatW w 0 N0 (t := PBT k) bMaxM bs := fun h => by
    have h0 := h.1
    dsimp only [SatW, RShp.toAbsVal, BaseShp.toAbsVal, linOfM, bMaxM, bC, LinB.eval, LinB.const,
      pbDom, pqLevPred] at h0 ⊢
    exact sat_pbDom (by omega)
  have hPr : ∀ p, SatW w M N0 prinShpH p → SatW w 0 N0 prinShpW p := fun p hp =>
    sat_rshp_mono_noM (by krfl) le_rfl (sat_rshp_le (by krfl) hp)
  refine ⟨sat_rshp_mono_noM (s := sidShp) (by krfl) le_rfl hpv.1,
    sat_rshp_mono_noM (s := bundleShp bMaxM) (by krfl) le_rfl hpv.2.1,
    ⟨hLin hpv.2.2.1.1, hLin hpv.2.2.1.2⟩, hPr _ hpv.2.2.2.1, ?_, hLin hpv.2.2.2.2.2⟩
  rcases hopt : pv.2.2.2.2.1 with _ | ⟨j, pr⟩
  · trivial
  · have ho := hpv.2.2.2.2.1
    rw [hopt] at ho
    exact ⟨ho.1, hPr pr ho.2⟩

private theorem pbValFitsW_of_len {w : ℕ} (hw64 : 64 ≤ w) (k : ℕ+) {bs : Bytes}
    (hlen : bs.length ≤ 2 ^ 21) : ValFitsW w sEnc (PBT k) bs := by
  have h25 : 2 ^ 25 < 2 ^ w :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw64)
  have hEnc := (sat_pbDom (w := w) (L := 2 ^ 21) (m := k) hlen).2.2
  dsimp only [pbDom] at hEnc
  change Fits w (sEnc (S := pqAtomicSig) (.pbytes k) bs).length
  unfold Fits
  omega

private theorem exprFitsW_pbytesTakeK {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (k : ℕ+)
    {bs : Bytes} (hlen : bs.length ≤ 2 ^ 21) (hk : k.val ≤ 2 ^ 21) :
    ValFitsW w sEnc (PBT k) (bs.take k.val) ∧
    Fits w (opFitsK * w * (pqAtomicOps.ioW (.pbytesTakeK k k) bs + 1)) := by
  have hTakeLen : (bs.take k.val).length ≤ 2 ^ 21 := (List.length_take_le k.val bs).trans hk
  have hF1 := pbValFitsW_of_len hw64 k hlen
  have hF2 := pbValFitsW_of_len hw64 k hTakeLen
  refine ⟨hF2, ?_⟩
  have h1 := ioCapR_ok (M := 0) (I := 0) (N0 := 0) hw192 (PBT k)
    (LinB.const (2 ^ 21)) _ bs rfl hF1 (sat_pbDom (L := 2 ^ 21) (m := k) hlen)
  have h2 := ioCapR_ok (M := 0) (I := 0) (N0 := 0) hw192 (PBT k)
    (LinB.const (2 ^ 21)) _ (bs.take k.val) rfl hF2 (sat_pbDom (L := 2 ^ 21) (m := k) hTakeLen)
  have h64 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw64
  have hio : pqAtomicOps.ioW (.pbytesTakeK k k) bs ≤ 2 ^ 26 := by
    dsimp only [Ops.ioW, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, LinB.eval, LinB.const, PBT, PB] at h1 h2 ⊢
    omega
  unfold Fits opFitsK
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (Nat.add_le_add_right hio 1)
  omega

private theorem shcr_pbPair_fits {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (k₁ k₂ : ℕ+) {x : Bytes × Bytes}
    (hx : (BitCodec.encode (α := Bytes × Bytes) x).length ≤ authNIO n) :
    ValFitsW w sEnc (.prod (PBT k₁) (PBT k₂)) x ∧ x.1.length ≤ 2 ^ 21 ∧ x.2.length ≤ 2 ^ 21 ∧
      9 * (x.1.length + x.2.length) + 2 ≤ 2 ^ 20 + 2 ^ 18 := by
  have h0 : (BitCodec.encode (α := Bytes × Bytes) x).length =
      (BitCodec.encode x.1).length + (BitCodec.encode x.2).length := List.length_append
  rw [h0, bytes_encode_length, bytes_encode_length] at hx
  have hnIO : authNIO n ≤ 2 ^ 20 + 2 ^ 18 := by
    have hn : n ≤ 2 ^ 20 := hs.2.2.1
    unfold authNIO
    omega
  exact ⟨⟨pbValFitsW_of_len hs.1.1 k₁ (by omega), pbValFitsW_of_len hs.1.1 k₂ (by omega)⟩,
    by omega, by omega, by omega⟩

private theorem pbPair_take_sat {w M N0 : ℕ} (k₁ k₂ : ℕ+) (x : Bytes × Bytes) :
    SatW w M N0 (t := .prod (PBT k₁) (PBT k₂)) (bC k₁.val, bC k₂.val)
      (x.1.take k₁.val, x.2.take k₂.val) := by
  dsimp only [SatW, RShp.toAbsVal, BaseShp.toAbsVal, bC, LinB.eval, LinB.const]
  simp only [Nat.zero_mul, Nat.add_zero]
  exact ⟨sat_pbDom (L := k₁.val) (List.length_take_le k₁.val x.1),
    sat_pbDom (L := k₂.val) (List.length_take_le k₂.val x.2)⟩

private theorem clampFixedE_pbPair_ok {w : ℕ} {W : SiteD pqAtomicOps pqAuthPrimIface}
    (hWf : W.f = (pqAuthEMF w).opX) {k₁ k₂ : ℕ+} {Γ : List AtT}
    (v : Var Γ (.prod (PBT k₁) (PBT k₂))) (ρ : Env Γ)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hx1 : (ρ.get v).1.length ≤ 2 ^ 21) (hx2 : (ρ.get v).2.length ≤ 2 ^ 21)
    (hk1 : k₁.val ≤ 2 ^ 21) (hk2 : k₂.val ≤ 2 ^ 21) :
    exprFitsW w sEnc (clampFixedE (.prod (PBT k₁) (PBT k₂)) (.var v)) ρ ∧
    exprWork W.f (clampFixedE (.prod (PBT k₁) (PBT k₂)) (.var v)) ρ ≤
      38 * ((ρ.get v).1.length + (ρ.get v).2.length) + 132 :=
  ⟨⟨⟨trivial, exprFitsW_pbytesTakeK hw64 hw192 k₁ hx1 hk1⟩,
    ⟨trivial, exprFitsW_pbytesTakeK hw64 hw192 k₂ hx2 hk2⟩⟩, by
    change 0 + W.f (.pbytesTakeK k₁ k₁) (ρ.get v).1 + (0 + W.f (.pbytesTakeK k₂ k₂) (ρ.get v).2) ≤ _
    rw [hWf]
    erw [pqEMF_opX_pbytesTakeK, pqEMF_opX_pbytesTakeK]
    omega⟩

private theorem compOkAt_clampPhase1_pbPair {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} (hWf : W.f = (pqAuthEMF w).opX)
    {k₁ k₂ : ℕ+} {out : AtT} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (c : Comp pqAtomicOps pqAuthPrimIface [.prod (PBT k₁) (PBT k₂)] out)
    (x : Bytes × Bytes) (hF : ValFitsW w sEnc (.prod (PBT k₁) (PBT k₂)) x)
    (hx1 : x.1.length ≤ 2 ^ 21) (hx2 : x.2.length ≤ 2 ^ 21)
    (hk1 : k₁.val ≤ 2 ^ 21) (hk2 : k₂.val ≤ 2 ^ 21) {P : out.denote → Prop} {cap : ℕ}
    (hc : CompOkAt pqAuthPrimIface w A Q W c
      (.cons (t := .prod (PBT k₁) (PBT k₂)) (x.1.take k₁.val, x.2.take k₂.val) .nil) P cap) :
    CompOkAt pqAuthPrimIface w A Q W (clampPhase1 c)
      (.cons (t := .prod (PBT k₁) (PBT k₂)) x .nil) P
      (38 * (x.1.length + x.2.length) + 132 + cap) :=
  let ⟨hfitE, hwE⟩ := clampFixedE_pbPair_ok hWf .zero (.cons (t := .prod (PBT k₁) (PBT k₂)) x .nil)
    hw64 hw192 hx1 hx2 hk1 hk2
  compOkAt_bind (w1 := 38 * (x.1.length + x.2.length) + 132) (w2 := cap) ⟨hF, trivial⟩
    (compOkAt_ret (P := fun y => y = (x.1.take k₁.val, x.2.take k₂.val)) hfitE rfl hwE)
    fun _ _ hy => by
      subst hy
      exact compOkAt_compRename_eq renClamp1 rfl hc

private theorem compOkAt_clampPhase3_pbPair {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} (hWf : W.f = (pqAuthEMF w).opX)
    {t₀ t₁ out : AtT} {k₁ k₂ : ℕ+} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (c : Comp pqAtomicOps pqAuthPrimIface [t₀, t₁, .prod (PBT k₁) (PBT k₂)] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : Bytes × Bytes)
    (hF : EnvFitsW w sEnc (.cons v₀ (.cons v₁ (.cons (t := .prod (PBT k₁) (PBT k₂)) y .nil))))
    (hy1 : y.1.length ≤ 2 ^ 21) (hy2 : y.2.length ≤ 2 ^ 21)
    (hk1 : k₁.val ≤ 2 ^ 21) (hk2 : k₂.val ≤ 2 ^ 21) {P : out.denote → Prop} {cap : ℕ}
    (hc : CompOkAt pqAuthPrimIface w A Q W c
      (.cons v₀ (.cons v₁ (.cons (t := .prod (PBT k₁) (PBT k₂))
        (y.1.take k₁.val, y.2.take k₂.val) .nil))) P cap) :
    CompOkAt pqAuthPrimIface w A Q W (clampPhase3 c)
      (.cons v₀ (.cons v₁ (.cons (t := .prod (PBT k₁) (PBT k₂)) y .nil))) P
      (38 * (y.1.length + y.2.length) + 132 + cap) :=
  let ⟨hfitE, hwE⟩ := clampFixedE_pbPair_ok hWf (.succ (.succ .zero))
    (.cons v₀ (.cons v₁ (.cons (t := .prod (PBT k₁) (PBT k₂)) y .nil)))
    hw64 hw192 hy1 hy2 hk1 hk2
  compOkAt_bind (w1 := 38 * (y.1.length + y.2.length) + 132) (w2 := cap) hF
    (compOkAt_ret (P := fun z => z = (y.1.take k₁.val, y.2.take k₂.val)) hfitE rfl hwE)
    fun _ _ hz => by
      subst hz
      exact compOkAt_compRename_eq renClamp3 rfl hc

private def patTryPause : List CapPat :=
  [.tag o1, .tag o1, .minOnNdh, .minOnNdh, .tag o1, .minOnNdh, .tag o1, .minOnNdh, .tag o1,
   .minOnNdh]
private def patSend : List CapPat := patTryPause ++ [.tag r1, .tag r1, .tag o1, .tag o1]
private def patRecv (opk : Bool) : List CapPat :=
  if opk then
    [.tag o1, .minOnNdh, .tag o1, .tag o1, .tag o1, .tag o1, .tag o1, .tag r1, .tag r1,
     .minOnNdh, .tag o1, .tag o1]
  else
    [.tag o1, .minOnNdh, .tag o1, .tag o1, .tag o1, .tag o1, .tag r1, .tag r1, .minOnNdh, .tag o1]
private def tsRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 7 else 6) o1 ++
    (if opk then [r1, r1, o1, o1, o1] else [r1, r1, o1, o1])

private theorem wireEval_caseOpt_none {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List AtT} {a b : AtT} {cn : Comp pqAtomicOps I (.opt a :: Γ) b}
    {cs : Comp pqAtomicOps I (a :: .opt a :: Γ) b} (ρ : Env Γ) :
    wireEval (.caseOpt .v0 cn cs) (.cons (t := .opt a) none ρ) =
      wireEval cn (.cons (t := .opt a) none ρ) := rfl

private theorem wireEval_mapComp_letV {Γ a b} (e : Expr pqxdhOps Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) (val : (embedTy a).denote) (he : (mapExpr e).eval ρ = val) :
    wireEval (mapComp tlAuthPrim (letV e k)) ρ =
    wireEval (mapComp tlAuthPrim (k .vz)) (.cons val ρ) := by
  change (pure ((mapExpr e).eval ρ) >>= fun x => wireEval (mapComp tlAuthPrim (k .vz)) (.cons x ρ)) = _
  rw [he, pure_bind]

private theorem wireEval_mapComp_caseOpt_none {Γ a b} (e : Expr pqxdhOps Γ (.opt a))
    (cn : Comp pqxdhOps pqPrimIface Γ b) (cs : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) (he : (mapExpr e).eval ρ = none) :
    wireEval (mapComp tlAuthPrim (caseOptV e cn cs)) ρ = wireEval (mapComp tlAuthPrim cn) ρ := by
  dsimp only [caseOptV, Comp.caseOptC, mapComp, wireEval]
  rw [he]

private theorem wireEval_mapComp_ite_true {Γ a} (e : Expr pqxdhOps Γ .bool)
    (c d : Comp pqxdhOps pqPrimIface Γ a) (ρ : Env (embedCtx Γ))
    (he : (mapExpr e).eval ρ = true) :
    wireEval (mapComp tlAuthPrim (.iteC e c d)) ρ = wireEval (mapComp tlAuthPrim c) ρ := by
  change (if (mapExpr e).eval ρ = true then wireEval (mapComp tlAuthPrim c) ρ
    else wireEval (mapComp tlAuthPrim d) ρ) = _
  simp only [he, ↓reduceIte]

private theorem mem_gsupp_wireEval_ret {Γ t} {A : AnsPred pqAuthPrimIface}
    {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (.ret e) ρ)) : v = e.eval ρ :=
  mem_gsupp_pure hv

private theorem mem_gsupp_wireEval_bind {Γ t u} {A : AnsPred pqAuthPrimIface}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ t} {k : Comp pqAtomicOps pqAuthPrimIface (t :: Γ) u}
    {ρ : Env Γ} {v : u.denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (.bind c k) ρ)) :
    ∃ x, x ∈ gsupp pqAuthPrimIface A (wireEval c ρ) ∧
      v ∈ gsupp pqAuthPrimIface A (wireEval k (.cons x ρ)) :=
  mem_gsupp_bind hv

private theorem mem_gsupp_liftAuthPrim1 {Γ : List AtT} {a b : PT}
    {A : AnsPred pqAuthPrimIface} {c : Comp pqxdhOps pqPrimIface [a] b}
    {e : Expr pqAtomicOps Γ (embedTy a)} {ρ : Env Γ} {v : (embedTy b).denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (liftAuthPrim1 c e) ρ)) :
    v ∈ gsupp pqAuthPrimIface A (wireEval (rawPrimLift1 c) (.cons (e.eval ρ) .nil)) := by
  dsimp only [liftAuthPrim1] at hv
  obtain ⟨z, hz, hv⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure hz
  rw [compRename_eq_renameM, wireEval_renameM _ _ (.cons (e.eval ρ) .nil) _
    (fun _ u => by
      cases u with
      | zero => rfl
      | succ u' => nomatch u')] at hv
  exact hv

local macro "shcr_eval " t:term : tactic =>
  `(tactic|
    (have h := $t
     dsimp only [shcrBaseC]
     generalize evalCompR _ _ _ _ _ _ = r at h ⊢
     rcases r with _ | ⟨_, _, _ | _⟩
     all_goals exact h))

private theorem liftP1_ok {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {a r : PT} {Γ : List AtT}
    {c : Comp pqxdhOps pqPrimIface [a] r} {x : (embedTy a).denote}
    {P : (embedTy r).denote → Prop} {cap : ℕ}
    (hc : CompOkAt pqAuthPrimIface w A Q W (rawPrimLift1 c) (.cons x .nil) P cap)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) (he : e.eval ρ = x)
    (hF : EnvFitsW w sEnc ρ) (hfe : exprFitsW w sEnc e ρ) (hwe : exprWork W.f e ρ = 0) :
    CompOkAt pqAuthPrimIface w A Q W (liftAuthPrim1 c e) ρ P cap :=
  compOkAt_liftAuthPrim1_raw c e ρ hF hfe hwe (he.symm ▸ hc)

private theorem compQFit_liftP1 {a r : PT} {Γ : List AtT}
    {c : Comp pqxdhOps pqPrimIface [a] r} {x : (embedTy a).denote}
    (hc : compQFit pqPrimShortRawAns AuthPTagDomQ (rawPrimLift1 c) (.cons x .nil))
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) (he : e.eval ρ = x) :
    compQFit pqPrimShortRawAns AuthPTagDomQ (liftAuthPrim1 c e) ρ :=
  ⟨trivial, fun _ hz => by
    cases mem_gsupp_pure hz
    exact compQFit_compRename_eq dropShadow0 rfl (he.symm ▸ hc)⟩

private theorem lits_mapPrim {N0 : ℕ} (hN : 2 ^ 32 ≤ N0) {a b : PT}
    (c : Comp pqxdhOps pqPrimIface [a] b)
    (h : compLitsLeBPqFast pqPrimIface (psampLitsLeBFast (2 ^ 32)) (2 ^ 32) c = true) :
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 c) :=
  compNatLitsOk_of_leB hN _
    ((compLitsLeBI_mapPrim (2 ^ 32) c).trans
      ((compLitsLeBPq_eq_fast pqPrimIface (psampLitsLeB_eq_fast (2 ^ 32)) (2 ^ 32) c).trans h))

private theorem capsOk_mapPrim_pat {S : Setup} {F : AuthKindFuels} {a b : PT}
    {c : Comp pqxdhOps pqPrimIface [a] b} {ps : List CapPat} {ts : List FuelTag}
    (hk : compLoopCapsPqAcc pqPrimIface c [] = ps.map (CapPat.eval S F))
    (ht : ts = ps.map CapPat.toTag) :
    CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 c)) ts :=
  capsOk_of_patEq
    ((compLoopCaps_mapPrim c).trans ((compLoopCapsPq_eq_acc pqPrimIface c).trans hk)) ht

private theorem shcr_init_certs {S : Setup} {b : QueryBudget} {N0 : ℕ}
    (h1 : S.N_id ≤ N0) (h2 : S.N_recv ≤ N0) (h3 : min b.q_total S.N_send_tot ≤ N0)
    (h4 : 2 ^ 32 ≤ N0) :
    CapsOk (FK S b) (compLoopCaps pqAuthPrimIface (shcrKindInitC S b)) [] ∧
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (shcrKindInitC S b) ∧
    checkWp2 (t1 := .unit) () (stShp false n0N) 606100 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [] (.cons (b1568, b3168) .nil)
        (shcrKindInitC S b)) = true ∧
    compQPred (fun _ => false) (clampPhase1 (shcrKindInitC S b)) = true ∧
    checkHon2 (t1 := .unit) () (stShp true n0N)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [] (.cons (b1568, b3168) .nil)
        (shcrKindInitC S b)) = true := by
  by_cases h0 : S.N_spk_tot * min b.q_total S.N_send_tot = 0
  · simp only [clampPhase1, shcrKindInitC, shcrInit1KeyC, h0, ↓reduceIte]
    exact ⟨capsOk_of_rawEq (by krfl), compNatLitsOk_of_leB h4 _ (by krfl), by krfl, by krfl, by krfl⟩
  · simp only [clampPhase1, shcrKindInitC, shcrInit1KeyC, h0, ↓reduceIte]
    exact ⟨capsOk_of_rawEq (by krfl),
      ⟨⟨⟨h1, trivial⟩, ⟨h2, trivial⟩, ⟨h3, trivial⟩, ⟨trivial, trivial⟩,
        exprNatLitsOk_of_leB h4 _ (by krfl)⟩, exprNatLitsOk_of_leB h4 _ (by krfl)⟩,
      by krfl, by krfl, by krfl⟩

private theorem shcr_cd_fin_certs (S : Setup) (F : AuthKindFuels) {N0 : ℕ} (hN : 2 ^ 32 ≤ N0) :
    (CapsOk F (compLoopCaps pqAuthPrimIface (shcrKindChDoneC S F)) [] ∧
     CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (shcrKindChDoneC S F) ∧
     compQPred (fun _ => false) (shcrKindChDoneC S F) = true ∧
     checkWp1 b1568 0 0 0 0 (evalCompR pqAuthPrimIface pqPrimHooksDom true []
       (.cons (stShp false n0N) (.cons BoolAbs.top .nil)) (shcrKindChDoneC S F)) = true) ∧
    (CapsOk F (compLoopCaps pqAuthPrimIface (shcrKindFinishC S F)) [o1] ∧
     CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (shcrKindFinishC S F) ∧
     checkWp1 bMaxM 200 61712800 0 0 (evalCompR pqAuthPrimIface pqPrimHooksDom true [o1]
       (.cons (stShp false n0N) (.cons BoolAbs.top (.cons (b32, b1568) .nil)))
       (shcrKindFinishC S F)) = true ∧
     checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true [o1]
       (.cons (stShp false n0N) (.cons BoolAbs.top (.cons (b32, b1568) .nil)))
       (shcrKindFinishC S F)) = true) :=
  ⟨⟨capsOk_of_rawEq (by krfl), compNatLitsOk_of_leB hN _ (by krfl), by krfl, by krfl⟩,
   ⟨capsOk_of_rawEq (by krfl), compNatLitsOk_of_leB hN _ (by krfl), by krfl, by krfl⟩⟩

private theorem shcr_base_caps (S : Setup) (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqAuthPrimIface (shcrBaseC fun st a => initPrin1KeyKB F st a)) [o1] ∧
    CapsOk F (compLoopCaps pqAuthPrimIface (shcrBaseC fun st a => corruptKB F st a)) [o1, o1] ∧
    compQPred (fun _ => false)
      (shcrBaseArmC (S := S) (Γ := [authQueryAtomicTy]) (fun st a => corruptKB F st a)) = true ∧
    CapsOk F (compLoopCaps pqAuthPrimIface (shcrBaseC fun st a => genOpkKB F st a)) [o1] ∧
    CapsOk F (compLoopCaps pqAuthPrimIface (shcrBaseC fun st a => registerKB st a)) [] :=
  ⟨capsOk_of_rawEq (by krfl), capsOk_of_rawEq (by krfl),
   by
     unfold shcrBaseArmC
     krfl,
   capsOk_of_rawEq (by krfl), capsOk_of_rawEq (by krfl)⟩

-- Keep abstract-interpreter / static-check evaluators opaque for the rest of the file so
-- unification never unfolds `evalCompR` / `compLoopCaps` on large compiled terms.
attribute [local irreducible] compLitsLeB compLitsLeBI compLoopCaps evalCompR

private theorem shcr_send_certs (S : Setup) (F : AuthKindFuels) (opk : Bool) {N0 : ℕ}
    (hN : 2 ^ 32 ≤ N0) :
    let cS := sendCore S F.K_on F.K_ro opk
    let cP := tryPauseWrap S F.K_on opk
    let tsS := List.replicate 10 o1 ++ [r1, r1, o1, o1]
    let tsP := List.replicate 10 o1
    (CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 cS)) tsS ∧
     CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 cS) ∧
     TagsSmall N0 tsS ∧
     checkWp2 respOnOutW (shcrStShp false nNext) 3475163500 77102000 222200 0
       (evalCompR pqAuthPrimIface pqPrimHooksDom true tsS (.cons (shcrStShp false n0N, sendShW) .nil)
         (rawPrimLift1 cS)) = true ∧
     checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true tsS
       (.cons (shcrStShp false n0N, sendShW) .nil) (rawPrimLift1 cS)) = true ∧
     checkHon2 (t1 := authRespAtomicTy) (respSendOutH S) (shcrStShp true nNext)
       (evalCompR pqAuthPrimIface pqPrimHooksHonest true tsS (.cons (shcrStShp true n0N, sendShH) .nil)
         (rawPrimLift1 cS)) = true) ∧
    (CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 cP)) tsP ∧
     CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 cP) ∧
     TagsSmall N0 tsP ∧
     checkWp1 (OptTag.any, (bMaxM, pauseShp false)) 498345000 378547000 0 0
       (evalCompR pqAuthPrimIface pqPrimHooksDom true tsP (.cons (shcrStShp false n0N, sendShW) .nil)
         (rawPrimLift1 cP)) = true ∧
     checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true tsP
       (.cons (shcrStShp false n0N, sendShW) .nil) (rawPrimLift1 cP)) = true ∧
     checkHon1 (OptTag.any, (bMaxM, pauseShp true))
       (evalCompR pqAuthPrimIface pqPrimHooksHonest true tsP (.cons (shcrStShp true n0N, sendShH) .nil)
         (rawPrimLift1 cP)) = true) := by
  intro cS cP tsS tsP
  refine ⟨⟨capsOk_mapPrim_pat (S := S) (c := cS) (ps := patSend) ?_ (by krfl), lits_mapPrim hN cS ?_,
      tagsSmall_of_smallB (by omega) _ (by decide), checkWp2_mapPrim_dom cS tsS _ _ _ _ _ _ _ ?_,
      checkShort_mapPrim_short cS tsS _ ?_, checkHon2_mapPrim_hon cS tsS _ _ _ ?_⟩,
    ⟨capsOk_mapPrim_pat (S := S) (c := cP) (ps := patTryPause) ?_ (by krfl), lits_mapPrim hN cP ?_,
      tagsSmall_of_smallB (by omega) _ (by decide), checkWp1_mapPrim_dom cP tsP _ _ _ _ _ _ ?_,
      checkShort_mapPrim_short cP tsP _ ?_, checkHon1_mapPrim_hon cP tsP _ _ ?_⟩⟩
  all_goals
    cases opk
    · krfl
    · krfl

private theorem shcr_recv_certs (S : Setup) (F : AuthKindFuels) (opk : Bool) {N0 : ℕ}
    (hN : 2 ^ 32 ≤ N0) :
    let c := recvCore S F.K_on F.K_ro opk
    CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 c)) (tsRecv opk) ∧
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 c) ∧
    TagsSmall N0 (tsRecv opk) ∧
    checkWp2 respOnOutW (shcrStShp false nNext) 2591693500 151680000 190700 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true (tsRecv opk)
        (.cons (shcrStShp false n0N, recvShW) .nil) (rawPrimLift1 c)) = true ∧
    (∀ fi : Fin 3, checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true (tsRecv opk)
      (.cons (shcrStShp false n0N, recvSh3 fi) .nil) (rawPrimLift1 c)) = true) ∧
    checkHon2 (t1 := authRespAtomicTy) (respRecvOutH S) (shcrStShp true nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsRecv opk)
        (.cons (shcrStShp true n0N, recvShH) .nil) (rawPrimLift1 c)) = true ∧
    checkHon2 (t1 := authRespAtomicTy) (respRecvShortKemOutH S) (shcrStShp true nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsRecv opk)
        (.cons (shcrStShp true n0N, recvShShortH) .nil) (rawPrimLift1 c)) = true := by
  intro c
  refine ⟨capsOk_mapPrim_pat (S := S) (c := c) (ps := patRecv opk) ?_ ?_,
    lits_mapPrim hN c ?_, tagsSmall_of_smallB (by omega) _ ?_,
    checkWp2_mapPrim_dom c _ _ _ _ _ _ _ _ ?_,
    fun fi => by
      cases opk
      all_goals
        fin_cases fi
        all_goals exact checkShort_mapPrim_short c _ _ (by krfl),
    checkHon2_mapPrim_hon c _ _ _ _ ?_, checkHon2_mapPrim_hon c _ _ _ _ ?_⟩
  all_goals
    cases opk
    all_goals krfl

private theorem shcr_ro_cert (S : Setup) (F : AuthKindFuels) (isRoot : Bool) {N0 : ℕ}
    (hN : 2 ^ 32 ≤ N0) :
    CapsOk F (compLoopCaps pqAuthPrimIface (roArm isRoot F.K_cap)) [cK, cK] ∧
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (roArm isRoot F.K_cap) ∧
    compQPred (fun _ => false) (roArm isRoot F.K_cap) = true ∧
    checkWp2 respOffOutW (stShp false nNext) 600000 0 0 15000000
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [cK, cK]
        (.cons (roInShp isRoot) (.cons (stShp false n0N) (.cons (authQueryOffShpC S) .nil)))
        (roArm isRoot F.K_cap)) = true ∧
    checkHon2 (respBaseOutH S) (stShp true nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [cK, cK]
        (.cons (roInShp isRoot) (.cons (stShp true n0N) (.cons (authQueryOffShpC S) .nil)))
        (roArm isRoot F.K_cap)) = true := by
  cases isRoot
  all_goals
    exact ⟨capsOk_of_rawEq ((compLoopCaps_eq_acc pqAuthPrimIface _).trans (by krfl)),
      compNatLitsOk_prim_of_leBI (by omega) _
        ((compLitsLeBI_eq_fast pqAuthPrimIface rfl 4096 _).trans (by krfl)),
      (compQPred_eq_fast pqAuthPrimIface (fun _ => rfl) _).trans (by krfl),
      checkWp2_at_of_fast pqAuthPrimIface pqPrimHooksDom authAtomicSmpEval (fun _ _ => rfl)
        (roArm _ F.K_cap) [cK, cK] _ respOffOutW (stShp false nNext) 600000 0 0 15000000 (by krfl),
      checkHon2_at_of_fast pqAuthPrimIface pqPrimHooksHonest authAtomicSmpEval (fun _ _ => rfl)
        (roArm _ F.K_cap) [cK, cK] _ (respBaseOutH S) (stShp true nNext) (by krfl)⟩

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
  ⟨capsOk_of_rawEq ((compLoopCaps_eq_acc pqAuthPrimIface _).trans (by krfl)),
   compNatLitsOk_prim_of_leBI (by omega) _
     ((compLitsLeBI_eq_fast pqAuthPrimIface rfl 4096 _).trans (by krfl)),
   tagsSmall_of_smallB (by omega) tsSync (by decide),
   checkWp1_at_of_fast pqAuthPrimIface pqPrimHooksDom authAtomicSmpEval (fun _ _ => rfl)
     (syncBodyC (I := pqAuthPrimIface) F.K_cap) tsSync _ (roBothAvlShpW nNext)
     759800 0 0 22274000 (by krfl),
   checkWp1_at_of_fast pqAuthPrimIface pqPrimHooksHonest authAtomicSmpEval (fun _ _ => rfl)
     (syncBodyC (I := pqAuthPrimIface) F.K_cap) tsSync _ (roBothAvlShpW nNext)
     759800 0 0 22274000 (by krfl)⟩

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

private theorem shcr_inRange_all (S : Setup) (b : QueryBudget) :
    let R := clampIn2 (shcrAuth1KeyKindProgH S b)
    compQPred (authPTagInRangeB tightWidths) R.init = true ∧
    compQPred (authPTagInRangeB tightWidths) R.handlePre = true ∧
    compQPred (authPTagInRangeB tightWidths) R.chDone = true ∧
    compQPred (authPTagInRangeB tightWidths) R.resume = true ∧
    compQPred (authPTagInRangeB tightWidths) R.handlePost = true ∧
    compQPred (authPTagInRangeB tightWidths) R.finish = true := by
  have h := redQueriesIn2_clampIn2 (AuthPTagInRange tightWidths) (shcrAuth1KeyKindProgH S b)
    (shcrAH_inRange S b)
  exact ⟨compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.init,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.handlePre,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.chDone,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.resume,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.handlePost,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.finish⟩

private theorem shcr_ops_all (S : Setup) (b : QueryBudget) :
    RedOps2 (fun o => pqAuthMFOpB o = true)
      (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) :=
  redOps2_of_redOps2B (O := pqAtomicOps) pqAuthMFOpB _ (by
    rw [redOps2B_canonAuthPrimR2_pqAuthMFOpB, redOps2B_pqAuthMFOpB_clampIn2]
    exact shcrAH_pqAuthMFOpB S b)

private theorem compQPred_syncShcr_noQ (cap : ℕ) {Γ : List AtT} (scsE roBothE) :
    compQPred (fun _ => false) (syncShcrShadowRespC cap (Γ := Γ) scsE roBothE) = true := by
  rw [compQPred_eq_fast pqAuthPrimIface (fun _ => rfl)]
  krfl

/-! ## §2. Unified Sync/LiftSync Combinators & Single-Phase Closers -/

private theorem compOkAt_syncShcr {w M N0 : ℕ} {F : AuthKindFuels}
    {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} (hBody : SyncOk w M N0 F A Q W)
    {Γ : List AtT} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roE : Expr pqAtomicOps Γ roBothAvlTy)
    (hscsF : exprFitsW w sEnc scsE ρ) (hroF : exprFitsW w sEnc roE ρ)
    (hscsW : exprWork W.f scsE ρ = 0) (hroW : exprWork W.f roE ρ = 0)
    (hBaseSt : SatW w M N0 (authStShpW nNext) (scsE.eval ρ).2.1)
    (hroS : SatW w M N0 (roBothAvlShpW n0N) (roE.eval ρ)) :
    CompOkAt pqAuthPrimIface w A Q W (syncShcrShadowRespC F.K_cap scsE roE) ρ
      (fun p => p.1 = (scsE.eval ρ).1 ∧ p.2.1 = (scsE.eval ρ).2 ∧
        SatW w M N0 (roBothAvlShpW nNext) p.2.2) (45307800 + 44548000 * bits F.K_cap) := by
  have hPairV : ValFitsW w sEnc (.prod (.prod authRespAtomicTy (embedTy shcrStTy)) roBothAvlTy)
      (scsE.eval ρ, roE.eval ρ) :=
    ⟨exprFitsW_val w sEnc scsE ρ hF hscsF, exprFitsW_val w sEnc roE ρ hF hroF⟩
  have hPairW : exprWork W.f (.pair scsE roE) ρ = 0 := by
    dsimp only [exprWork]
    rw [hscsW, hroW]
  unfold syncShcrShadowRespC
  refine compOkAt_mono (cap := 0 + ((45307800 + 44548000 * bits F.K_cap) + 0)) ?_ (fun _ h => h)
    (by omega)
  refine compOkAt_bind hF
    (compOkAt_ret (P := fun v => v = (scsE.eval ρ, roE.eval ρ)) ⟨hscsF, hroF⟩ rfl hPairW.le)
    fun _ _ heq => by
      subst heq
      refine compOkAt_bind ⟨hPairV, hF⟩ ?_ fun _ _ hrb =>
        compOkAt_ret ⟨trivial, trivial, trivial⟩ ⟨rfl, rfl, hrb⟩ (by rfl)
      refine compOkAt_syncRoBoth hBody
        (.cons (t := .prod (.prod authRespAtomicTy (embedTy shcrStTy)) roBothAvlTy)
          (scsE.eval ρ, roE.eval ρ) ρ) ⟨hPairV, hF⟩ _ _ _ ?_ ?_ trivial rfl rfl rfl
        hBaseSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hBaseSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hroS
      all_goals
        repeat first | exact trivial | constructor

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

private theorem compOkAt_shcrLiftSync {isH : Bool} {w M : ℕ} {b : QueryBudget} {k : ℕ}
    {F : AuthKindFuels} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {a : PT} {Γ : List AtT}
    {rShp : RShp authRespAtomicTy} {R : authRespAtomicTy.denote → Prop}
    (c : Comp pqxdhOps pqPrimIface [a] (.prod authRespTy shcrStTy))
    (e : Expr pqAtomicOps Γ (embedTy a))
    (roE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (hroF : ∀ p, exprFitsW w sEnc roE (.cons p ρ))
    (hroW : ∀ p, exprWork W.f roE (.cons p ρ) = 0)
    (hroS : ∀ p, SatW w M (authN0 b k) (roBothAvlShpW n0N) (roE.eval (.cons p ρ)))
    (hSync : SyncOk w M (authN0 b k) F A Q W)
    {w1 : ℕ} (hR : ∀ r, SatW w M (authN0 b k) rShp r → R r)
    (hCore : CompOkAt pqAuthPrimIface w A Q W (liftAuthPrim1 c e) ρ
      (fun p => SatW w M (authN0 b k) rShp p.1 ∧
        SatW w M (authN0 b k) (shcrStShp isH nNext) p.2) w1) :
    CompOkAt pqAuthPrimIface w A Q W (.bind (liftAuthPrim1 c e) (syncShcrShadowRespC F.K_cap .v0 roE))
      ρ (fun v => R v.1 ∧ SatW w 0 (authN0 b (k + 1)) (stShp isH n0N) v.2)
      (w1 + (45307800 + 44548000 * bits F.K_cap)) :=
  compOkAt_bind hF hCore fun p hpF hpS =>
    have hBaseW : SatW w M (authN0 b k) (authStShpW nNext) p.2.1 := by
      cases isH
      · exact hpS.2.1
      · exact sat_rshp_le (by krfl : RShp.le _ (authStShpH nNext) (authStShpW nNext) = true) hpS.2.1
    compOkAt_post_mono
      (compOkAt_syncShcr hSync (.cons p ρ) ⟨hpF, hF⟩ .v0 roE trivial (hroF p) rfl (hroW p)
        hBaseW (hroS p))
      fun _ ⟨h1, h2, h3⟩ => ⟨hR _ (h1 ▸ hpS.1), stShp_step ⟨h2 ▸ hpS.2, h3⟩⟩

private theorem compQFit_shcrLiftSync {a : PT} {Γ : List AtT}
    {c : Comp pqxdhOps pqPrimIface [a] (.prod authRespTy shcrStTy)}
    {e : Expr pqAtomicOps Γ (embedTy a)} {cap : ℕ}
    {roE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy} {ρ : Env Γ}
    (hc : compQFit pqPrimShortRawAns AuthPTagDomQ (liftAuthPrim1 c e) ρ) :
    compQFit pqPrimShortRawAns AuthPTagDomQ
      (.bind (liftAuthPrim1 c e) (syncShcrShadowRespC cap .v0 roE)) ρ :=
  ⟨hc, fun _ _ => compQFit_of_noQueriesB _ (compQPred_syncShcr_noQ _ _ _) _⟩

private theorem shcr_init_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (x₁ : Bytes × Bytes)
    (hx₁ : ((shcrWire (authGame S)).cIn₁.encode x₁).length ≤ authNIO n) :
    let hw0 := hw0OfSide hs
    let c := (canonAuShcrR2 S b w hw0).init
    PrimPhaseOk hw0 c (.cons x₁ .nil) (fun v => SatW w 0 (authN0 b 0) (stShp false n0N) v.2)
      (canonAuthHeadlineFuels S b n).shcrXI ∧
    (ShcrIn₁Honest x₁ → ∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR (wireEval c (.cons x₁ .nil)),
      SatW w 0 (authN0 b 0) (stShp true n0N) v.2) := by
  have hw0 := hw0OfSide hs
  obtain ⟨hF1, hx1L, hx2L, hSum⟩ := shcr_pbPair_fits hs 1568 3168 hx₁
  have hCtx := auth_ctx hs (M := 0) (k := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hTakeS := pbPair_take_sat (w := w) (M := 0) (N0 := authN0 b 0) 1568 3168 x₁
  have hTakeF : EnvFitsW w sEnc (.cons (t := ShcrIn1Ty) (x₁.1.take 1568, x₁.2.take 3168) .nil) :=
    ⟨valFitsW_of_sat_rshp hCtx (by krfl) hTakeS, trivial⟩
  obtain ⟨hCaps, hLits, hEvD, hNoQ, hEvH⟩ := shcr_init_certs (S := S) (b := b)
    (hs.2.2.2.1.1.trans (authN0_ge32 b 0)) (hs.2.2.2.1.2.1.trans (authN0_ge32 b 0))
    ((Nat.min_le_left _ _).trans (by
      unfold authN0
      omega)) (authN0_ge32 b 0)
  have hAll := prim_reSamp_dom_short hs _ (.cons (t := ShcrIn1Ty) x₁ .nil) (shcr_inRange_all S b).1
    (shcr_ops_all S b).init ⟨hF1, trivial⟩
    (compOkAt_clampPhase1_pbPair rfl hs.1.1 hs.1.2 _ x₁ hF1 hx1L hx2L (by decide) (by decide)
      (compOkAt_post_mono
        (cert_prim_dom2 hCtx (Nat.zero_le _) hEvD hCaps trivial hLits _ hTakeF ⟨hTakeS, trivial⟩
          (cap := 606100) (by omega))
        fun (_ : (Ty.prod .unit ShcrStTy).denote) h => h.2))
    (compQFit_of_noQueriesB _ hNoQ _)
  refine ⟨⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2.trans ?_⟩, fun _ => ?_⟩
  · dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]
    omega
  · obtain ⟨_, hRawHon⟩ := cert_prim_hon2 hCtx hEvH hCaps trivial hLits _ hTakeF ⟨hTakeS, trivial⟩
    exact gsupp_canonAuthPrimC_reSamp_honest hw0 _ (shcr_inRange_all S b).1
      (compOkAt_clampPhase1_pbPair rfl hs.1.1 hs.1.2 _ x₁ hF1 hx1L hx2L (by decide) (by decide)
        (compOkAt_post_mono hRawHon fun _ h => h.2)).2.1

private theorem shcr_cd_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {k : ℕ} (hk : k ≤ 2 * b.q_total + 1)
    (s : ShcrStTy.denote) (c₀ : Bool) (hS : SatW w 0 (authN0 b k) (stShp false n0N) s) :
    let hw0 := hw0OfSide hs
    PrimPhaseOk hw0 (canonAuShcrR2 S b w hw0).chDone (.cons s (.cons c₀ .nil))
      (fun ch => ch.length ≤ 1568) (canonAuthHeadlineFuels S b n).shcrXC := by
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := .bool) c₀ .nil)) :=
    ⟨valFitsW_of_sat_rshp hCtx (stShp_props false).1 hS, trivial, trivial⟩
  obtain ⟨⟨hCaps, hLits, hNoQ, hEvD⟩, _⟩ := shcr_cd_fin_certs S (FK S b) (authN0_ge32 b k)
  have hAll := prim_reSamp_dom_short hs _ _ (shcr_inRange_all S b).2.2.1 (shcr_ops_all S b).chDone hF
    (cert_prim_dom1 hCtx (Nat.zero_le _) hEvD hCaps trivial hLits _ hF ⟨hS, trivial, trivial⟩
      (P := fun ch => ch.length ≤ 1568) (cap := 0) (fun _ hy => hy.1) (by simp))
    (compQFit_of_noQueriesB _ hNoQ _)
  exact ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2.trans (Nat.zero_le _)⟩

section IrredFinRes
attribute [local irreducible] wireEval gsupp exactX compFitsW shcrKindFinishC shcrKindResumeC
  shcrResumeKC syncShcrShadowRespC

private theorem shcr_fin_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {k : ℕ} (hk : k ≤ 2 * b.q_total + 1)
    (s : ShcrStTy.denote) (c₀ : Bool) (y : Bytes × Bytes)
    (hS : SatW w 0 (authN0 b k) (stShp false n0N) s)
    (hy : ((shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    let hw0 := hw0OfSide hs
    PrimPhaseOk hw0 (canonAuShcrR2 S b w hw0).finish (.cons s (.cons c₀ (.cons y .nil)))
      (fun o => o.length ≤ 116508) (canonAuthHeadlineFuels S b n).shcrXF := by
  intro hw0
  change PrimPhaseOk hw0
    (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (clampPhase3 (shcrKindFinishC S (FK S b)))))
    _ _ _
  obtain ⟨hFy, hy1L, hy2L, hSum⟩ := shcr_pbPair_fits hs 32 1568 hy
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hF : EnvFitsW w sEnc
      (.cons (t := ShcrStTy) s (.cons (t := .bool) c₀ (.cons (t := ShcrIn2Ty) y .nil))) :=
    ⟨valFitsW_of_sat_rshp hCtx (stShp_props false).1 hS, trivial, hFy, trivial⟩
  have hTakeS := pbPair_take_sat (w := w) (M := 0) (N0 := authN0 b k) 32 1568 y
  have hTakeF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := .bool) c₀
      (.cons (t := ShcrIn2Ty) (y.1.take 32, y.2.take 1568) .nil))) :=
    ⟨hF.1, trivial, valFitsW_of_sat_rshp hCtx (by krfl) hTakeS, trivial⟩
  let Fk := FK S b
  obtain ⟨_, hCaps, hLits, hEvD, hEvS⟩ := shcr_cd_fin_certs S Fk hN
  have hSm := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1] (by decide)
  have hAll := prim_reSamp_dom_short hs _ _ (shcr_inRange_all S b).2.2.2.2.2
    (shcr_ops_all S b).finish hF
    (compOkAt_clampPhase3_pbPair rfl hs.1.1 hs.1.2 (shcrKindFinishC S Fk) s c₀ y hF hy1L hy2L
      (by decide) (by decide)
      (cert_prim_dom1 hCtx (Nat.zero_le _) hEvD hCaps hSm hLits _ hTakeF ⟨hS, trivial, hTakeS, trivial⟩
        (P := fun o => o.length ≤ 116508) (cap := 200 + 61712800 * Fk.K_on) (fun _ ho => ho.1) (by
          dsimp only [Fk, FK]
          omega)))
    ⟨trivial, fun _ hz => by
      cases mem_gsupp_wireEval_ret hz
      exact compQFit_compRename_eq renClamp3 rfl
        (cert_prim_short hCtx (Nat.zero_le _) hEvS hCaps hSm hLits _ hTakeF ⟨hS, trivial, hTakeS, trivial⟩)⟩
  refine ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2.trans ?_⟩
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, Fk]
  have hKon : (FK S b).K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  have hSq : authKindCounts b 0 ≤ authKindCounts b 0 * (authKindCounts b 0 + 1) := by nlinarith
  clear * - hSum hKon hSq
  omega

private theorem shcr_res_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {k : ℕ} (hk : k ≤ 2 * b.q_total + 1)
    (hmOn : 1 ≤ authKindCounts b 0) (pv : ShcrPauseTy.denote) (s : ShcrStTy.denote)
    (y : Bytes × Bytes)
    (hS : SatW w 0 (authN0 b k) (stShp false n0N) s)
    (hPv : SatW w 0 (authN0 b k) (pauseShp false) pv)
    (hy : ((shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    let hw0 := hw0OfSide hs
    let c := (canonAuShcrR2 S b w hw0).resume
    PrimPhaseOk hw0 c (.cons s (.cons pv (.cons y .nil)))
      (fun v => SatW w 0 (authN0 b k) respOnOutW v.1 ∧ SatW w 0 (authN0 b (k + 1)) (stShp false n0N) v.2)
      (canonAuthHeadlineFuels S b n).shcrXR ∧
    (∀ {M : ℕ} {t : AuthQuery S}, M ≤ 2 ^ 17 →
      ((∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
       (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M)) →
      SatW w 0 (authN0 b k) (stShp true n0N) s → SatW w M (authN0 b k) (pauseShp true) pv →
      ∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR (wireEval c (.cons s (.cons pv (.cons y .nil)))),
        RespFitR t (authRdec (projVal authRT v.1)) ∧
        SatW w 0 (authN0 b (k + 1)) (stShp true n0N) v.2) := by
  intro hw0 c
  change PrimPhaseOk hw0
    (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (clampPhase3 (shcrKindResumeC S (FK S b)))))
    _ _ _ ∧ _
  obtain ⟨hFy, hy1L, hy2L, hSum⟩ := shcr_pbPair_fits hs 32 1568 hy
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  let Fk := FK S b
  have hF : EnvFitsW w sEnc
      (.cons (t := ShcrStTy) s (.cons (t := ShcrPauseTy) pv (.cons (t := ShcrIn2Ty) y .nil))) :=
    ⟨valFitsW_of_sat_rshp hCtx (stShp_props false).1 hS,
     valFitsW_of_sat_rshp hCtx (by krfl) hPv, hFy, trivial⟩
  let ρT : Env [ShcrStTy, ShcrPauseTy, ShcrIn2Ty] :=
    .cons s (.cons pv (.cons (y.1.take 32, y.2.take 1568) .nil))
  have hTakeF : EnvFitsW w sEnc ρT :=
    ⟨hF.1, hF.2.1, valFitsW_of_sat_rshp hCtx (by krfl) (pbPair_take_sat 32 1568 y), trivial⟩
  have hCaps : CapsOk Fk (compLoopCaps pqAuthPrimIface (rawPrimLift1 (resCore Fk))) [r1, r1, o1p, o1p] := by
    have hEq : compLoopCaps pqAuthPrimIface (rawPrimLift1 (resCore Fk)) = [Fk.K_ro, Fk.K_ro, Fk.K_on1, Fk.K_on1] :=
      (compLoopCaps_mapPrim (resCore Fk)).trans ((compLoopCapsPq_eq_acc pqPrimIface (resCore Fk)).trans (by krfl))
    rw [hEq]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    all_goals
      dsimp only [r1, o1p, FuelTag.eval, Fk, FK, AuthKindFuels.ofBudget]
      omega
  have hLits := lits_mapPrim hN (resCore Fk) (by krfl)
  have hSm := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [r1, r1, o1p, o1p] (by decide)
  have hResEq : shcrKindResumeC S Fk =
      .bind (liftAuthPrim1 (resCore Fk) (.pair (.fst .v0) (.pair .v1 .v2)))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v1)) := by
    unfold shcrKindResumeC
    rfl
  have hWrapRes : ∀ {isH : Bool} {M : ℕ} {A : AnsPred pqAuthPrimIface}
      {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
      {W : SiteD pqAtomicOps pqAuthPrimIface} (_ : W.f = (pqAuthEMF w).opX)
      {rShp : RShp authRespAtomicTy} {R : authRespAtomicTy.denote → Prop} {w1 : ℕ},
      SatW w M (authN0 b k) (roBothAvlShpW n0N) s.2 → SyncOk w M (authN0 b k) Fk A Q W →
      (∀ r, SatW w M (authN0 b k) rShp r → R r) →
      CompOkAt pqAuthPrimIface w A Q W (rawPrimLift1 (resCore Fk))
        (.cons (s.1, (pv, (y.1.take 32, y.2.take 1568))) .nil)
        (fun p => SatW w M (authN0 b k) rShp p.1 ∧ SatW w M (authN0 b k) (shcrStShp isH nNext) p.2) w1 →
      CompOkAt pqAuthPrimIface w A Q W (clampPhase3 (shcrKindResumeC S Fk))
        (.cons (t := ShcrStTy) s (.cons (t := ShcrPauseTy) pv (.cons (t := ShcrIn2Ty) y .nil)))
        (fun v => R v.1 ∧ SatW w 0 (authN0 b (k + 1)) (stShp isH n0N) v.2)
        (38 * (y.1.length + y.2.length) + 132 + (w1 + (45307800 + 44548000 * bits Fk.K_cap))) :=
    fun {isH _ _ _ _} hWf {_ _ _} hro hSync hR hCore =>
      compOkAt_clampPhase3_pbPair hWf hs.1.1 hs.1.2 (shcrKindResumeC S Fk) s pv y hF hy1L hy2L
        (by decide) (by decide) (by
          rw [hResEq]
          exact compOkAt_shcrLiftSync (isH := isH) (resCore Fk) _ (.snd .v1) ρT hTakeF
            (fun _ => trivial) (fun _ => rfl) (fun _ => hro) hSync hR
            (liftP1_ok hCore (.pair (.fst .v0) (.pair .v1 .v2)) ρT rfl hTakeF ⟨trivial, trivial, trivial⟩ rfl))
  let inShpD : RShp (embedTy (.prod shcrStTy (.prod pauseTy (.prod (B 32) (B 1568))))) :=
    (shcrStShp false n0N, (pauseShp false, (b32, b1568)))
  have hCoreD := cert_prim_dom2 hCtx (Nat.zero_le _)
    (checkWp2_mapPrim_dom (resCore Fk) [r1, r1, o1p, o1p] inShpD respOnOutW (shcrStShp false nNext)
      2605031200 95400 159100 0 (by krfl))
    hCaps hSm hLits (.cons (s.1, (pv, (y.1.take 32, y.2.take 1568))) .nil)
    ⟨⟨hF.1.1, hF.2.1, hTakeF.2.2.1⟩, trivial⟩ ⟨⟨hS.1, hPv, pbPair_take_sat 32 1568 y⟩, trivial⟩
    (cap := 2605031200 + 95400 * Fk.K_on + 159100 * Fk.K_ro) (by
      dsimp only [Fk, FK]
      omega)
  have hShortL := compQFit_liftP1
    (cert_prim_short hCtx (Nat.zero_le _)
      (checkShort_mapPrim_short (resCore Fk) [r1, r1, o1p, o1p] inShpD (by krfl)) hCaps hSm hLits
      (.cons (s.1, (pv, (y.1.take 32, y.2.take 1568))) .nil)
      ⟨⟨hF.1.1, hF.2.1, hTakeF.2.2.1⟩, trivial⟩ ⟨⟨hS.1, hPv, pbPair_take_sat 32 1568 y⟩, trivial⟩)
    (.pair (.fst .v0) (.pair .v1 .v2)) ρT rfl
  have hAll := prim_reSamp_dom_short hs (clampPhase3 (shcrKindResumeC S Fk))
    (.cons (t := ShcrStTy) s (.cons (t := ShcrPauseTy) pv (.cons (t := ShcrIn2Ty) y .nil)))
    (shcr_inRange_all S b).2.2.2.1 (shcr_ops_all S b).resume hF
    (hWrapRes (isH := false) rfl hS.2 (syncBody_dom_ok hCtx hN (Nat.zero_le _)) (fun _ h => h) hCoreD)
    ⟨trivial, fun _ hz => by
      cases mem_gsupp_wireEval_ret hz
      rw [hResEq]
      exact compQFit_compRename_eq renClamp3 rfl (compQFit_shcrLiftSync hShortL)⟩
  refine ⟨⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2.trans ?_⟩,
    fun {M t} hM ht hSH hPvH => ?_⟩
  · dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, Fk]
    have hKon : (FK S b).K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
    have hKr : (FK S b).K_ro ≤ authKindCounts b 1 + authKindCounts b 0 := AuthKindFuels.K_ro_le_sum S b
    have hB := bits_le_div16_add_7 (FK S b).K_cap
    have hKcap : (FK S b).K_cap = authKindCounts b 1 + 2 * authKindCounts b 0 + 1 := rfl
    have hMin1 : min (authKindCounts b 0) 1 = 1 := Nat.min_eq_right hmOn
    clear * - hSum hKon hKr hB hKcap hMin1
    omega
  · have hCtxH : RegimeCtx w M (authN0 b k) Fk := auth_ctx hs hM (hk.trans (Nat.le_succ _))
    have hSHM := sat_rshp_mono_noM (M2 := M) (stShp_props true).2.1 le_rfl hSH
    let inShpH : RShp (embedTy (.prod shcrStTy (.prod pauseTy (.prod (B 32) (B 1568))))) :=
      (shcrStShp true n0N, (pauseShp true, (b32, b1568)))
    obtain ⟨_, hCore0⟩ := cert_prim_hon2 hCtxH
      (checkHon2_mapPrim_hon (resCore Fk) [r1, r1, o1p, o1p] inShpH (respSendOutH S) (shcrStShp true nNext)
        (by krfl))
      hCaps hSm hLits (.cons (s.1, (pv, (y.1.take 32, y.2.take 1568))) .nil)
      ⟨⟨hF.1.1, hF.2.1, hTakeF.2.2.1⟩, trivial⟩ ⟨⟨hSHM.1, hPvH, pbPair_take_sat 32 1568 y⟩, trivial⟩
    exact gsupp_canonAuthPrimC_reSamp_honest hw0 _ (shcr_inRange_all S b).2.2.2.1
      (hWrapRes (isH := true) rfl hSHM.2 (syncBody_hon_ok hCtxH hN)
        (fun _ => respSendOutH_to_respFitR ht) hCore0).2.1

end IrredFinRes

/-! ## §3. Unified Arm Context, Builders, & Pre+Post `handle` Closers (`dom`, `short`, & `hon`) -/

private abbrev ShcrCtx (isH : Bool) (S : Setup) (b : QueryBudget) (w n k : ℕ)
    (s : ShcrStTy.denote) (t : AuthQuery S) : Prop :=
  UnboundedAuthSide S b w n ∧ k ≤ 2 * b.q_total + 1 ∧
    ((authGame S).encQ t).length ≤ n ∧ SatW w 0 (authN0 b k) (stShp isH n0N) s

private noncomputable abbrev shcrEnv {S : Setup} (s : ShcrStTy.denote) (t : AuthQuery S) :
    Env [ShcrStTy, (authCodec S).Q] :=
  .cons s (.cons ((authCodec S).qenc t) .nil)

private theorem shcrCtx_ctx {isH S b w n k s t} (C : ShcrCtx isH S b w n k s t) {M : ℕ}
    (hM : M ≤ 2 ^ 17) : RegimeCtx w M (authN0 b k) (FK S b) :=
  auth_ctx C.1 hM (C.2.1.trans (Nat.le_succ _))

private theorem shcrCtx_hQFit {isH S b w n k s t} (C : ShcrCtx isH S b w n k s t) :
    ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) :=
  auth_q_fit C.1 C.2.2.1

private theorem shcrCtx_hF {isH S b w n k s t} (C : ShcrCtx isH S b w n k s t) :
    EnvFitsW w sEnc (shcrEnv s t) :=
  ⟨valFitsW_of_sat_rshp (shcrCtx_ctx C (Nat.zero_le _)) (stShp_props isH).1 C.2.2.2,
    shcrCtx_hQFit C, trivial⟩

private theorem shcrCtx_hSM {isH S b w n k s t} (C : ShcrCtx isH S b w n k s t) {M : ℕ} :
    SatW w M (authN0 b k) (stShp isH n0N) s :=
  sat_rshp_mono_noM (stShp_props isH).2.1 le_rfl C.2.2.2

private theorem shcr_sendQ_len_le {S : Setup} {n : ℕ} {t : AuthQuery S}
    (hq : ((authGame S).encQ t).length ≤ n) (hn : n ≤ 2 ^ 20) {u : Fin S.N_id}
    {bu : PreKeyBundleInput} {m0 m1 : Bytes}
    (hEq : (∃ i, t = .sendOPK u i bu m0 m1) ∨ (∃ i, t = .sendNoOPK u i bu m0 m1)) :
    m0.length ≤ 116508 := by
  have henc : (BitCodec.encode t).length ≤ n := hq
  rcases hEq with ⟨i, rfl⟩ | ⟨i, rfl⟩
  all_goals
    change (BitCodec.encode (_ : Nat) ++ BitCodec.encode u ++ BitCodec.encode i ++
      BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n at henc
    simp only [List.length_append, bytes_encode_length] at henc
    omega

private theorem shcr_recvQ_len_le {S : Setup} {n : ℕ} {t : AuthQuery S}
    (hq : ((authGame S).encQ t).length ≤ n) (hn : n ≤ 2 ^ 20) {ki : Fin S.N_id}
    {j : Fin S.N_recv} {msg : PreKeyMsg}
    (hEq : (∃ o, t = .recvOPK ki j o msg) ∨ (∃ l, t = .recvNoOPK ki j l msg)) :
    msg.aeadCt.length ≤ 2 ^ 17 := by
  have henc : (BitCodec.encode t).length ≤ n := hq
  rcases hEq with ⟨o, rfl⟩ | ⟨l, rfl⟩
  all_goals
    change (BitCodec.encode (_ : Nat) ++ BitCodec.encode ki ++ BitCodec.encode j ++
      BitCodec.encode _ ++ ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
        BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
        BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
        BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
        BitCodec.encode msg.aeadCt)).length ≤ n at henc
    simp only [List.length_append, bytes_encode_length] at henc
    omega

section IrredNeq
attribute [local irreducible] gsupp

private theorem shcr_sendNeq_none_or_aNone {S : Setup} {K_on K_ro : ℕ} {opk : Bool}
    {A : AnsPred pqAuthPrimIface} (s : (embedTy shcrStTy).denote) (x : authSendQAtomicTy.denote)
    (hne : x.2.2.2.1.length ≠ x.2.2.2.2.length) :
    (∀ v ∈ gsupp pqAuthPrimIface A (wireEval (rawPrimLift1 (tryPauseWrap S K_on opk)) (.cons (s, x) .nil)),
      v = none) ∧
    (∀ v ∈ gsupp pqAuthPrimIface A
      (wireEval (rawPrimLift1 (sendCore S K_on K_ro opk)) (.cons (s, x) .nil)),
      v = (.inl (), s)) := by
  have hNeB : (!decide (x.2.2.2.1.length = x.2.2.2.2.length)) = true := by
    simp [decide_eq_false hne]
  have hStep : ∀ {r : PT} {aP : PT} {Γ' : List PT} {e0 : Expr pqxdhOps Γ' .bool}
      {cRet : Comp pqxdhOps pqPrimIface Γ' r} {cPre : Comp pqxdhOps pqPrimIface (authStateTy :: Γ') (.opt aP)}
      {cSome : Var (aP :: .opt aP :: authStateTy :: Γ') aP →
        Comp pqxdhOps pqPrimIface (aP :: .opt aP :: authStateTy :: Γ') r}
      {cNone : Comp pqxdhOps pqPrimIface (.opt aP :: authStateTy :: Γ') r}
      {ρ' : Env (embedCtx Γ')} {stE : Expr pqxdhOps Γ' authStateTy} {v₀ : (embedTy r).denote},
      (∀ v ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim cRet) ρ'), v = v₀) →
      (∀ v ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim cPre) (.cons ((mapExpr stE).eval ρ') ρ')),
        v = none) →
      (∀ v ∈ gsupp pqAuthPrimIface A
          (wireEval (mapComp tlAuthPrim cNone) (.cons none (.cons ((mapExpr stE).eval ρ') ρ'))),
        v = v₀) →
      ∀ v ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim
        (.iteC e0 cRet (letV stE fun _ => .bind cPre (caseOptV (.var .zero) cNone cSome)))) ρ'),
        v = v₀ := fun {r aP Γ' e0 cRet cPre cSome cNone ρ' stE v₀} hRet hPre hNone v hv => by
    dsimp only [mapComp, Comp.iteC, wireEval] at hv
    by_cases hb : (mapExpr e0).eval ρ' = true
    · simp only [hb, ↓reduceIte] at hv
      exact hRet v hv
    · simp only [hb] at hv
      rw [wireEval_mapComp_letV _ _ _ _ rfl] at hv
      obtain ⟨pc, hpc, h3⟩ := mem_gsupp_bind hv
      have hpc0 := hPre pc hpc
      subst hpc0
      rw [wireEval_mapComp_caseOpt_none _ _ _ _ rfl] at h3
      exact hNone v h3
  constructor
  · intro v hv
    unfold rawPrimLift1 tryPauseWrap at hv
    rw [wireEval_mapComp_letV _ _ _ s rfl, wireEval_mapComp_letV _ _ _ x rfl] at hv
    obtain ⟨p, hp, hv⟩ := mem_gsupp_bind hv
    have hp0 : p = none := by
      unfold tryPauseC at hp
      exact hStep (fun _ h => mem_gsupp_pure h)
        (fun _ hpc => by
          unfold preCheckC at hpc
          rw [wireEval_mapComp_letV _ _ _ x.2.2.1 rfl, wireEval_mapComp_letV _ _ _ x.2.2.2.1 rfl,
            wireEval_mapComp_letV _ _ _ x.2.2.2.2 rfl, wireEval_mapComp_letV _ _ _ _ rfl,
            wireEval_mapComp_ite_true _ _ _ _ (by exact hNeB)] at hpc
          exact mem_gsupp_pure hpc)
        (fun _ h => mem_gsupp_pure h) p hp
    subst hp0
    exact mem_gsupp_pure hv
  · intro v hv
    unfold rawPrimLift1 sendCore at hv
    rw [wireEval_mapComp_letV _ _ _ s rfl, wireEval_mapComp_letV _ _ _ x rfl] at hv
    unfold shcrSendKC shcrSendKC_hs at hv
    exact hStep (fun _ h => mem_gsupp_pure h)
      (fun _ hpc => by
        unfold preCheckHC at hpc
        rw [wireEval_mapComp_letV _ _ _ x.2.2.1 rfl, wireEval_mapComp_letV _ _ _ x.2.2.2.1 rfl,
          wireEval_mapComp_letV _ _ _ x.2.2.2.2 rfl, wireEval_mapComp_letV _ _ _ _ rfl,
          wireEval_mapComp_ite_true _ _ _ _ (by exact hNeB)] at hpc
        exact mem_gsupp_pure hpc)
      (fun _ h => mem_gsupp_pure h) v hv

end IrredNeq

private def shcrOnWorkCap (F : AuthKindFuels) : ℕ :=
  4018816300 + 455649000 * F.K_on + 222200 * F.K_ro + 44548000 * bits F.K_cap

private def shcrOffWorkCap (F : AuthKindFuels) : ℕ :=
  30600000 + 30000000 * bits F.K_cap

private theorem shcr_onCap_le {S : Setup} {b : QueryBudget} {t : AuthQuery S} {w : ℕ}
    (hk0 : (authGame S).kind t = 0) (hw : w ≤ shcrOnWorkCap (FK S b)) :
    w ≤ if (authGame S).kind t = 0 then shcrOnWorkCap (FK S b) else shcrOffWorkCap (FK S b) := by
  simp only [hk0, ↓reduceIte]
  exact hw

private theorem shcr_ro_wrap_noQ (S : Setup) (F : AuthKindFuels) (isRoot : Bool) {u : AtT} :
    compQPred (fun _ => false)
      (Comp.bind (roArm isRoot F.K_cap) (.ret (Expr.inl (u := u) .v0))) = true := by
  simp only [compQPred, Bool.and_true]
  exact (shcr_ro_cert S F isRoot (N0 := 2 ^ 32) le_rfl).2.2.1

private abbrev ShcrDomPpost (S : Setup) (b : QueryBudget) (w k : ℕ) (t : AuthQuery S)
    (u : (Ty.prod authRespAtomicTy ShcrStTy).denote) : Prop :=
  (if (authGame S).kind t = 0 then SatW w 0 (authN0 b k) respOnOutW u.1
    else SatW w 0 (authN0 b k) respOffOutW u.1) ∧
  SatW w 0 (authN0 b (k + 1)) (stShp false n0N) u.2

private abbrev ShcrDomPpause (S : Setup) (b : QueryBudget) (w k : ℕ) (t : AuthQuery S)
    (u : (Ty.prod (PB 1568) (.prod ShcrPauseTy ShcrStTy)).denote) : Prop :=
  (authGame S).kind t = 0 ∧ u.1.length ≤ 116508 ∧
  SatW w 0 (authN0 b (k + 1)) (pauseShp false) u.2.1 ∧
  SatW w 0 (authN0 b (k + 1)) (stShp false n0N) u.2.2

private abbrev ShcrHonPpost (S : Setup) (b : QueryBudget) (w k : ℕ) (t : AuthQuery S)
    (u : (Ty.prod authRespAtomicTy ShcrStTy).denote) : Prop :=
  RespFitR t (authRdec (projVal authRT u.1)) ∧ SatW w 0 (authN0 b (k + 1)) (stShp true n0N) u.2

private abbrev ShcrHonPpause (S : Setup) (b : QueryBudget) (w k : ℕ) (t : AuthQuery S)
    (u : (Ty.prod (PB 1568) (.prod ShcrPauseTy ShcrStTy)).denote) : Prop :=
  ∃ M ≤ 116508,
    ((∃ u₀ i bu m0 m1, t = .sendOPK u₀ i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
     (∃ u₀ i bu m0 m1, t = .sendNoOPK u₀ i bu m0 m1 ∧ m0.length = M ∧ m1.length = M)) ∧
    SatW w M (authN0 b (k + 1)) (pauseShp true) u.2.1 ∧
    SatW w 0 (authN0 b (k + 1)) (stShp true n0N) u.2.2

private theorem shcr_baseArm_ok {S : Setup} {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS)
    {Γ : List AtT} (x : (embedTy arg).denote) (s : ShcrStTy.denote) (ρ : Env Γ)
    (hF : EnvFitsW w sEnc (.cons x (.cons s ρ)))
    {P : (Ty.prod authRespAtomicTy ShcrStTy).denote → Prop} {cap : ℕ}
    (hCore : CompOkAt pqAuthPrimIface w A Q W (shcrBaseC step)
      (.cons (s.1.1, x) .nil) (fun p => P (p.1, ((p.2, s.1.2), s.2))) cap) :
    CompOkAt pqAuthPrimIface w A Q W (shcrBaseArmC (S := S) step (Γ := Γ)) (.cons x (.cons s ρ)) P cap := by
  unfold shcrBaseArmC
  rw [← Nat.add_zero cap]
  exact compOkAt_bind (w1 := cap) (w2 := 0) hF
    (liftP1_ok hCore (.pair (.fst (.fst .v1)) .v0) (.cons x (.cons s ρ)) rfl hF ⟨trivial, trivial⟩ rfl)
    fun _ _ hp => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩, trivial⟩ hp (by rfl)

private theorem compOkAt_shcrSendPrePost {isH : Bool} {w M : ℕ} {S : Setup} {b : QueryBudget}
    {k : ℕ} {opk : Bool} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface}
    {rShp : RShp authRespAtomicTy} {pShp : RShp (embedTy (.opt (.prod (B 1568) pauseTy)))}
    {R : authRespAtomicTy.denote → Prop}
    {Ppause : (Ty.prod (PB 1568) (.prod ShcrPauseTy ShcrStTy)).denote → Prop}
    {s : ShcrStTy.denote} {t : AuthQuery S} {x : authSendQAtomicTy.denote}
    {wSend wPause : ℕ}
    (hF : EnvFitsW w sEnc (.cons (t := authSendQAtomicTy) x (.cons (t := ShcrStTy) s
      (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil))))
    (hSro : SatW w M (authN0 b k) (roBothAvlShpW n0N) s.2)
    (hSync : SyncOk w M (authN0 b k) (FK S b) A Q W)
    (hR : ∀ r, SatW w M (authN0 b k) rShp r → R r)
    (hSend : CompOkAt pqAuthPrimIface w A Q W (rawPrimLift1 (sendCore S (FK S b).K_on (FK S b).K_ro opk))
      (.cons (s.1, x) .nil)
      (fun y => SatW w M (authN0 b k) rShp y.1 ∧ SatW w M (authN0 b k) (shcrStShp isH nNext) y.2) wSend)
    (hPause : CompOkAt pqAuthPrimIface w A Q W (rawPrimLift1 (tryPauseWrap S (FK S b).K_on opk))
      (.cons (s.1, x) .nil) (fun o => SatW w M (authN0 b k) pShp o) wPause)
    (hSome : ∀ dp, SatW w M (authN0 b k) pShp (some dp) → Ppause (dp.1, (dp.2, s))) :
    let Fk := FK S b
    let ρ0 := Env.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))
    let Ppost : (Ty.prod authRespAtomicTy ShcrStTy).denote → Prop :=
      fun v => R v.1 ∧ SatW w 0 (authN0 b (k + 1)) (stShp isH n0N) v.2
    CompOkAt pqAuthPrimIface w A Q W
      (.bind (liftAuthPrim1 (sendCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2))) ρ0 Ppost
      (wSend + (45307800 + 44548000 * bits Fk.K_cap)) ∧
    CompOkAt pqAuthPrimIface w A Q W
      (.bind (liftAuthPrim1 (tryPauseWrap S Fk.K_on opk) (.pair (.fst .v1) .v0))
        (.caseOpt .v0
          (.bind (.bind (liftAuthPrim1 (sendCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v2) .v1))
            (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ρ0
      (Sum.elim Ppost Ppause)
      (wPause + (0 + (wSend + (45307800 + 44548000 * bits Fk.K_cap)))) := by
  intro Fk ρ0 Ppost
  have hSndArm : ∀ {Γ : List AtT} (ρ : Env Γ)
      (e : Expr pqAtomicOps Γ (embedTy (.prod shcrStTy sendQTy)))
      (roE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy),
      EnvFitsW w sEnc ρ → exprFitsW w sEnc e ρ → exprWork W.f e ρ = 0 → e.eval ρ = (s.1, x) →
      (∀ p, exprFitsW w sEnc roE (.cons p ρ)) → (∀ p, exprWork W.f roE (.cons p ρ) = 0) →
      (∀ p, roE.eval (.cons p ρ) = s.2) →
      CompOkAt pqAuthPrimIface w A Q W
        (.bind (liftAuthPrim1 (sendCore S Fk.K_on Fk.K_ro opk) e)
          (syncShcrShadowRespC Fk.K_cap .v0 roE)) ρ Ppost
        (wSend + (45307800 + 44548000 * bits Fk.K_cap)) :=
    fun ρ e roE hFr hfe hwe he hroF hroW hroE =>
      compOkAt_shcrLiftSync (isH := isH) (sendCore S Fk.K_on Fk.K_ro opk) e roE ρ hFr hroF hroW
        (fun p => (hroE p).symm ▸ hSro) hSync hR (liftP1_ok hSend e ρ he hFr hfe hwe)
  refine ⟨hSndArm ρ0 (.pair (.fst .v1) .v0) (.snd .v2) hF ⟨trivial, trivial⟩ rfl rfl
      (fun _ => trivial) (fun _ => rfl) (fun _ => rfl),
    compOkAt_bind hF (liftP1_ok hPause (.pair (.fst .v1) .v0) ρ0 rfl hF ⟨trivial, trivial⟩ rfl)
      fun p hpF hpS =>
        compOkAt_caseOpt (w := w) (e := .v0) (we := 0)
          (wb := wSend + (45307800 + 44548000 * bits Fk.K_cap)) (ρ := .cons p ρ0) ⟨hpF, hF⟩
          trivial le_rfl
          (fun _ => compOkAt_wrapInl
            (hSndArm (.cons p ρ0) (.pair (.fst .v2) .v1) (.snd .v3) ⟨hpF, hF⟩ ⟨trivial, trivial⟩
              rfl rfl (fun _ => trivial) (fun _ => rfl) (fun _ => rfl))
            ⟨hpF, hF⟩)
          (fun dp hdp _ => by
            change p = some dp at hdp
            rw [hdp] at hpS
            exact compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩⟩ (hSome dp hpS) (Nat.zero_le _))⟩

private theorem shcr_sendBoth_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : ShcrStTy.denote} {t : AuthQuery S} (C : ShcrCtx false S b w n k s t) (opk : Bool)
    (x : authSendQAtomicTy.denote) (hk0 : (authGame S).kind t = 0)
    (hxF : ValFitsW w sEnc authSendQAtomicTy x) (hxS : SatW w 0 (authN0 b k) sendShW x) :
    let Fk := FK S b
    let cap := if (authGame S).kind t = 0 then shcrOnWorkCap Fk else shcrOffWorkCap Fk
    let ρ0 := Env.cons x (shcrEnv s t)
    (DomOk w (.bind (liftAuthPrim1 (sendCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2))) ρ0 (ShcrDomPpost S b w k t) cap ∧
     compQFit pqPrimShortRawAns AuthPTagDomQ
      (.bind (liftAuthPrim1 (sendCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2))) ρ0) ∧
    (DomOk w (.bind (liftAuthPrim1 (tryPauseWrap S Fk.K_on opk) (.pair (.fst .v1) .v0))
        (.caseOpt .v0
          (.bind (.bind (liftAuthPrim1 (sendCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v2) .v1))
            (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ρ0
      (Sum.elim (ShcrDomPpost S b w k t) (ShcrDomPpause S b w k t)) cap ∧
     compQFit pqPrimShortRawAns AuthPTagDomQ
      (.bind (liftAuthPrim1 (tryPauseWrap S Fk.K_on opk) (.pair (.fst .v1) .v0))
        (.caseOpt .v0
          (.bind (.bind (liftAuthPrim1 (sendCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v2) .v1))
            (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ρ0) := by
  intro Fk cap ρ0
  have hN := authN0_ge32 b k
  have hCtx := shcrCtx_ctx C (Nat.zero_le _)
  have hF0 : EnvFitsW w sEnc ρ0 := ⟨hxF, shcrCtx_hF C⟩
  obtain ⟨⟨hSCaps, hSLits, hSendSm, hSendEvD, hSendEvS, _⟩,
    ⟨hPCaps, hPLits, hPauseSm, hPauseEvD, hPauseEvS, _⟩⟩ := shcr_send_certs S Fk opk hN
  let wSend := 3475163500 + 77102000 * Fk.K_on + 222200 * Fk.K_ro
  let wPause := 498345000 + 378547000 * Fk.K_on
  obtain ⟨hPostD, hPreD⟩ := compOkAt_shcrSendPrePost (isH := false) (b := b) (k := k) (opk := opk)
    (pShp := (OptTag.any, (bMaxM, pauseShp false)))
    (R := fun r => if (authGame S).kind t = 0 then SatW w 0 (authN0 b k) respOnOutW r
      else SatW w 0 (authN0 b k) respOffOutW r)
    (Ppause := ShcrDomPpause S b w k t) hF0 C.2.2.2.2 (syncBody_dom_ok hCtx hN (Nat.zero_le _))
    (fun _ h => by
      simp only [hk0, ↓reduceIte]
      exact h)
    (cert_prim_dom2 hCtx (Nat.zero_le _) hSendEvD hSCaps hSendSm hSLits (.cons (s.1, x) .nil)
      ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨C.2.2.2.1, hxS⟩, trivial⟩ (cap := wSend) (by
        dsimp only [wSend, Fk]
        omega))
    (cert_prim_dom1 hCtx (Nat.zero_le _) hPauseEvD hPCaps hPauseSm hPLits (.cons (s.1, x) .nil)
      ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨C.2.2.2.1, hxS⟩, trivial⟩
      (P := fun o => SatW w 0 (authN0 b k) (OptTag.any, (bMaxM, pauseShp false)) o) (cap := wPause)
      (fun _ h => h) (by
        dsimp only [wPause, Fk]
        omega))
    (fun dp hdp => ⟨hk0, hdp.1.1, sat_rshp_mono_noM (by krfl) (authN0_mono_succ b k) hdp.2,
      sat_rshp_mono_noM (stShp_props false).2.1 (authN0_mono_succ b k) C.2.2.2⟩)
  have hSendCoreS := cert_prim_short hCtx (Nat.zero_le _) hSendEvS hSCaps hSendSm hSLits
    (.cons (s.1, x) .nil) ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨C.2.2.2.1, hxS⟩, trivial⟩
  have hPauseCoreS := cert_prim_short hCtx (Nat.zero_le _) hPauseEvS hPCaps hPauseSm hPLits
    (.cons (s.1, x) .nil) ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨C.2.2.2.1, hxS⟩, trivial⟩
  have hCapGe : wPause + (0 + (wSend + (45307800 + 44548000 * bits Fk.K_cap))) ≤ cap :=
    shcr_onCap_le hk0 (by
      dsimp only [wPause, wSend, Fk, shcrOnWorkCap]
      omega)
  refine ⟨⟨compOkAt_mono hPostD (fun _ h => h) (le_trans (by
        dsimp only [wSend, wPause, Fk]
        omega) hCapGe),
      compQFit_shcrLiftSync (compQFit_liftP1 hSendCoreS (.pair (.fst .v1) .v0) ρ0 rfl)⟩,
    compOkAt_mono hPreD (fun _ h => h) hCapGe,
    ⟨compQFit_liftP1 hPauseCoreS (.pair (.fst .v1) .v0) ρ0 rfl, fun p _ => ?_⟩⟩
  cases p with
  | none =>
      exact ⟨compQFit_shcrLiftSync (compQFit_liftP1 hSendCoreS (.pair (.fst .v2) .v1)
        (.cons (t := embedTy (.opt (.prod (B 1568) pauseTy))) none ρ0) rfl), fun _ _ => trivial⟩
  | some _ => trivial

private theorem shcr_recvBoth_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : ShcrStTy.denote} {t : AuthQuery S} (C : ShcrCtx false S b w n k s t) (opk : Bool)
    (x : authRecvQAtomicTy.denote) (fi : Fin 3) (hk0 : (authGame S).kind t = 0)
    (hxF : ValFitsW w sEnc authRecvQAtomicTy x) (hx3 : SatW w 0 (authN0 b k) (recvSh3 fi) x) :
    let Fk := FK S b
    let cap := if (authGame S).kind t = 0 then shcrOnWorkCap Fk else shcrOffWorkCap Fk
    let ρ0 := Env.cons x (shcrEnv s t)
    DomOk w (.bind (liftAuthPrim1 (recvCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v1) .v0))
      (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2))) ρ0 (ShcrDomPpost S b w k t) cap ∧
    compQFit pqPrimShortRawAns AuthPTagDomQ
      (.bind (liftAuthPrim1 (recvCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2))) ρ0 := by
  intro Fk cap ρ0
  have hN := authN0_ge32 b k
  have hCtx := shcrCtx_ctx C (Nat.zero_le _)
  obtain ⟨hCaps, hLits, hSm, hEvD, hEvS, _, _⟩ := shcr_recv_certs S Fk opk hN
  have hxw : SatW w 0 (authN0 b k) recvShW x := by
    fin_cases fi
    all_goals exact sat_rshp_le (by krfl) hx3
  exact ⟨compOkAt_mono
    (compOkAt_shcrLiftSync (isH := false)
      (R := fun r => if (authGame S).kind t = 0 then SatW w 0 (authN0 b k) respOnOutW r
        else SatW w 0 (authN0 b k) respOffOutW r)
      (recvCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v1) .v0) (.snd .v2) ρ0 ⟨hxF, shcrCtx_hF C⟩
      (fun _ => trivial) (fun _ => rfl) (fun _ => C.2.2.2.2) (syncBody_dom_ok hCtx hN (Nat.zero_le _))
      (fun _ h => by
        simp only [hk0, ↓reduceIte]
        exact h)
      (liftP1_ok (cert_prim_dom2 hCtx (Nat.zero_le _) hEvD hCaps hSm hLits (.cons (s.1, x) .nil)
          ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨C.2.2.2.1, hxw⟩, trivial⟩
          (cap := 2591693500 + 151680000 * Fk.K_on + 190700 * Fk.K_ro) (by
            dsimp only [Fk]
            omega))
        (.pair (.fst .v1) .v0) ρ0 rfl ⟨hxF, shcrCtx_hF C⟩ ⟨trivial, trivial⟩ rfl))
    (fun _ h => h) (shcr_onCap_le hk0 (by
      dsimp only [Fk, shcrOnWorkCap]
      omega)),
    compQFit_shcrLiftSync (compQFit_liftP1
      (cert_prim_short hCtx (Nat.zero_le _) (hEvS fi) hCaps hSm hLits (.cons (s.1, x) .nil)
        ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨C.2.2.2.1, hx3⟩, trivial⟩)
      (.pair (.fst .v1) .v0) ρ0 rfl)⟩

section IrredHonArms
attribute [local irreducible] wireEval gsupp shcrSendKC shcrAcceptKB syncShcrShadowRespC

private theorem shcr_sendBoth_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : ShcrStTy.denote} {t : AuthQuery S} (C : ShcrCtx true S b w n k s t) (opk : Bool)
    (u₀ : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes) (x : authSendQAtomicTy.denote)
    (hEq : (∃ i, t = .sendOPK u₀ i bu m0 m1 ∧ x = (u₀.val, (i.val, (bundleV bu, (m0, m1))))) ∨
      (∃ i, t = .sendNoOPK u₀ i bu m0 m1 ∧ x = (u₀.val, (i.val, (bundleV bu, (m0, m1))))))
    (hxF : ValFitsW w sEnc authSendQAtomicTy x) :
    let Fk := FK S b
    let ρ0 := Env.cons x (shcrEnv s t)
    (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (.bind (liftAuthPrim1 (sendCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2))) ρ0), ShcrHonPpost S b w k t v) ∧
    (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (.bind (liftAuthPrim1 (tryPauseWrap S Fk.K_on opk) (.pair (.fst .v1) .v0))
        (.caseOpt .v0
          (.bind (.bind (liftAuthPrim1 (sendCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v2) .v1))
            (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ρ0),
      Sum.elim (ShcrHonPpost S b w k t) (ShcrHonPpause S b w k t) v) := by
  intro Fk ρ0
  have hN := authN0_ge32 b k
  have hF0 : EnvFitsW w sEnc ρ0 := ⟨hxF, shcrCtx_hF C⟩
  by_cases hml : m0.length = m1.length
  · have ⟨hM116, hTag, hxS⟩ : m0.length ≤ 116508 ∧
        ((∃ u₁ i bu' m0' m1',
            t = .sendOPK u₁ i bu' m0' m1' ∧ m0'.length = m0.length ∧ m1'.length = m0.length) ∨
         (∃ u₁ i bu' m0' m1',
            t = .sendNoOPK u₁ i bu' m0' m1' ∧ m0'.length = m0.length ∧ m1'.length = m0.length)) ∧
        SatW w m0.length (authN0 b k) sendShH x := by
      rcases hEq with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
      · exact ⟨shcr_sendQ_len_le C.2.2.1 C.1.2.2.1 (Or.inl ⟨i, rfl⟩),
          Or.inl ⟨u₀, i, bu, m0, m1, rfl, rfl, hml.symm⟩,
          authQuerySendShpH_sat (w := w) (idx := 0) (M := m0.length) C.1.2.2.2.1 hN C.1.2.2.1 _
            (Or.inl ⟨u₀, i, bu, m0, m1, rfl, le_rfl, hml.ge⟩) C.2.2.1⟩
      · exact ⟨shcr_sendQ_len_le C.2.2.1 C.1.2.2.1 (Or.inr ⟨i, rfl⟩),
          Or.inr ⟨u₀, i, bu, m0, m1, rfl, rfl, hml.symm⟩,
          authQuerySendShpH_sat (w := w) (idx := 0) (M := m0.length) C.1.2.2.2.1 hN C.1.2.2.1 _
            (Or.inr ⟨u₀, i, bu, m0, m1, rfl, le_rfl, hml.ge⟩) C.2.2.1⟩
    have hCtxM := shcrCtx_ctx C (by omega : m0.length ≤ 2 ^ 17)
    obtain ⟨⟨hSCaps, hSLits, hSSm, _, _, hSEv⟩, ⟨hPCaps, hPLits, hPSm, _, _, hPEv⟩⟩ :=
      shcr_send_certs S Fk opk hN
    obtain ⟨_, hCoreH⟩ := cert_prim_hon2 hCtxM hSEv hSCaps hSSm hSLits (.cons (s.1, x) .nil)
      ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨(shcrCtx_hSM C).1, hxS⟩, trivial⟩
    obtain ⟨_, hPauseH⟩ := cert_prim_hon1 hCtxM hPEv hPCaps hPSm hPLits (.cons (s.1, x) .nil)
      ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨(shcrCtx_hSM C).1, hxS⟩, trivial⟩
    obtain ⟨hPostH, hPreH⟩ := compOkAt_shcrSendPrePost (isH := true) (b := b) (k := k) (opk := opk)
      (pShp := (OptTag.any, (bMaxM, pauseShp true)))
      (R := fun r => RespFitR t (authRdec (projVal authRT r))) (Ppause := ShcrHonPpause S b w k t)
      hF0 (shcrCtx_hSM C).2 (syncBody_hon_ok hCtxM hN) (fun _ => respSendOutH_to_respFitR hTag)
      hCoreH hPauseH
      (fun dp hdp => ⟨m0.length, hM116, hTag,
        AbsVal.sat_mono pqBaseAbs w _ _ _ dp.2
          (RShp.toAbsVal_mono_N0 (authN0_mono_succ b k) _ (pauseShp true)) hdp.2,
        sat_rshp_mono_noM (stShp_props true).2.1 (authN0_mono_succ b k) C.2.2.2⟩)
    exact ⟨hPostH.2.1, hPreH.2.1⟩
  · have hne : x.2.2.2.1.length ≠ x.2.2.2.2.length := by
      rcases hEq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      all_goals exact hml
    have hCtx0 := shcrCtx_ctx C (Nat.zero_le _)
    have hsM := sat_rshp_le (stShp_props true).2.2.2 C.2.2.2
    have hNeqArm : ∀ {Γ : List AtT} (ρ : Env Γ)
        (e : Expr pqAtomicOps Γ (embedTy (.prod shcrStTy sendQTy)))
        (roE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy),
        EnvFitsW w sEnc ρ → e.eval ρ = (s.1, x) → (∀ p, exprFitsW w sEnc roE (.cons p ρ)) →
        (∀ p, exprWork (pqPrimHonestSiteD w).f roE (.cons p ρ) = 0) →
        (∀ p, roE.eval (.cons p ρ) = s.2) →
        ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
          (wireEval (.bind (liftAuthPrim1 (sendCore S Fk.K_on Fk.K_ro opk) e)
            (syncShcrShadowRespC Fk.K_cap .v0 roE)) ρ), ShcrHonPpost S b w k t v :=
      fun ρ e roE hFr he hroF hroW hroE v hv => by
        obtain ⟨p, hp, hv'⟩ := mem_gsupp_wireEval_bind hv
        have hp0 := mem_gsupp_liftAuthPrim1 hp
        rw [he] at hp0
        rw [(shcr_sendNeq_none_or_aNone (S := S) (K_on := Fk.K_on) (K_ro := Fk.K_ro) (opk := opk)
          s.1 x hne).2 p hp0] at hv'
        have hSync := compOkAt_syncShcr (syncBody_hon_ok hCtx0 hN)
          (.cons (t := .prod authRespAtomicTy (embedTy shcrStTy)) (.inl (), s.1) ρ)
          ⟨⟨trivial, (shcrCtx_hF C).1.1⟩, hFr⟩ .v0 roE trivial (hroF _) rfl (hroW _)
          (sat_rshp_le (by krfl : RShp.le _ (authStShpH nNext) (authStShpW nNext) = true) hsM.1.1)
          ((hroE _).symm ▸ C.2.2.2.2)
        obtain ⟨h1, h2, h3⟩ := hSync.2.1 v hv'
        have hResp : RespFitR t (authRdec (projVal authRT v.1)) := by
          rw [h1]
          cases t
          all_goals trivial
        exact ⟨hResp, stShp_step ⟨h2 ▸ hsM.1, h3⟩⟩
    refine ⟨hNeqArm ρ0 (.pair (.fst .v1) .v0) (.snd .v2) hF0 rfl
      (fun _ => trivial) (fun _ => rfl) (fun _ => rfl), fun v hv => ?_⟩
    obtain ⟨p, hp, hv'⟩ := mem_gsupp_wireEval_bind hv
    have hp0 := mem_gsupp_liftAuthPrim1 hp
    rw [(shcr_sendNeq_none_or_aNone (S := S) (K_on := Fk.K_on) (K_ro := Fk.K_ro) (opk := opk)
      s.1 x hne).1 p hp0, wireEval_caseOpt_none] at hv'
    exact gsupp_bind_ret_inl (hNeqArm (.cons (t := embedTy (.opt (.prod (B 1568) pauseTy))) none ρ0)
      (.pair (.fst .v2) .v1) (.snd .v3) ⟨trivial, hF0⟩ rfl
      (fun _ => trivial) (fun _ => rfl) (fun _ => rfl)) v hv'

private theorem shcr_recvArm_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : ShcrStTy.denote} {t : AuthQuery S} (C : ShcrCtx true S b w n k s t) (opk : Bool)
    (ki : Fin S.N_id) (j : Fin S.N_recv) (x : authRecvQAtomicTy.denote) (msg : PreKeyMsg)
    (hEq : (∃ o, t = .recvOPK ki j o msg ∧ x = (ki.val, (j.val, (o.val, preKeyMsgV msg)))) ∨
      (∃ l, t = .recvNoOPK ki j l msg ∧ x = (ki.val, (j.val, (l.val, preKeyMsgV msg)))))
    (hxF : ValFitsW w sEnc authRecvQAtomicTy x) :
    let Fk := FK S b
    ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (.bind (liftAuthPrim1 (recvCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2))) (.cons x (shcrEnv s t))),
      ShcrHonPpost S b w k t v := by
  intro Fk
  have hN := authN0_ge32 b k
  let ρ0 : Env [authRecvQAtomicTy, ShcrStTy, (authCodec S).Q] := .cons x (shcrEnv s t)
  obtain ⟨hCaps, hLits, hSm, _, _, hEvH, hEvShort⟩ := shcr_recv_certs S Fk opk hN
  have hRun : ∀ (M : ℕ) (hM : M ≤ 2 ^ 17) (xShp : RShp authRecvQAtomicTy)
      (rShp : RShp authRespAtomicTy), SatW w M (authN0 b k) xShp x →
      (∀ r, SatW w M (authN0 b k) rShp r → RespFitR t (authRdec (projVal authRT r))) →
      checkHon2 (t1 := authRespAtomicTy) rShp (shcrStShp true nNext)
        (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsRecv opk)
          (.cons (shcrStShp true n0N, xShp) .nil) (rawPrimLift1 (recvCore S Fk.K_on Fk.K_ro opk))) = true →
      ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
        (wireEval (.bind (liftAuthPrim1 (recvCore S Fk.K_on Fk.K_ro opk) (.pair (.fst .v1) .v0))
          (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2))) ρ0), ShcrHonPpost S b w k t v :=
    fun M hM xShp rShp hxS hR hEv => by
      have hCtxM := shcrCtx_ctx C hM
      obtain ⟨_, hCore0⟩ := cert_prim_hon2 hCtxM hEv hCaps hSm hLits (.cons (s.1, x) .nil)
        ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨(shcrCtx_hSM C).1, hxS⟩, trivial⟩
      exact (compOkAt_shcrLiftSync (isH := true) (recvCore S Fk.K_on Fk.K_ro opk)
        (.pair (.fst .v1) .v0) (.snd .v2) ρ0 ⟨hxF, shcrCtx_hF C⟩ (fun _ => trivial) (fun _ => rfl)
        (fun _ => (shcrCtx_hSM C).2) (syncBody_hon_ok hCtxM hN) hR
        (liftP1_ok hCore0 (.pair (.fst .v1) .v0) ρ0 rfl ⟨hxF, shcrCtx_hF C⟩ ⟨trivial, trivial⟩ rfl)).2.1
  rcases hEq with ⟨o, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  all_goals
    by_cases hkem : 165 ≤ msg.hdr.kemCt.length
    · exact hRun msg.aeadCt.length
        (shcr_recvQ_len_le C.2.2.1 C.1.2.2.1 (by
          first
          | exact Or.inl ⟨_, rfl⟩
          | exact Or.inr ⟨_, rfl⟩))
        recvShH (respRecvOutH S)
        (authQueryRecvShpH_sat (w := w) (idx := 0) (M := msg.aeadCt.length)
          C.1.2.2.2.1 hN C.1.2.2.1 _
          (by
            first
            | exact Or.inl ⟨_, _, _, _, rfl, le_rfl⟩
            | exact Or.inr ⟨_, _, _, _, rfl, le_rfl⟩) C.2.2.1)
        (fun _ => respRecvOutH_to_respFitR (by
          first
          | exact Or.inl ⟨_, _, _, _, rfl, hkem, le_rfl⟩
          | exact Or.inr ⟨_, _, _, _, rfl, hkem, le_rfl⟩)) hEvH
    · exact hRun 0 (Nat.zero_le _) recvShShortH (respRecvShortKemOutH S)
        (authQueryRecvShortKemShpH_sat (w := w) (idx := 0) (M := 0)
          C.1.2.2.2.1 hN C.1.2.2.1 _
          (by
            first
            | exact Or.inl ⟨_, _, _, _, rfl, by omega⟩
            | exact Or.inr ⟨_, _, _, _, rfl, by omega⟩) C.2.2.1)
        (fun _ => respRecvShortKemOutH_to_respFitR) hEvShort

end IrredHonArms

private theorem shcr_baseDomShort {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : ShcrStTy.denote} {t : AuthQuery S} (C : ShcrCtx false S b w n k s t)
    (arg : PT) (x : (embedTy arg).denote) (argShp : RShp (embedTy arg))
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS)
    (ts : List FuelTag) (c0 : ℕ) (hc0 : c0 ≤ 4018816300) (hxF : ValFitsW w sEnc (embedTy arg) x)
    (hxS : SatW w 0 (authN0 b k) argShp x)
    (hCert : checkWp2 (t1 := embedTy authRespTy) (t2 := embedTy authStateTy) respOnOutW (authStShpW nNext)
      c0 0 0 0 (evalCompR pqAuthPrimIface pqPrimHooksDom true ts (.cons (authStShpW n0N, argShp) .nil)
        (shcrBaseC step)) = true)
    (hShort : checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true ts
        (.cons (authStShpW n0N, argShp) .nil) (shcrBaseC step)) = true ∨
      compQPred (fun _ => false) (shcrBaseArmC (S := S) (Γ := [authQueryAtomicTy]) step) = true)
    (hCaps : CapsOk (FK S b) (compLoopCaps pqAuthPrimIface (shcrBaseC step)) ts)
    (hSm : TagsSmall (authN0 b k) ts)
    (hLits : CompNatLitsOk pqAuthPrimIface (authN0 b k) (AuthAtomicSmpOk (authN0 b k)) (shcrBaseC step))
    (hk0 : (authGame S).kind t = 0) :
    let cap := if (authGame S).kind t = 0 then shcrOnWorkCap (FK S b) else shcrOffWorkCap (FK S b)
    DomOk w (shcrBaseArmC (S := S) step) (.cons x (shcrEnv s t)) (ShcrDomPpost S b w k t) cap ∧
    compQFit pqPrimShortRawAns AuthPTagDomQ (shcrBaseArmC (S := S) step) (.cons x (shcrEnv s t)) := by
  intro cap
  have hCtx := shcrCtx_ctx C (Nat.zero_le _)
  have hsM := sat_rshp_le (stShp_props false).2.2.2 C.2.2.2
  have hEnvF : EnvFitsW w sEnc (.cons (t := .prod (embedTy authStateTy) (embedTy arg)) (s.1.1, x) .nil) :=
    ⟨⟨(shcrCtx_hF C).1.1.1, hxF⟩, trivial⟩
  have hEnvS : AbsVal.Sat pqBaseAbs w (.prod (embedTy authStateTy) (embedTy arg))
      (RShp.toAbsVal 0 0 (authN0 b k) _ (authStShpW n0N, argShp)) (s.1.1, x) := ⟨C.2.2.2.1.1, hxS⟩
  have hDom : DomOk w (shcrBaseArmC (S := S) step) (.cons x (shcrEnv s t))
      (ShcrDomPpost S b w k t) cap := compOkAt_mono
    (shcr_baseArm_ok (P := ShcrDomPpost S b w k t) step x s (.cons ((authCodec S).qenc t) .nil)
      ⟨hxF, shcrCtx_hF C⟩
      (compOkAt_post_mono
        (cert_prim_dom2 hCtx (Nat.zero_le _) hCert hCaps hSm hLits (.cons (s.1.1, x) .nil)
          hEnvF ⟨hEnvS, trivial⟩ (cap := c0) (by omega))
        fun (_ : (embedTy RS).denote) ⟨h1, h2⟩ =>
          ⟨by
            simp only [hk0, ↓reduceIte]
            exact h1,
           stShp_step ⟨⟨h2, hsM.1.2⟩, hsM.2⟩⟩))
    (fun _ h => h) (shcr_onCap_le hk0 (by
      unfold shcrOnWorkCap
      omega))
  refine ⟨hDom, ?_⟩
  rcases hShort with hS' | hNoQ
  · unfold shcrBaseArmC
    exact ⟨compQFit_liftP1
        (cert_prim_short hCtx (Nat.zero_le _) hS' hCaps hSm hLits (.cons (s.1.1, x) .nil)
          hEnvF ⟨hEnvS, trivial⟩)
        (.pair (.fst (.fst .v1)) .v0) (.cons x (shcrEnv s t)) rfl,
      fun _ _ => trivial⟩
  · exact compQFit_of_noQueriesB _ hNoQ _

private theorem shcr_baseHon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : ShcrStTy.denote} {t : AuthQuery S} (C : ShcrCtx true S b w n k s t)
    (arg : PT) (x : (embedTy arg).denote) (argShp : RShp (embedTy arg))
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS)
    (ts : List FuelTag) (hxF : ValFitsW w sEnc (embedTy arg) x) (hxS : SatW w 0 (authN0 b k) argShp x)
    (hCert : checkHon2 (t1 := embedTy authRespTy) (t2 := embedTy authStateTy) (respBaseOutH S) (authStShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts (.cons (authStShpH n0N, argShp) .nil)
        (shcrBaseC step)) = true)
    (hCaps : CapsOk (FK S b) (compLoopCaps pqAuthPrimIface (shcrBaseC step)) ts)
    (hSm : TagsSmall (authN0 b k) ts)
    (hLits : CompNatLitsOk pqAuthPrimIface (authN0 b k) (AuthAtomicSmpOk (authN0 b k)) (shcrBaseC step)) :
    ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (shcrBaseArmC (S := S) step) (.cons x (shcrEnv s t))),
      ShcrHonPpost S b w k t v := by
  have hsM := sat_rshp_le (stShp_props true).2.2.2 C.2.2.2
  obtain ⟨_, hC⟩ := cert_prim_hon2 (shcrCtx_ctx C (Nat.zero_le _)) hCert hCaps hSm hLits (.cons (s.1.1, x) .nil)
    ⟨⟨(shcrCtx_hF C).1.1.1, hxF⟩, trivial⟩ ⟨⟨C.2.2.2.1.1, hxS⟩, trivial⟩
  exact (shcr_baseArm_ok step x s (.cons ((authCodec S).qenc t) .nil) ⟨hxF, shcrCtx_hF C⟩
    (compOkAt_post_mono hC fun _ ⟨h1, h2⟩ =>
      ⟨respBaseOutH_to_respFitR h1, stShp_step ⟨⟨h2, hsM.1.2⟩, hsM.2⟩⟩)).2.1

private theorem shcr_genSpk_both {isH : Bool} {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : ShcrStTy.denote} {u : Fin S.N_id} {j : Fin S.N_recv}
    (C : ShcrCtx isH S b w n k s (.genSPK u j))
    (hqS : SatW w 0 (authN0 b k) (t := .prod .nat .nat) (NatB.ofN, NatB.ofN) (u.val, j.val)) :
    let Fk := FK S b
    let arm : Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, ShcrStTy, (authCodec S).Q]
        (.prod authRespAtomicTy ShcrStTy) :=
      .bind (liftAuthPrim1 (genSpkCore S Fk.K_on) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))
    let ρg : Env [.prod .nat .nat, ShcrStTy, (authCodec S).Q] := .cons (u.val, j.val) (shcrEnv s (.genSPK u j))
    (isH = false →
      DomOk w arm ρg (ShcrDomPpost S b w k (.genSPK u j)) (shcrOnWorkCap Fk) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ arm ρg) ∧
    (isH = true → ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval arm ρg),
      ShcrHonPpost S b w k (.genSPK u j) v) := by
  intro Fk arm ρg
  have hN := authN0_ge32 b k
  have hCtx := shcrCtx_ctx C (Nat.zero_le _)
  have hxF : ValFitsW w sEnc (.prod .nat .nat : AtT) (u.val, j.val) := shcrCtx_hQFit C
  have hCaps : CapsOk Fk (compLoopCaps pqAuthPrimIface (rawPrimLift1 (genSpkCore S Fk.K_on)))
      [o1, o1, o1, o1, o1, o1] :=
    capsOk_of_rawEq ((compLoopCaps_mapPrim (genSpkCore S Fk.K_on)).trans
      ((compLoopCapsPq_eq_acc pqPrimIface (genSpkCore S Fk.K_on)).trans (by krfl)))
  have hLits := lits_mapPrim hN (genSpkCore S Fk.K_on) (by krfl)
  have hSm := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1, o1, o1, o1, o1, o1] (by decide)
  have hWrap : ∀ {A : AnsPred pqAuthPrimIface}
      {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
      {W : SiteD pqAtomicOps pqAuthPrimIface} {P0 P} {cap : ℕ},
      CompOkAt pqAuthPrimIface w A Q W (rawPrimLift1 (genSpkCore S Fk.K_on))
        (.cons (s.1, (u.val, j.val)) .nil) P0 cap →
      (∀ p, P0 p → P (p.1, (p.2, s.2))) → CompOkAt pqAuthPrimIface w A Q W arm ρg P cap :=
    fun {A Q W P0 P cap} hCore hPost => by
      rw [← Nat.add_zero cap]
      exact compOkAt_bind (w2 := 0) ⟨hxF, shcrCtx_hF C⟩
        (liftP1_ok hCore (.pair (.fst .v1) .v0) ρg rfl ⟨hxF, shcrCtx_hF C⟩ ⟨trivial, trivial⟩ rfl)
        fun p _ hp => compOkAt_ret ⟨trivial, trivial, trivial⟩ (hPost p hp) (by rfl)
  refine ⟨fun hF => ?_, fun hT => ?_⟩
  · subst hF
    have hsM := sat_rshp_le (stShp_props false).2.2.2 C.2.2.2
    let inSpkW : RShp (embedTy (.prod shcrStTy (.prod .nat .nat))) :=
      (shcrStShp false n0N, (NatB.ofN, NatB.ofN))
    have hEvD := checkWp2_mapPrim_dom (genSpkCore S Fk.K_on) [o1, o1, o1, o1, o1, o1] inSpkW
      respOnOutW (shcrStShp false nNext) 78515000 0 0 0 (by krfl)
    have hEvS := checkShort_mapPrim_short (genSpkCore S Fk.K_on) [o1, o1, o1, o1, o1, o1] inSpkW (by krfl)
    exact ⟨hWrap (cert_prim_dom2 hCtx (Nat.zero_le _) hEvD hCaps hSm hLits
        (.cons (s.1, (u.val, j.val)) .nil) ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨C.2.2.2.1, hqS⟩, trivial⟩
        (cap := shcrOnWorkCap Fk) (by
          unfold shcrOnWorkCap
          omega))
      fun _ ⟨h1, h2⟩ => ⟨by
        simp only [show (authGame S).kind (.genSPK u j) = 0 from rfl, ↓reduceIte]
        exact h1,
        stShp_step ⟨h2, hsM.2⟩⟩,
      ⟨compQFit_liftP1 (cert_prim_short hCtx (Nat.zero_le _) hEvS hCaps hSm hLits
          (.cons (s.1, (u.val, j.val)) .nil) ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨C.2.2.2.1, hqS⟩, trivial⟩)
        (.pair (.fst .v1) .v0) ρg rfl, fun _ _ => trivial⟩⟩
  · subst hT
    have hsM := sat_rshp_le (stShp_props true).2.2.2 C.2.2.2
    let inSpkH : RShp (embedTy (.prod shcrStTy (.prod .nat .nat))) :=
      (shcrStShp true n0N, (NatB.ofN, NatB.ofN))
    have hEvH := checkHon2_mapPrim_hon (genSpkCore S Fk.K_on) [o1, o1, o1, o1, o1, o1] inSpkH
      (respBaseOutH S) (shcrStShp true nNext) (by krfl)
    obtain ⟨_, hC0⟩ := cert_prim_hon2 hCtx hEvH hCaps hSm hLits (.cons (s.1, (u.val, j.val)) .nil)
      ⟨⟨(shcrCtx_hF C).1.1, hxF⟩, trivial⟩ ⟨⟨C.2.2.2.1, hqS⟩, trivial⟩
    exact (hWrap hC0 fun _ ⟨h1, h2⟩ => ⟨respBaseOutH_to_respFitR h1, stShp_step ⟨h2, hsM.2⟩⟩).2.1

private theorem shcr_roArm_both {isH : Bool} {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : ShcrStTy.denote} {t : AuthQuery S} (C : ShcrCtx isH S b w n k s t)
    (isRoot : Bool) (hk1 : (authGame S).kind t = 1)
    (x : (roInTy isRoot).denote) (hxF : ValFitsW w sEnc (roInTy isRoot) x)
    (hx : SatW w 0 (authN0 b k) (roInShp isRoot) x) :
    let Fk := FK S b
    (isH = false →
      DomOk w (roArm isRoot Fk.K_cap) (.cons x (shcrEnv s t)) (ShcrDomPpost S b w k t) (shcrOffWorkCap Fk) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ (roArm isRoot Fk.K_cap) (.cons x (shcrEnv s t))) ∧
    (isH = true → ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
        (wireEval (roArm isRoot Fk.K_cap) (.cons x (shcrEnv s t))),
      ShcrHonPpost S b w k t v) := by
  intro Fk
  have hN := authN0_ge32 b k
  have hCtx := shcrCtx_ctx C (Nat.zero_le _)
  have hOff := authQueryOffShpC_sat (w := w) (M := 0) (idx := 0) (N0 := authN0 b k) C.1.2.2.1 t hk1 C.2.2.1
  have hSm := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [cK, cK] (by decide)
  obtain ⟨hCaps, hLits, hNoQ, hEvD, hEvH⟩ := shcr_ro_cert S Fk isRoot hN
  refine ⟨fun hF => ?_, fun hT => ?_⟩
  · subst hF
    have hDom := cert_prim_dom2 hCtx (Nat.zero_le _) hEvD hCaps hSm hLits (.cons x (shcrEnv s t))
      ⟨hxF, shcrCtx_hF C⟩ ⟨hx, C.2.2.2, hOff, trivial⟩ (cap := shcrOffWorkCap Fk) (by
        dsimp only [Fk]
        unfold shcrOffWorkCap
        clear * -
        omega)
    exact ⟨compOkAt_post_mono hDom fun _ ⟨h1, h2⟩ =>
        ⟨by
          simp only [hk1, Nat.one_ne_zero, ↓reduceIte]
          exact h1,
         stShp_step h2⟩,
      compQFit_of_noQueriesB _ hNoQ _⟩
  · subst hT
    obtain ⟨_, hH⟩ := cert_prim_hon2 hCtx hEvH hCaps hSm hLits (.cons x (shcrEnv s t))
      ⟨hxF, shcrCtx_hF C⟩ ⟨hx, C.2.2.2, hOff, trivial⟩
    exact (compOkAt_post_mono hH fun _ ⟨h1, h2⟩ => ⟨respBaseOutH_to_respFitR h1, stShp_step h2⟩).2.1

section StepDispatchWrap
attribute [local irreducible] shcrBaseArmC liftAuthPrim1 syncShcrShadowRespC
  roBaseShadowArmC roRootBaseShadowArmC

private theorem shcr_step_raw_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    {s : ShcrStTy.denote} {t : AuthQuery S} (C : ShcrCtx false S b w n k s t) :
    let Fk := FK S b
    let cap := if (authGame S).kind t = 0 then shcrOnWorkCap Fk else shcrOffWorkCap Fk
    (DomOk w (shcrKindHandlePostC S Fk) (shcrEnv s t) (ShcrDomPpost S b w k t) cap ∧
     compQFit pqPrimShortRawAns AuthPTagDomQ (shcrKindHandlePostC S Fk) (shcrEnv s t)) ∧
    (DomOk w (shcrKindHandlePreC S Fk) (shcrEnv s t)
        (Sum.elim (ShcrDomPpost S b w k t) (ShcrDomPpause S b w k t)) cap ∧
     compQFit pqPrimShortRawAns AuthPTagDomQ (shcrKindHandlePreC S Fk) (shcrEnv s t)) := by
  intro Fk cap
  have hN := authN0_ge32 b k
  have hOn3 : (authGame S).kind t = 0 →
      ∃ i : Fin 3, SatW w 0 (authN0 b k) (authQueryOnShp3 S i) ((authCodec S).qenc t) :=
    fun hk0 => authQueryOnShp3_sat C.1.2.2.2.1 hN C.1.2.2.1 t hk0 C.2.2.1
  have hOffC : (authGame S).kind t = 1 →
      SatW w 0 (authN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) :=
    fun hk1 => authQueryOffShpC_sat C.1.2.2.1 t hk1 C.2.2.1
  have hSm1 := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1] (by decide)
  have hSm2 := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1, o1] (by decide)
  obtain ⟨hCInit, hCCorr, hQCorr, hCOpk, hCReg⟩ := shcr_base_caps S Fk
  dsimp only [shcrKindHandlePostC, shcrKindHandlePreC]
  refine dispatchAuthQ_prePost_domShort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t (shcrCtx_hF C)
    (ShcrDomPpost S b w k t) (ShcrDomPpause S b w k t) cap
    (fun u heq => by
      subst heq
      obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_baseDomShort C .nat u.val NatB.ofN (fun st a => initPrin1KeyKB Fk st a) [o1]
        8943625 (by decide) (shcrCtx_hQFit C) (by
          fin_cases fi
          all_goals exact hq3)
        (by shcr_eval eval_initPrin_dom Fk)
        (Or.inl (by shcr_eval eval_initPrin_short Fk)) hCInit hSm1
        (compNatLitsOk_of_leB hN _ (auth_lits_initPrin Fk)) rfl)
    (fun u heq => by
      subst heq
      obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_baseDomShort C .nat u.val NatB.ofN (fun st a => corruptKB Fk st a) [o1, o1] 0
        (by decide) (shcrCtx_hQFit C) (by
          fin_cases fi
          all_goals exact hq3)
        (by shcr_eval eval_corrupt_dom Fk) (Or.inr hQCorr) hCCorr hSm2
        (compNatLitsOk_of_leB hN _ (auth_lits_corrupt Fk)) rfl)
    (fun u j heq => by
      subst heq
      obtain ⟨fi, hq3⟩ := hOn3 rfl
      dsimp only [cap]
      simp only [show (authGame S).kind (.genSPK u j) = 0 from rfl, ↓reduceIte]
      exact (shcr_genSpk_both C (by
        fin_cases fi
        all_goals exact hq3)).1 rfl)
    (fun u j o heq => by
      subst heq
      obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_baseDomShort C (.prod .nat (.prod .nat .nat)) _ (NatB.ofN, (NatB.ofN, NatB.ofN))
        (fun st a => genOpkKB Fk st a) [o1] 8943625 (by decide) (shcrCtx_hQFit C) (by
          fin_cases fi
          all_goals exact hq3)
        (by shcr_eval eval_genOpk_dom Fk) (Or.inl (by shcr_eval eval_genOpk_short Fk))
        hCOpk hSm1 (compNatLitsOk_of_leB hN _ (auth_lits_genOpk Fk)) rfl)
    (fun u i bu m0 m1 heq => by
      subst heq
      obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_sendBoth_dom_short C true _ rfl (shcrCtx_hQFit C) (by
        fin_cases fi
        all_goals exact sat_rshp_le (by krfl) hq3))
    (fun u i bu m0 m1 heq => by
      subst heq
      obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_sendBoth_dom_short C false _ rfl (shcrCtx_hQFit C) (by
        fin_cases fi
        all_goals exact sat_rshp_le (by krfl) hq3))
    (fun ki j o msg heq => by
      subst heq
      obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_recvBoth_dom_short C true _ fi rfl (shcrCtx_hQFit C) (by
        fin_cases fi
        all_goals exact hq3))
    (fun ki j l msg heq => by
      subst heq
      obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_recvBoth_dom_short C false _ fi rfl (shcrCtx_hQFit C) (by
        fin_cases fi
        all_goals exact hq3))
    (fun x heq => by
      subst heq
      dsimp only [cap]
      simp only [show (authGame S).kind (.roQuery x) = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
      exact (shcr_roArm_both C false rfl x (shcrCtx_hQFit C) (hOffC rfl)).1 rfl)
    (fun rk dh heq => by
      subst heq
      dsimp only [cap]
      simp only [show (authGame S).kind (.roRootQuery rk dh) = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
      exact (shcr_roArm_both C true rfl (rk, dh) (shcrCtx_hQFit C) (hOffC rfl)).1 rfl)
    (fun heq => by
      subst heq
      dsimp only [ShcrDomPpost, cap]
      simp only [show (authGame S).kind .revealDhSecrets = 0 from rfl, ↓reduceIte]
      have hR : SatW w 0 (authN0 b k) respOnOutW (Sum.inl ()) ∧
          SatW w 0 (authN0 b (k + 1)) (stShp false n0N) s :=
        ⟨trivial, sat_rshp_mono_noM (stShp_props false).2.1 (authN0_mono_succ b k) C.2.2.2⟩
      exact ⟨⟨compOkAt_ret (w := w) (e := .pair (.inl .unit) .v1)
          (ρ := .cons (t := (.unit : AtT)) () (shcrEnv s .revealDhSecrets))
          ⟨trivial, trivial⟩ hR (Nat.zero_le _), trivial⟩,
        ⟨compOkAt_ret (w := w) (e := .inl (.pair (.inl .unit) .v1))
          (ρ := .cons (t := (.unit : AtT)) () (shcrEnv s .revealDhSecrets))
          ⟨trivial, trivial⟩ hR (Nat.zero_le _), trivial⟩⟩)
    (fun sk heq => by
      subst heq
      obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_baseDomShort C (B 32) sk bMaxM (fun st a => registerKB st a) [] 75658426
        (by decide) (shcrCtx_hQFit C) (by
          fin_cases fi
          all_goals exact hq3)
        (by shcr_eval eval_register_dom)
        (Or.inl (by shcr_eval eval_register_short)) hCReg trivial
        (compNatLitsOk_of_leB hN _ auth_lits_register) rfl)

private theorem shcr_step_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : ShcrStTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (stShp false n0N) s) :
    let hw0 := hw0OfSide hs
    let Rd := canonAuShcrR2 S b w hw0
    let ρ := Env.cons s (.cons ((authCodec S).qenc t) .nil)
    let cap := if (authGame S).kind t = 0 then shcrOnWorkCap (FK S b) else shcrOffWorkCap (FK S b)
    PrimPhaseOk hw0 Rd.handlePost ρ (ShcrDomPpost S b w k t) cap ∧
    PrimPhaseOk hw0 Rd.handlePre ρ (Sum.elim (ShcrDomPpost S b w k t) (ShcrDomPpause S b w k t)) cap := by
  have C : ShcrCtx false S b w n k s t := ⟨hs, hk, hq, hS⟩
  obtain ⟨hPost, hPre⟩ := shcr_step_raw_dom_short C
  exact ⟨prim_reSamp_dom_short hs _ _ (shcr_inRange_all S b).2.2.2.2.1 (shcr_ops_all S b).handlePost
      (shcrCtx_hF C) hPost.1 hPost.2,
    prim_reSamp_dom_short hs _ _ (shcr_inRange_all S b).2.1 (shcr_ops_all S b).handlePre
      (shcrCtx_hF C) hPre.1 hPre.2⟩

section IrredStepHon
attribute [local irreducible] wireEval gsupp

private theorem shcr_step_honest {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : ShcrStTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (stShp true n0N) s) :
    let hw0 := hw0OfSide hs
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
      (wireEval (canonAuShcrR2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))),
      ShcrHonPpost S b w k t v) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
      (wireEval (canonAuShcrR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
      Sum.elim (ShcrHonPpost S b w k t) (ShcrHonPpause S b w k t) v) := by
  intro hw0
  change (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (shcrKindHandlePostC S (FK S b)))) _), _) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (shcrKindHandlePreC S (FK S b)))) _), _)
  have C : ShcrCtx true S b w n k s t := ⟨hs, hk, hq, hS⟩
  have hN := authN0_ge32 b k
  let Fk := FK S b
  let isBaseQ : AuthQuery S → Prop := fun q =>
    match q with
    | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => False
    | _ => True
  have hBase : ∀ (t' : AuthQuery S), t = t' → isBaseQ t' →
      SatW w 0 (authN0 b k) (authQueryBaseShpH S) ((authCodec S).qenc t') :=
    fun t' ht h => authQueryBaseShpH_sat hs.2.2.2.1 hN hs.2.2.1 t'
      ⟨fun _ _ _ _ _ he => cast (congrArg isBaseQ he) h,
       fun _ _ _ _ _ he => cast (congrArg isBaseQ he) h⟩
      ⟨fun _ _ _ _ he => cast (congrArg isBaseQ he) h,
       fun _ _ _ _ he => cast (congrArg isBaseQ he) h⟩ (ht ▸ hq)
  have hSm1 := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1] (by decide)
  have hSm2 := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1, o1] (by decide)
  obtain ⟨hCInit, hCCorr, _, hCOpk, hCReg⟩ := shcr_base_caps S Fk
  have hRaw :
      (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (shcrKindHandlePostC S Fk) (shcrEnv s t)),
        ShcrHonPpost S b w k t v) ∧
      (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (shcrKindHandlePreC S Fk) (shcrEnv s t)),
        Sum.elim (ShcrHonPpost S b w k t) (ShcrHonPpause S b w k t) v) := by
    dsimp only [shcrKindHandlePostC, shcrKindHandlePreC]
    refine gsupp_dispatchAuthQ_prePost _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t
      (ShcrHonPpost S b w k t) (ShcrHonPpause S b w k t)
      (fun u heq => by
        subst heq
        exact shcr_baseHon C .nat u.val NatB.ofN (fun st a => initPrin1KeyKB Fk st a) [o1]
          (shcrCtx_hQFit C) (hBase _ rfl trivial) (by shcr_eval eval_initPrin_hon Fk S) hCInit hSm1
          (compNatLitsOk_of_leB hN _ (auth_lits_initPrin Fk)))
      (fun u heq => by
        subst heq
        exact shcr_baseHon C .nat u.val NatB.ofN (fun st a => corruptKB Fk st a) [o1, o1]
          (shcrCtx_hQFit C) (hBase _ rfl trivial) (by shcr_eval eval_corrupt_hon Fk S) hCCorr hSm2
          (compNatLitsOk_of_leB hN _ (auth_lits_corrupt Fk)))
      (fun u j heq => by
        subst heq
        exact (shcr_genSpk_both C (hBase _ rfl trivial)).2 rfl)
      (fun u j o heq => by
        subst heq
        exact shcr_baseHon C (.prod .nat (.prod .nat .nat)) _ (NatB.ofN, (NatB.ofN, NatB.ofN))
          (fun st a => genOpkKB Fk st a) [o1] (shcrCtx_hQFit C) (hBase _ rfl trivial)
          (by shcr_eval eval_genOpk_hon Fk S) hCOpk hSm1
          (compNatLitsOk_of_leB hN _ (auth_lits_genOpk Fk)))
      (fun u i bu m0 m1 heq => by
        subst heq
        exact shcr_sendBoth_hon C true u bu m0 m1 _ (Or.inl ⟨i, rfl, rfl⟩) (shcrCtx_hQFit C))
      (fun u i bu m0 m1 heq => by
        subst heq
        exact shcr_sendBoth_hon C false u bu m0 m1 _ (Or.inr ⟨i, rfl, rfl⟩) (shcrCtx_hQFit C))
      (fun ki j o msg heq => by
        subst heq
        exact shcr_recvArm_hon C true ki j _ msg (Or.inl ⟨o, rfl, rfl⟩) (shcrCtx_hQFit C))
      (fun ki j l msg heq => by
        subst heq
        exact shcr_recvArm_hon C false ki j _ msg (Or.inr ⟨l, rfl, rfl⟩) (shcrCtx_hQFit C))
      (fun x heq => by
        subst heq
        exact (shcr_roArm_both C false rfl x (shcrCtx_hQFit C) (hBase _ rfl trivial)).2 rfl)
      (fun rk dh heq => by
        subst heq
        exact (shcr_roArm_both C true rfl (rk, dh) (shcrCtx_hQFit C) (hBase _ rfl trivial)).2 rfl)
      (fun heq => by
        subst heq
        have hP : ShcrHonPpost S b w k .revealDhSecrets (.inl (), s) :=
          ⟨trivial, sat_rshp_mono_noM (stShp_props true).2.1 (authN0_mono_succ b k) hS⟩
        exact ⟨fun _ hv => (mem_gsupp_wireEval_ret hv).symm ▸ hP,
          fun _ hv => (mem_gsupp_wireEval_ret hv).symm ▸ hP⟩)
      (fun sk heq => by
        subst heq
        exact shcr_baseHon C (B 32) sk bMaxM (fun st a => registerKB st a) [] (shcrCtx_hQFit C)
          (hBase _ rfl trivial) (by shcr_eval eval_register_hon S) hCReg trivial
          (compNatLitsOk_of_leB hN _ auth_lits_register))
  exact ⟨gsupp_canonAuthPrimC_reSamp_honest hw0 _ (shcr_inRange_all S b).2.2.2.2.1 hRaw.1,
    gsupp_canonAuthPrimC_reSamp_honest hw0 _ (shcr_inRange_all S b).2.1 hRaw.2⟩

end IrredStepHon

end StepDispatchWrap

/-! ## §4. Query Counts, Per-Kind `costAtS`/`stepFuel`, & Heap Schedule -/

private theorem liftAuthPrim1_queries_le_unit {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List AtT} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftAuthPrim1 c e).queries (fun _ => 1) (fun _ => 0) ≤ c.queries (fun _ => 1) (fun _ => 0) := by
  have hm := mapComp_queries_le tlAuthPrim (fun _ => 1) (fun _ => 0) authPrimIfacePrimQueryWeight tlAuthPrim_primW c
  unfold liftAuthPrim1
  simp only [Comp.queries, Nat.zero_add]
  rw [compRename_queries]
  exact hm

private theorem shcrBaseArmC_queries_le (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS) {Γ : List AtT} {Q : ℕ}
    (hq : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (st : Var Γ₁ authStateTy) (x : Var Γ₂ arg), (step (Δ := Δ) st x).queries (fun _ => 1) (fun _ => 0) ≤ Q) :
    (shcrBaseArmC S step (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) ≤ Q := by
  have hl := liftAuthPrim1_queries_le_unit
    (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x => step st x)
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: ShcrStTy :: Γ) _)
  have h0 := hq (st := .vz) (x := .vz) (Γ₁ := [authStateTy, .prod authStateTy arg])
    (Γ₂ := [arg, authStateTy, .prod authStateTy arg]) (Δ := [arg, authStateTy, .prod authStateTy arg])
  unfold shcrBaseArmC
  simp only [letV, Comp.letC, Comp.queries, Nat.add_zero, Nat.zero_add] at hl ⊢
  exact hl.trans h0

private theorem shcr_handle_queries_unit_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    (shcrKindHandlePreC S F).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min (authKindCounts b 0) S.N_dh ∧
    (shcrKindHandlePostC S F).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min (authKindCounts b 0) S.N_dh := by
  intro F
  have hKon : F.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  rw [← hKon]
  let Qub := 40 + 20 * min F.K_on S.N_dh
  have hWrap : ∀ {Γ t u} {c : Comp pqAtomicOps pqAuthPrimIface Γ t} {e : Expr pqAtomicOps (t :: Γ) u},
      c.queries (fun _ => 1) (fun _ => 0) ≤ Qub →
      (Comp.bind c (.ret e)).queries (fun _ => 1) (fun _ => 0) ≤ Qub := fun h => by
    change _ + 0 ≤ Qub
    rw [Nat.add_zero]
    exact h
  have hSyncZ : ∀ {Γ : List AtT} (scsE roE),
      (syncShcrShadowRespC F.K_cap (Γ := Γ) scsE roE).queries (fun _ => 1) (fun _ => 0) = 0 :=
    fun _ _ => by
      unfold syncShcrShadowRespC
      simp only [Comp.queries, syncRoBothC_queries_zero, Nat.add_zero]
  have hSndQ : ∀ opk, (sendCore S F.K_on F.K_ro opk).queries (fun _ => 1) (fun _ => 0) ≤
      25 + 10 * min F.K_on S.N_dh := fun opk => by
    simp only [sendCore, letV, Comp.letC, Comp.queries, Nat.zero_add]
    exact shcrSendKC_queries_prim_le S F.K_on F.K_ro opk
      (.vz : Var [shcrStTy, .prod shcrStTy sendQTy] _)
      (.vz : Var [sendQTy, shcrStTy, .prod shcrStTy sendQTy] _)
  have hLS : ∀ {a : PT} {Γ : List AtT} {c : Comp pqxdhOps pqPrimIface [a] (.prod authRespTy shcrStTy)}
      {e : Expr pqAtomicOps Γ (embedTy a)}
      {roE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy},
      c.queries (fun _ => 1) (fun _ => 0) ≤ Qub →
      (Comp.bind (liftAuthPrim1 c e) (syncShcrShadowRespC F.K_cap .v0 roE)).queries
        (fun _ => 1) (fun _ => 0) ≤ Qub := fun {a Γ c e roE} hq => by
    have hl := liftAuthPrim1_queries_le_unit c e
    simp only [Comp.queries, hSyncZ, Nat.add_zero] at hl ⊢
    exact hl.trans hq
  have hBaseQ : ∀ {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS) {Q : ℕ},
      (∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
        (st : Var Γ₁ authStateTy) (x : Var Γ₂ arg), (step (Δ := Δ) st x).queries (fun _ => 1) (fun _ => 0) ≤ Q) →
      Q ≤ Qub →
      (shcrBaseArmC S step (Γ := [(authCodec S).Q])).queries (fun _ => 1) (fun _ => 0) ≤ Qub :=
    fun {_} step {_} hq hle => (shcrBaseArmC_queries_le S step hq (Γ := [(authCodec S).Q])).trans hle
  have hInit := hBaseQ _ (initPrin1KeyKB_queries_prim_le F) (by
    dsimp only [Qub]
    omega)
  have hCorr := hBaseQ _ (fun st u => (corruptKB_queries_prim_le F st u).le) (Nat.zero_le Qub)
  have hGen : (Comp.bind (liftAuthPrim1 (genSpkCore S F.K_on) (.pair (.fst .v1) .v0))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
      Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, ShcrStTy, (authCodec S).Q] _).queries
      (fun _ => 1) (fun _ => 0) ≤ Qub := hWrap ((liftAuthPrim1_queries_le_unit _ _).trans (by
    simp only [genSpkCore, letV, Comp.letC, Comp.queries, Nat.zero_add]
    exact (shcrGenSpkB_queries S F.K_on
      (.vz : Var [shcrStTy, _] _) (.vz : Var [.prod .nat .nat, shcrStTy, _] _)).le.trans (by
      dsimp only [Qub]
      omega)))
  have hOpk := hBaseQ _ (genOpkKB_queries_prim_le F) (by
    dsimp only [Qub]
    omega)
  have hSndPost := fun opk => hLS (Γ := [authSendQAtomicTy, ShcrStTy, (authCodec S).Q])
    (e := .pair (.fst .v1) .v0) (roE := .snd .v2) ((hSndQ opk).trans (by
      dsimp only [Qub]
      omega))
  have hSndPre : ∀ opk, (Comp.bind (liftAuthPrim1 (tryPauseWrap S F.K_on opk) (.pair (.fst .v1) .v0))
      (.caseOpt .v0 (.bind (.bind (liftAuthPrim1 (sendCore S F.K_on F.K_ro opk) (.pair (.fst .v2) .v1))
          (syncShcrShadowRespC F.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
        (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3))))) :
      Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, ShcrStTy, (authCodec S).Q] _).queries
      (fun _ => 1) (fun _ => 0) ≤ Qub := fun opk => by
    have h1 := (liftAuthPrim1_queries_le_unit (tryPauseWrap S F.K_on opk)
      (.pair (.fst .v1) .v0 : Expr pqAtomicOps [authSendQAtomicTy, ShcrStTy, (authCodec S).Q] _)).trans (by
        simp only [tryPauseWrap, Comp.queries, letV, bindV, Comp.letC, Nat.add_zero, Nat.zero_add]
        exact (tryPauseC_queries S F.K_on opk (.vz : Var [shcrStTy, .prod shcrStTy sendQTy] _)
          (.vz : Var [sendQTy, shcrStTy, .prod shcrStTy sendQTy] _)).le)
    have h2 := (liftAuthPrim1_queries_le_unit (sendCore S F.K_on F.K_ro opk)
      (.pair (.fst .v2) .v1 : Expr pqAtomicOps
        [embedTy (.opt (.prod (B 1568) pauseTy)), authSendQAtomicTy, ShcrStTy, (authCodec S).Q] _)).trans
      (hSndQ opk)
    change _ + max ((_ + _) + 0) 0 ≤ Qub
    rw [hSyncZ, Nat.add_zero, Nat.max_eq_left (Nat.zero_le _)]
    exact (Nat.add_le_add h1 h2).trans (by
      dsimp only [Qub]
      omega)
  have hRecv := fun opk => hLS (Γ := [authRecvQAtomicTy, ShcrStTy, (authCodec S).Q])
    (e := .pair (.fst .v1) .v0) (roE := .snd .v2) (c := recvCore S F.K_on F.K_ro opk) (by
      simp only [recvCore, letV, Comp.letC, Comp.queries, Nat.zero_add]
      exact (shcrAcceptKB_queries_prim_le S F.K_on F.K_ro opk _ _).trans (by
        dsimp only [Qub]
        omega))
  have hRo : (roArm false F.K_cap).queries (fun _ => 1) (fun _ => 0) ≤ Qub :=
    hWrap ((roBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _).trans_le (Nat.zero_le _))
  have hRoR : (roArm true F.K_cap).queries (fun _ => 1) (fun _ => 0) ≤ Qub :=
    hWrap ((roRootBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _).trans_le (Nat.zero_le _))
  have hReg := hBaseQ _ registerKB_queries_prim_le (by
    dsimp only [Qub]
    omega)
  exact ⟨dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 1) (fun _ => 0)
      (hWrap hInit) (hWrap hCorr) (hWrap hGen) (hWrap hOpk) (hSndPre true) (hSndPre false)
      (hWrap (hRecv true)) (hWrap (hRecv false)) (hWrap hRo) (hWrap hRoR) (Nat.zero_le Qub) (hWrap hReg),
    dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 1) (fun _ => 0)
      hInit hCorr hGen hOpk (hSndPost true) (hSndPost false) (hRecv true) (hRecv false)
      hRo hRoR (Nat.zero_le _) hReg⟩

private theorem queries_nonCanon_le_mul {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    c.queries nonCanonOverhead (fun _ => 0) ≤ 262144 * c.queries (fun _ => 1) (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ => simp [Comp.queries]
  | query g _ =>
      dsimp only [Comp.queries, nonCanonOverhead]
      split_ifs
      all_goals omega
  | bind _ _ ih1 ih2 =>
      simp only [Comp.queries, Nat.mul_add]
      exact Nat.add_le_add ih1 ih2
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [Comp.queries]
      exact max_le (ih1.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
        (ih2.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [Comp.queries]
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ ih

private def auShcrKindTB (S : Setup) (b : QueryBudget) (n hCost : ℕ) (kk : Fin 2) : ℕ :=
  let F := canonAuthHeadlineFuels S b n
  if kk = 0 then
    min (35 * hCost + F.shcrXP)
      (10850 * (canonAuthSplitNums S b).shcr.cOn + 4000000000 * (authKindCounts b 0 + 1))
  else
    min (35 * hCost + F.shcrXP) (10850 * (canonAuthSplitNums S b).shcr.cOff + 400000000)

private def auShcrKind1TS : ℕ := 150000

private theorem shcr_step_cost_work_le_gen {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {out : AtT}
    (raw : Comp pqAtomicOps pqAuthPrimIface [ShcrStTy, authQueryAtomicTy] out)
    (s : ShcrStTy.denote) (t : AuthQuery S) (kk : Fin 2) (hk : (authGame S).kind t = kk.val)
    (hmOn : kk = 0 → 1 ≤ authKindCounts b 0) (hMax : QueriesIn (AuthPTagMax 32768) raw)
    (hqUnit : raw.queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min (authKindCounts b 0) S.N_dh)
    (hOn : authQueryKind t = 0 →
      costAtS raw (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        (shcrAuth1KeyKindProgH_splitCert S b).cOn)
    (hOff : authQueryKind t = 1 →
      costAtS raw (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        (shcrAuth1KeyKindProgH_splitCert S b).cOff)
    (a0 a1 a2 a3 a4 a5 a6 a7 armRo armRoRoot a10 a11)
    (hDisp : raw = dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 armRo armRoRoot a10 a11)
    (h8 : compQPred (fun _ => false) armRo = true)
    (h9 : compQPred (fun _ => false) armRoRoot = true)
    {xVal : ℕ}
    (hxVal : xVal ≤ if (authGame S).kind t = 0 then shcrOnWorkCap (FK S b) else shcrOffWorkCap (FK S b)) :
    let hw0 := hw0OfSide hs
    let cm := reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths raw)
    35 * costAtS cm (.cons s (.cons ((authCodec S).qenc t) .nil)) + xVal ≤
      auShcrKindTB S b n cm.cost kk := by
  intro hw0 cm
  have hKon : (AuthKindFuels.ofBudget S b).K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  have hKro : (AuthKindFuels.ofBudget S b).K_ro ≤ authKindCounts b 1 + authKindCounts b 0 :=
    AuthKindFuels.K_ro_le_sum S b
  have hBits := bits_K_cap_le_three_q_succ S b
  have hm0 : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have hm1 : authKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  have hcost := costAtS_le_cost cm (.cons s (.cons ((authCodec S).qenc t) .nil))
  by_cases hkk : kk = 0
  · subst hkk
    simp only [hk, Fin.val_zero, ↓reduceIte, auShcrKindTB] at hxVal ⊢
    have h1on := hmOn rfl
    refine le_min (by
      dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, shcrOnWorkCap, FK] at hxVal ⊢
      clear * - hcost hxVal h1on hKon hKro hBits hm0 hm1
      omega) ?_
    have h12 : costAtS cm (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        costAtS raw (.cons s (.cons ((authCodec S).qenc t) .nil)) +
          262144 * (40 + 20 * min (authKindCounts b 0) S.N_dh) :=
      ((costAtS_reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths raw)
          (.cons s (.cons ((authCodec S).qenc t) .nil))).trans_le
        (canonAuthPrimC_costAtS_le_add_queries raw hMax _)).trans
        (Nat.add_le_add_left ((queries_nonCanon_le_mul raw).trans (Nat.mul_le_mul_left _ hqUnit)) _)
    have hMin : min (authKindCounts b 0) S.N_dh ≤ authKindCounts b 0 := Nat.min_le_left _ _
    have hRaw := hOn (Fin.ext hk)
    have hcOn : (canonAuthSplitNums S b).shcr.cOn = (shcrAuth1KeyKindProgH_splitCert S b).cOn := rfl
    rw [shcrAuth1KeyKindProgH_splitCert_cOn] at hRaw
    rw [hcOn, shcrAuth1KeyKindProgH_splitCert_cOn]
    dsimp only [shcrOnWorkCap, FK] at hxVal ⊢
    rw [hKon] at hRaw hxVal ⊢
    clear * - h12 hRaw hxVal h1on hKro hBits hm0 hm1 hMin
    omega
  · obtain rfl := fin2_eq_one_of_ne_zero hkk
    simp only [hk, Fin.val_one, Nat.one_ne_zero, hkk, ↓reduceIte, auShcrKindTB] at hxVal ⊢
    refine le_min (by
      dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, shcrOffWorkCap, FK] at hxVal ⊢
      clear * - hcost hxVal hBits
      omega) ?_
    have hk1 : authQueryKind t = 1 := Fin.ext hk
    have hEq : costAtS cm (.cons s (.cons ((authCodec S).qenc t) .nil)) =
        costAtS raw (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
      dsimp only [cm]
      rw [costAtS_reSampC, hDisp]
      exact prim_dispatch_canonPrim_costAtS_off s t hk1 a0 a1 a2 a3 a4 a5 a6 a7 armRo armRoRoot
        a10 a11 h8 h9
    have hRaw := hOff hk1
    have hcOff : (canonAuthSplitNums S b).shcr.cOff = (shcrAuth1KeyKindProgH_splitCert S b).cOff := rfl
    rw [shcrAuth1KeyKindProgH_splitCert_cOff] at hRaw
    rw [hEq, hcOff, shcrAuth1KeyKindProgH_splitCert_cOff]
    dsimp only [shcrOffWorkCap, FK] at hxVal ⊢
    clear * - hRaw hxVal hBits
    omega

private theorem shcr_step_cost_work {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (s : ShcrStTy.denote) (t : AuthQuery S) (kk : Fin 2)
    (hk : (authGame S).kind t = kk.val) (hmOn : kk = 0 → 1 ≤ authKindCounts b 0) {xVal : ℕ}
    (hxVal : xVal ≤ if (authGame S).kind t = 0 then shcrOnWorkCap (FK S b) else shcrOffWorkCap (FK S b)) :
    let hw0 := hw0OfSide hs
    let Rd := canonAuShcrR2 S b w hw0
    35 * costAtS Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) + xVal ≤
      auShcrKindTB S b n Rd.handlePre.cost kk ∧
    35 * costAtS Rd.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) + xVal ≤
      auShcrKindTB S b n Rd.handlePost.cost kk :=
  ⟨shcr_step_cost_work_le_gen hs (shcrKindHandlePreC S (FK S b)) s t kk hk hmOn
      (shcrAH_max32768 S b).handlePre (shcr_handle_queries_unit_le S b).1
      (fun h0 => (shcrAuth1KeyKindProgH_splitCert S b).pre_on_le s t h0)
      (fun h1' => (shcrAuth1KeyKindProgH_splitCert S b).pre_off_le s t h1')
      _ _ _ _ _ _ _ _ _ _ _ _ rfl
      (shcr_ro_wrap_noQ S (FK S b) false) (shcr_ro_wrap_noQ S (FK S b) true) hxVal,
   shcr_step_cost_work_le_gen hs (shcrKindHandlePostC S (FK S b)) s t kk hk hmOn
      (shcrAH_max32768 S b).handlePost (shcr_handle_queries_unit_le S b).2
      (fun h0 => (shcrAuth1KeyKindProgH_splitCert S b).post_on_le s t h0)
      (fun h1' => (shcrAuth1KeyKindProgH_splitCert S b).post_off_le s t h1')
      _ _ _ _ _ _ _ _ _ _ _ _ rfl
      (shcr_ro_cert S (FK S b) false (N0 := 2 ^ 32) le_rfl).2.2.1
      (shcr_ro_cert S (FK S b) true (N0 := 2 ^ 32) le_rfl).2.2.1 hxVal⟩

private def auShcrDelta (S : Setup) (b : QueryBudget) (n : ℕ) : Fin 2 → ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).shcr

private def auShcrHpInit (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ) : ℕ :=
  pqCanonHB w (authNIO n) +
    ((70 * (authNIO n + 1) + 30000) + (35 * (canonAuShcrR2 S b w hw0).init.cost + 1000000000))

private def auShcrHp₁ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auShcrHpInit S b hw0 n + c0 * auShcrDelta S b n 0 + c1 * auShcrDelta S b n 1

private def auShcrHpD (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ) : ℕ :=
  auShcrHp₁ S b hw0 n (authKindCounts b 0) (authKindCounts b 1) +
    (30000 + (35 * (canonAuShcrR2 S b w hw0).chDone.cost + 1000000000))

private def auShcrHp₂ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auShcrHp₁ S b hw0 n c0 c1 +
    ((70 * (authNIO n + 1) + 30000) +
      (35 * (canonAuShcrR2 S b w hw0).resume.cost + (canonAuthHeadlineFuels S b n).shcrXR))

private def auShcrHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

section IrredSched
attribute [local irreducible] canonAuShcrR2 shcrAuth1KeyKindProgH canonAuthSplitNums

private theorem auShcr_hp_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let hw0 := hw0OfSide hs
    auShcrHp₁ S b hw0 n c0 c1 ≤ auShcrHm S b n ∧
    auShcrHpD S b hw0 n + ((70 * (authNIO n + 1) + 30000) +
        (35 * (canonAuShcrR2 S b w hw0).finish.cost + (canonAuthHeadlineFuels S b n).shcrXF)) ≤ auShcrHm S b n ∧
    auShcrHp₂ S b hw0 n c0 c1 + ((70 * (authNIO n + 1) + 30000) +
        (35 * (canonAuShcrR2 S b w hw0).finish.cost + (canonAuthHeadlineFuels S b n).shcrXF)) ≤ auShcrHm S b n := by
  have hw0 := hw0OfSide hs
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2
  have hFull := canonAuShcr_hp_le_hm S b hw0 hq192 (n := n)
    (c0 := authKindCounts b 0) (c1 := authKindCounts b 1) le_rfl le_rfl
  have hAt := canonAuShcr_hp_le_hm S b hw0 hq192 (n := n) hc0 hc1
  dsimp only [auShcrHp₁, auShcrHpInit, auShcrHpD, auShcrHp₂, auShcrHm, auShcrDelta,
    pqCanon2HpRes, canonAuthHeadlineFuels] at hFull hAt ⊢
  omega

private theorem lay_ndesSlopeTD_le {t : AtT} (L : Lay t) {w nIO len : ℕ}
    (hs : laySlope L + 2 ≤ 70) (hc : layConst L ≤ 29000) (hw192 : w ≤ 192) (hlen : len ≤ nIO + 1) :
    ndesSlopeTD L w len ≤ 70 * (nIO + 1) + 30000 := by
  have hm := Nat.mul_le_mul hs hlen
  unfold ndesSlopeTD
  omega

private theorem bool_ndesSlopeTD_le {w : ℕ} (hw192 : w ≤ 192) : ndesSlopeTD boolLay w 1 ≤ 30000 := by
  have h1 : laySlope boolLay + 2 ≤ 20 := by decide
  have h2 : layConst boolLay ≤ 500 := by decide
  unfold ndesSlopeTD
  omega

private theorem pbSer_time_pre_le (w : ℕ) (k : ℕ+) (x : Bytes) :
    (pbSer w k [true]).time x ≤ 48 * (BitCodec.encode x).length + 46 := by
  have h := flatSer_time_bits_le (S := pqAtomicSig) (w := w) regLen_ge13 (PB k) trivial [true] x
  have hb : (flatSer regLen_ge13 (PB k) trivial [true]).bits x = BitCodec.encode x :=
    pbSer_bits w k [true] x
  rw [hb] at h
  simpa only [pbSer, tyNodes, List.length_singleton] using h

private theorem auShcr_stepSched {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (rem : Fin 2 → ℕ) (kk : Fin 2) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (t : AuthQuery S) (hk : (authGame S).kind t = kk.val) (hCost cAdd : ℕ) (hcAdd : cAdd ≤ 15) :
    let F := canonAuthHeadlineFuels S b n
    let tB := auShcrKindTB S b n hCost kk
    let tS := if kk = 0 then F.shcrTSP else auShcrKind1TS
    tS ≤ pqCanonTSMax (authNIO n) ∧
    ((70 * (n + 1) + 30000 + 5) + tB + (cAdd + (2 + 2 * tS)) + 1 ≤
      stepFuel w ((70 * (n + 1) + 30000 + 5) + (35 * hCost + F.shcrXP) +
        (cAdd + (2 + 2 * F.shcrTSP)) + 1) F.shcrKsPre (authGame S) t) ∧
    (auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) + (F.shcrTDP + tB + 2) ≤
      auShcrHp₁ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
        (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1)) ∧
    (auShcrHp₂ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) + (F.shcrTDO + tB) ≤
      auShcrHp₂ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
        (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1)) := by
  intro F tB tS
  obtain ⟨_, _, _, hU0, hU1⟩ := kStep_upd b rem kk hrem hr0 hr1
  have hnGe := authNIO_ge_n n
  have hMain : tS ≤ pqCanonTSMax (authNIO n) ∧ tS ≤ F.shcrTSP ∧ tB ≤ 35 * hCost + F.shcrXP ∧
      ((70 * (n + 1) + 30000 + 5) + tB + (cAdd + (2 + 2 * tS)) + 1 ≤
        F.shcrKsPre.getD ((authGame S).kind t)
          ((70 * (n + 1) + 30000 + 5) + (35 * hCost + F.shcrXP) + (cAdd + (2 + 2 * F.shcrTSP)) + 1)) ∧
      70 * (n + 1) + 30000 + tB + 2 ≤ auShcrDelta S b n kk := by
    by_cases hkk : kk = 0
    · subst hkk
      have htB : tB = min (35 * hCost + F.shcrXP)
          (10850 * (canonAuthSplitNums S b).shcr.cOn + 4000000000 * (authKindCounts b 0 + 1)) := by
        dsimp only [tB, auShcrKindTB, F]
        simp only [↓reduceIte]
      have hml : tB ≤ 35 * hCost + F.shcrXP := htB ▸ Nat.min_le_left _ _
      have hmr : tB ≤ 10850 * (canonAuthSplitNums S b).shcr.cOn + 4000000000 * (authKindCounts b 0 + 1) :=
        htB ▸ Nat.min_le_right _ _
      refine ⟨?_, le_rfl, hml, ?_, ?_⟩
      · dsimp only [tS, F, canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax]
        simp only [↓reduceIte]
        clear * - hnGe
        omega
      · rw [hk, Fin.val_zero]
        dsimp only [tS, F, canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonKindList]
        simp only [↓reduceIte, List.getD_cons_zero]
        clear * - hmr hcAdd
        omega
      · dsimp only [auShcrDelta, pqCanonDelta]
        clear * - hmr
        omega
    · obtain rfl := fin2_eq_one_of_ne_zero hkk
      have htB : tB = min (35 * hCost + F.shcrXP) (10850 * (canonAuthSplitNums S b).shcr.cOff + 400000000) := by
        dsimp only [tB, auShcrKindTB, F]
        simp only [hkk, ↓reduceIte]
      have hml : tB ≤ 35 * hCost + F.shcrXP := htB ▸ Nat.min_le_left _ _
      have hmr : tB ≤ 10850 * (canonAuthSplitNums S b).shcr.cOff + 400000000 := htB ▸ Nat.min_le_right _ _
      refine ⟨?_, ?_, hml, ?_, ?_⟩
      · dsimp only [tS, auShcrKind1TS, pqCanonTSMax]
        simp only [hkk, ↓reduceIte]
        omega
      · dsimp only [tS, auShcrKind1TS, F, canonAuthHeadlineFuels, canonAuthNatFuels]
        simp only [hkk, ↓reduceIte]
        omega
      · rw [hk, Fin.val_one]
        dsimp only [tS, auShcrKind1TS, F, canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonKindList]
        simp only [hkk, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]
        clear * - hmr hcAdd
        omega
      · dsimp only [auShcrDelta, pqCanonDelta]
        clear * - hmr
        omega
  obtain ⟨hts, htsP, hml, hK, hD⟩ := hMain
  have hHpStep : ∀ (base : ℕ),
      base + (authKindCounts b 0 - rem 0) * auShcrDelta S b n 0 +
          (authKindCounts b 1 - rem 1) * auShcrDelta S b n 1 + (F.shcrTDP + tB + 2) ≤
        base + (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0) * auShcrDelta S b n 0 +
          (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1) * auShcrDelta S b n 1 :=
    fun base => by
      dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels]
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
  have hHp1 : auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) +
        (F.shcrTDP + tB + 2) ≤
      auShcrHp₁ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
        (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1) :=
    hHpStep (auShcrHpInit S b hw0 n)
  have hHp2Lift : ∀ (a a' r : ℕ), a + (F.shcrTDP + tB + 2) ≤ a' →
      (a + r) + (F.shcrTDO + tB) ≤ a' + r := fun a a' r h => by
    dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels] at h ⊢
    clear * - h
    omega
  refine ⟨hts, le_min (by
      clear * - hml htsP
      omega) (hK.trans (Nat.le_add_right _ _)), hHp1, hHp2Lift _ _ _ hHp1⟩

end IrredSched

/-! ## §5. `Auth2StagePack`, `Auth2StageHonestPack`, & Exported Closed Certificates -/

private theorem shcr_qBounds (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    let Rd := canonAuShcrR2 S b w hw0
    Rd.init.queries (fun _ => 1) (fun _ => 0) ≤
      min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.chDone.queries (fun _ => 1) (fun _ => 0) ≤
      min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.resume.queries (fun _ => 1) (fun _ => 0) ≤
      min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.finish.queries (fun _ => 1) (fun _ => 0) ≤
      min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 ∧
    Rd.handlePost.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 ∧
    (∀ s t, (authGame S).kind t = 1 → ∀ A (Q : ∀ g : AuthPTag, g.dom.denote → Prop) Q_cap,
      GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
    (∀ s t, (authGame S).kind t = 1 → ∀ A (Q : ∀ g : AuthPTag, g.dom.denote → Prop) Q_cap,
      GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval Rd.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))) := by
  have hU0 := stepCostBudgetRAM_floor S b
  have hS0 := stepCostBudgetSplitRAM_decomp S b (b.q_ro + b.q_roRoot)
  dsimp only at hS0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (reSampC _ (canonAuthPrimC tightWidths (clampPhase1 (shcrKindInitC S b)))).queries _ _ ≤ _
    rw [canonPrimReSamp_queries_unit, queries_clampPhase1]
    exact (shcrKindInitC_queries_prim_le S b).trans_le (Nat.zero_le _)
  · change (reSampC _ (canonAuthPrimC tightWidths (shcrKindChDoneC S (FK S b)))).queries _ _ ≤ _
    rw [canonPrimReSamp_queries_unit]
    exact (shcrKindChDoneC_queries_prim_le S _).trans_le (Nat.zero_le _)
  · change (reSampC _ (canonAuthPrimC tightWidths (clampPhase3 (shcrKindResumeC S (FK S b))))).queries _ _ ≤ _
    rw [canonPrimReSamp_queries_unit, queries_clampPhase3]
    exact (shcrKindResumeC_queries_prim_le S _).trans (le_min (by omega) (by omega))
  · change (reSampC _ (canonAuthPrimC tightWidths (clampPhase3 (shcrKindFinishC S (FK S b))))).queries _ _ ≤ _
    rw [canonPrimReSamp_queries_unit, queries_clampPhase3]
    have hf := shcrKindFinishC_queries_prim_le S (FK S b)
    have hKon : (FK S b).K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
    have hm0 : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
    have hU := stepCostBudgetRAM_quad_lb S b
    have h1 : min b.q_on b.q_total ≤ min b.q_on b.q_total * (min b.q_on b.q_total + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [hKon] at hf
    exact hf.trans (le_min (by nlinarith) (by
      change min b.q_on b.q_total ≤ _
      omega))
  · change (reSampC _ (canonAuthPrimC tightWidths (shcrKindHandlePreC S (FK S b)))).queries _ _ ≤ _
    rw [canonPrimReSamp_queries_unit]
    exact (shcr_handle_queries_unit_le S b).1.trans (by
      dsimp only [pqCanonQKind, Matrix.cons_val_zero, authKindCounts]
      omega)
  · change (reSampC _ (canonAuthPrimC tightWidths (shcrKindHandlePostC S (FK S b)))).queries _ _ ≤ _
    rw [canonPrimReSamp_queries_unit]
    exact (shcr_handle_queries_unit_le S b).2.trans (by
      dsimp only [pqCanonQKind, Matrix.cons_val_zero, authKindCounts]
      omega)
  · exact fun s t hk A Q Q_cap =>
      prim_kind1_guarded hw0 (shcrKindHandlePreC S (FK S b)) _ _ _ _ _ _ _ _ _ _ _ _ rfl
        (shcr_ro_wrap_noQ S (FK S b) false) (shcr_ro_wrap_noQ S (FK S b) true) A Q Q_cap s t hk
  · exact fun s t hk A Q Q_cap =>
      prim_kind1_guarded hw0 (shcrKindHandlePostC S (FK S b)) _ _ _ _ _ _ _ _ _ _ _ _ rfl
        (shcr_ro_cert S (FK S b) false (N0 := 2 ^ 32) le_rfl).2.2.1
        (shcr_ro_cert S (FK S b) true (N0 := 2 ^ 32) le_rfl).2.2.1 A Q Q_cap s t hk

private theorem fin2_eq_zero_of_kind_zero {kk : Fin 2} {m : ℕ} (hk : m = kk.val) (hm : m = 0) :
    kk = 0 := by
  by_cases hkk : kk = 0
  · exact hkk
  · obtain rfl := fin2_eq_one_of_ne_zero hkk
    cases hk.symm.trans hm

section IrredShcrPack
attribute [local irreducible] shcrKindInitC shcrKindChDoneC shcrKindResumeC shcrKindFinishC
  shcrKindHandlePreC shcrKindHandlePostC pqBaseSampFn pqAuthEMF pqECNatAuthPrimG
  canonAuthSplitNums wireEval gsupp exactX compFitsW compQFit

set_option linter.style.haveILetI false in
private noncomputable def auShcrPack {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let F := canonAuthHeadlineFuels S b n
    Auth2StagePack S b hs (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b)))
      (shcrWire (authGame S)) (canonAuShcrNatRC2 S b hs.1.1 n F) F.shcrKsPre F.shcrKsPost
      (fun _ => True) := by
  have hw0 := hw0OfSide hs
  have hw64 := hs.1.1
  have hw192 := hs.1.2
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  let Rd := canonAuShcrR2 S b w hw0
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuShcrNatRC2 S b hw64 n F
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let Ans := pqPrimReSampAns w hw0
  let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
  let TR := arm2T 35 w (pqAuthEMF w) EC Rd rc F.shcrKsPre F.shcrKsPost
  let hb := pqCanonHB w (authNIO n)
  let hm := auShcrHm S b n
  let hGen := canonAuShcrG_redGenOK2HT S b hw64 hw192
  have hPh := shcrAH_phases_le (cap := authAnsCap) S b tightWidths hw64 hw0
  have hFinAll : GsuppFiniteAll (kiPrJ w hw0) Ans := auPrim_gsuppFinite hw0
  let hp1Of (rem : Fin 2 → ℕ) : ℕ :=
    auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1)
  let hp2Of (rem : Fin 2 → ℕ) : ℕ :=
    auShcrHp₂ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1)
  let updRem (rem : Fin 2 → ℕ) (kk : Fin 2) : Fin 2 → ℕ := Function.update rem kk (rem kk - 1)
  let hInv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → ShcrStTy.denote → Prop := fun _ rem snap s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (hp1Of rem) hm ShcrStTy snap s
  let hReach₁ : (Fin 2 → ℕ) → ShcrStTy.denote → Prop := fun rem s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      SatW w 0 (authN0 b (kStep b rem)) (stShp false n0N) s
  let hReach₂ : (Fin 2 → ℕ) → ShcrStTy.denote → Prop := fun rem s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      SatW w 0 (authN0 b (kStep b rem + 1)) (stShp false n0N) s
  let hInvD : Bool → RAMSnapshot numRegs → ShcrStTy.denote → Prop := fun _ snap s =>
    NatInvAt w sEnc hb (auShcrHpD S b hw0 n) hm ShcrStTy snap s
  let hInvP : (Fin 2 → ℕ) → AuthQuery S → RAMSnapshot numRegs → ShcrPauseTy.denote →
      ShcrStTy.denote → Prop := fun rem _ snap pv s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (hp1Of rem) hm (.prod ShcrPauseTy ShcrStTy) snap (pv, s)
  let hReachP : (Fin 2 → ℕ) → ShcrPauseTy.denote → ShcrStTy.denote → Prop := fun rem pv s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧ 1 ≤ authKindCounts b 0 ∧
      SatW w 0 (authN0 b (kStep b rem)) (pauseShp false) pv ∧
      SatW w 0 (authN0 b (kStep b rem)) (stShp false n0N) s
  let hInv₂ : Bytes × Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → ShcrStTy.denote → Prop :=
    fun _ _ rem snap s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (hp2Of rem) hm ShcrStTy snap s
  have hLayout : ∀ {Γ τ} (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ τ),
      compReq (pqAuthEMF w) (pqECNatAuthPrim w hw0 authAnsCap) cm ≤ 2000000 →
      LayoutOK (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC cm) :=
    fun cm hle => pqCanonLayoutOK ((compReq_auCapG_eq w hw0 authAnsCap authAnsCap cm).trans_le hle)
  have hTS : F.shcrTSI ≤ pqCanonTSMax (authNIO n) ∧ F.shcrTSC ≤ pqCanonTSMax (authNIO n) ∧
      F.shcrTSR ≤ pqCanonTSMax (authNIO n) ∧ F.shcrTSF ≤ pqCanonTSMax (authNIO n) := by
    dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax]
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hCD_at : ∀ (B : ℕ) (_ : Sp ≤ B) (dec : List Bool → Bytes)
      (_ : ∀ c : Bytes, c.length ≤ 1568 → dec (BitCodec.encode c) = c)
      (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : ShcrStTy.denote) (c₀ : Bool),
      hInv₁ k rem snap s → hReach₁ rem s → (∀ a ∈ snap.touched, a < B) →
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc Ans TR.chDoneP TR.tCD snap
        ((shcrWire (authGame S)).cAOut.encode c₀) Rd.chDone (.cons s (.cons c₀ .nil)) id
        (fun p chV => dec p.1 = chV ∧ hInvD c₀ p.2 s) ∧
      (∀ {outB c}, some (outB, c) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none TR.chDoneP TR.tCD snap
          ((shcrWire (authGame S)).cAOut.encode c₀)) → ∀ a ∈ c.touched, a < B) :=
    fun B hSpB dec hOut _ rem snap s c₀ ⟨_, _, hN⟩ ⟨_, _, hS⟩ hTch => by
      have hall := shcr_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hS
      have hΔ : hp1Of rem + (F.shcrTDC + (35 * Rd.chDone.cost + F.shcrXC)) ≤ auShcrHpD S b hw0 n := by
        dsimp only [hp1Of, auShcrHpD, auShcrHp₁, Rd, F, canonAuthHeadlineFuels, canonAuthNatFuels]
        have h0 := Nat.mul_le_mul_right (auShcrDelta S b n 0) (Nat.sub_le (authKindCounts b 0) (rem 0))
        have h1 := Nat.mul_le_mul_right (auShcrDelta S b n 1) (Nat.sub_le (authKindCounts b 1) (rem 1))
        clear * - h0 h1
        omega
      have hcLen : ((shcrWire (authGame S)).cAOut.encode c₀).length ≤ authNIO n + 1 := by
        change (BitCodec.encode c₀).length ≤ _
        cases c₀
        all_goals simp [BitCodec.encode]
      exact natCD_phaseOKG_and_touched_at (B := B) hw0 RAMMacros.none sEnc Ans (pqAuthEMF w) EC
        (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.chDone)
        (hp1Of rem) (auShcrHpD S b hw0 n) hm F.shcrXC (35 * Rd.chDone.cost + F.shcrXC) F.shcrTDC F.shcrTSC
        TR.tCD ((pqCanonHm_add_ts_le S b hTS.2.1).trans hSpB) boolLay (layW_bool w) (by decide)
        (pbSer w 1568 []) (pbSer_t w 1568 []) Rd.chDone
        (hGen.chDone (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.chDone)) le_rfl dec
        (fun ch => ch.length ≤ 1568) hall.2.1 (pqCanonHm_auth_natWidthAt hs hTS.2.1)
        (hLayout Rd.chDone hPh.2.2.1.2) hΔ
        ((Nat.le_add_right _ _).trans (auShcr_hp_le_hm hs (Nat.zero_le _) (Nat.zero_le _)).2.1)
        (fun ch hch => by
          have hpb := pbSer_time_le w 1568 ch
          rw [bytes_encode_length] at hpb
          dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels]
          omega)
        (fun ch hch => by
          rw [pbSer_bits]
          exact hOut ch hch)
        snap hTch hN _ (au2Stage_inOK hs hcLen) (bool_layEnc c₀).symm (bool_layOK c₀) trivial
        (bool_ndesSlopeTD_le hw192) (Nat.add_le_add_left hall.2.2.2.2 _) le_rfl hall.1
  have hFin_at : ∀ (B : ℕ) (_ : Sp ≤ B) (dec : List Bool → Bytes)
      (_ : ∀ o : Bytes, o.length ≤ 116508 → dec (BitCodec.encode o) = o)
      (hp_cur : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : ShcrStTy.denote) (c₀ : Bool)
      (y : Bytes × Bytes),
      NatInvAt w sEnc hb hp_cur hm ShcrStTy snap s →
      hReach₂ rem s → ((shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      hp_cur + (F.shcrTDF + (35 * Rd.finish.cost + F.shcrXF)) ≤ hm →
      (∀ a ∈ snap.touched, a < B) →
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc Ans TR.finishP TR.tFin snap
        ((shcrWire (authGame S)).cAOut.encode c₀ ++ (shcrWire (authGame S)).cIn₂.encode y)
        Rd.finish (.cons s (.cons c₀ (.cons y .nil))) id (fun p o => dec p.1 = o) ∧
      (∀ {outB c}, some (outB, c) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none TR.finishP TR.tFin snap
          ((shcrWire (authGame S)).cAOut.encode c₀ ++ (shcrWire (authGame S)).cIn₂.encode y)) →
        ∀ a ∈ c.touched, a < B) :=
    fun B hSpB dec hOut hp_cur rem snap s c₀ y hN ⟨_, _, hS⟩ hy hΔ hTch => by
      have hall := shcr_fin_all hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s c₀ y hS hy
      have hbsLen : ((shcrWire (authGame S)).cAOut.encode c₀ ++ (shcrWire (authGame S)).cIn₂.encode y).length ≤
          authNIO n + 1 := by
        rw [List.length_append]
        have hc1 : ((shcrWire (authGame S)).cAOut.encode c₀).length = 1 := by
          cases c₀
          all_goals rfl
        omega
      exact natFin2_phaseOKG_and_touched_at (B := B) hw0 RAMMacros.none sEnc Ans (pqAuthEMF w) EC
        (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.finish)
        hp_cur hm F.shcrXF (35 * Rd.finish.cost + F.shcrXF) F.shcrTDF F.shcrTSF
        TR.tFin ((pqCanonHm_add_ts_le S b hTS.2.2.2).trans hSpB) (fin2PairLay (pbPairLay 32 1568))
        (layW_fin2Pair (layW_pbPair (by omega) 32 1568)) (by decide)
        (pbSer w 1568 []) (pbSer_t w 1568 []) Rd.finish
        (hGen.finish (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.finish)) le_rfl dec
        (fun o => o.length ≤ 116508) hall.2.1 (pqCanonHm_auth_natWidthAt hs hTS.2.2.2)
        (hLayout Rd.finish hPh.2.2.2.2.2.2) (by decide) hΔ
        (fun o ho => by
          have hpb := pbSer_time_le w 1568 o
          rw [bytes_encode_length] at hpb
          dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels]
          omega)
        (fun o ho => by
          rw [pbSer_bits]
          exact hOut o ho)
        snap hTch hN _ (au2Stage_inOK hs hbsLen)
        (by
          rw [fin2Pair_layEnc, pbPair_layEnc]
          rfl)
        (fin2Pair_layOK _ (pbPair_layOK _ _ _)) ⟨trivial, (shcr_pbPair_fits hs 32 1568 hy).1⟩
        (lay_ndesSlopeTD_le _ (by decide) (by decide) hw192 hbsLen)
        (Nat.add_le_add_left hall.2.2.2.2 _) le_rfl hall.1
  have hFinPair : ∀ (hp_cur : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : ShcrStTy.denote) (c₀ : Bool) (y : Bytes × Bytes),
      NatInvAt w sEnc hb hp_cur hm ShcrStTy snap s →
      hReach₂ rem s → ((shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      hp_cur + (F.shcrTDF + (35 * Rd.finish.cost + F.shcrXF)) ≤ hm →
      let bs := (shcrWire (authGame S)).cAOut.encode c₀ ++ (shcrWire (authGame S)).cIn₂.encode y
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc Ans TR.finishP TR.tFin snap bs
        Rd.finish (.cons s (.cons c₀ (.cons y .nil))) id
        (fun p o => (shcrWire (authGame S)).cOut.decodeOut p.1 = o) ∧
      (∀ (_ : ∀ a ∈ snap.touched, a < Sp) {outB c}, some (outB, c) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none TR.finishP TR.tFin snap bs) →
        (∀ a ∈ c.touched, a < Sp) ∧ ∃ o tail, (shcrWire (authGame S)).cOut.decode outB = some (o, tail)) :=
    fun hp_cur rem snap s c₀ y hN hR hy hΔ =>
      ⟨(hFin_at (max Sp (snap.touched.sup id + 1)) (Nat.le_max_left _ _)
          (shcrWire (authGame S)).cOut.decodeOut
          (fun o _ => nativeWire_decodeOut_encode lawful_bytes [] o)
          hp_cur rem snap s c₀ y hN hR hy hΔ (snap_touched_lt_max Sp snap)).1,
       fun hT {outB _} =>
        let hS := hFin_at Sp le_rfl (sentinelDecBytes 116508)
          (fun o _ => sentinelDecBytes_encode 116508 o) hp_cur rem snap s c₀ y hN hR hy hΔ hT
        and_imp_intro hS.2 (phaseOKG_out_elim_imp hS.1 fun v =>
          imp_comp (fun hlen hrel => sentinelDecBytes_decode_some hrel hlen)
            ((shcr_fin_all hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s c₀ y hR.2.2 hy).2.1 v))⟩
  have hRespPser : ∀ (kk : Fin 2) (t : AuthQuery S) (k' : ℕ) (r : (authCodec S).R.denote),
      (authGame S).kind t = kk.val →
      (if (authGame S).kind t = 0 then SatW w 0 (authN0 b k') respOnOutW r
        else SatW w 0 (authN0 b k') respOffOutW r) →
      NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        (if kk = 0 then 36000000 else 2720) := fun kk t _ r hk hr => by
    by_cases hkk : kk = 0
    · subst hkk
      simp only [↓reduceIte, hk] at hr ⊢
      exact respOnOutW_noDh_and_len t hr
    · obtain rfl := fin2_eq_one_of_ne_zero hkk
      simp only [hkk, ↓reduceIte, hk] at hr ⊢
      exact respOffOutW_noDh_and_len t hr
  have hRespTime : ∀ (kk : Fin 2) (t : AuthQuery S) (r : (authCodec S).R.denote),
      NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        (if kk = 0 then 36000000 else 2720) →
      30 + (authRSer w [true]).time r ≤ (if kk = 0 then F.shcrTSP else auShcrKind1TS) ∧
      5 + (authRSer w []).time r + 5 ≤ (if kk = 0 then F.shcrTSO else auShcrKind1TS) :=
    fun kk t r hr => by
      have h1 := authRSer_pre_tS_le w t hr.1 hr.2
      have h2 := authRSer_tS_le w t hr.1 hr.2
      by_cases hkk : kk = 0
      · simp only [hkk, ↓reduceIte, F, canonAuthHeadlineFuels, canonAuthNatFuels] at h1 h2 ⊢
        exact ⟨by omega, by omega⟩
      · simp only [hkk, ↓reduceIte, auShcrKind1TS] at h1 h2 ⊢
        exact ⟨by omega, by omega⟩
  have hqb := shcr_qBounds S b hw0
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
        ⟨h0, h1, sat_rshp_mono_noM (stShp_props false).2.1 (authN0_mono_succ b (kStep b rem)) hS⟩
      qInit := hqb.1
      qCD := hqb.2.1
      qRes := hqb.2.2.1
      qFin := hqb.2.2.2.1
      qPre0 := hqb.2.2.2.2.1
      qPost0 := hqb.2.2.2.2.2.1
      qPre1 := fun s t hk => hqb.2.2.2.2.2.2.1 s t hk _ _ _
      qPost1 := fun s t hk => hqb.2.2.2.2.2.2.2 s t hk _ _ _
      totalQ := ((totalQueries_reSampR2 _ _ _ _ _).trans ((canonAuthPrimR2_totalQueries tightWidths
        (fun t => by
          rcases t with t | t
          · cases t
            all_goals rfl
          · cases t
            all_goals rfl) _ _).trans
        (totalQueries_clampIn2 _ _ _ _))).trans_le
        (shcrAuth1KeyKindProgH_q_prim S b)
      dslInit := fun x₁ hx₁ => by
        have hall := (shcr_init_all hs x₁ hx₁).1
        have h0 : kStep b (authKindCounts b) = 0 := by simp [kStep]
        exact ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun h => ⟨le_rfl, le_rfl, h0.symm ▸ h⟩) (hall.2.1 v)⟩
      dslCD := fun rem s c₀ ⟨_, _, hS⟩ =>
        let hall := shcr_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hS
        ⟨hall.2.2.1, hall.2.2.2.1⟩
      dslPre := fun rem s t kk hk hrem hq ⟨hr0, hr1, hS⟩ => by
        have hall := (shcr_step_dom_short hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s t hq hS).2
        obtain ⟨hr0', hr1', hks', hU0, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        refine ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun hv' => ?_) (hall.2.1 v)⟩
        rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
        · exact ⟨hr0', hr1', hks'.symm ▸ hv'.2⟩
        · exact ⟨hr0', hr1', (hU0 (fin2_eq_zero_of_kind_zero hk hv'.1)).1,
            hks'.symm ▸ hv'.2.2.1, hks'.symm ▸ hv'.2.2.2⟩
      dslRes := fun rem pv s ⟨hr0, hr1, hm1, hPv, hS⟩ y hy =>
        let hall := (shcr_res_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) hm1 pv s y hS hPv hy).1
        ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun h => ⟨hr0, hr1, h.2⟩) (hall.2.1 v)⟩
      dslPost := fun rem s t kk _ hrem hq ⟨hr0, hr1, hS⟩ => by
        have hall := (shcr_step_dom_short hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s t hq hS).1
        obtain ⟨hr0', hr1', hks', _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        exact ⟨hall.2.2.1, hall.2.2.2.1,
          fun v => imp_comp (fun h => ⟨hr0', hr1', (congrArg (· + 1) hks').symm ▸ h.2⟩) (hall.2.1 v)⟩
      dslFin := fun rem s c₀ ⟨_, _, hS⟩ y hy =>
        let hall := shcr_fin_all hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s c₀ y hS hy
        ⟨hall.2.2.1, hall.2.2.2.1⟩
      ramInit := fun x₁ hx₁ => by
        have hall := (shcr_init_all hs x₁ hx₁).1
        have hHp00 : auShcrHp₁ S b hw0 n 0 0 = auShcrHpInit S b hw0 n := by simp [auShcrHp₁]
        have hHp0 : hp1Of (authKindCounts b) = auShcrHpInit S b hw0 n := by
          dsimp only [hp1Of]
          rw [Nat.sub_self, Nat.sub_self]
          exact hHp00
        have hinit := natInit_phaseOKG_and_touched_at (B := Sp) hw0 RAMMacros.none sEnc Ans (pqAuthEMF w) EC
          (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.init)
          (auShcrHpInit S b hw0 n) hm F.shcrXI (35 * Rd.init.cost + F.shcrXI) F.shcrTDI F.shcrTSI
          TR.tInit (pqCanonHm_add_ts_le S b hTS.1)
          (pbPairLay 1568 3168) (layW_pbPair (by omega) 1568 3168) (by decide)
          (unitSer w []) (unitSer_t w []) Rd.init (hGen.init (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.init))
          le_rfl (shcrWire (authGame S)).cAIn.decodeOut (pqCanonHm_auth_natWidthAt hs hTS.1)
          (hLayout Rd.init hPh.1.2)
          (by
            dsimp only [auShcrHpInit, Rd, F, canonAuthHeadlineFuels, canonAuthNatFuels]
            exact le_rfl)
          (hHp00 ▸ (auShcr_hp_le_hm hs (Nat.zero_le _) (Nat.zero_le _)).1)
          ((shcrWire (authGame S)).cIn₁.encode x₁) (au2Stage_inOK hs (hx₁.trans (Nat.le_succ _)))
          (pbPair_layEnc 1568 3168 x₁).symm (pbPair_layOK 1568 3168 x₁) (shcr_pbPair_fits hs 1568 3168 hx₁).1
          (lay_ndesSlopeTD_le _ (by decide) (by decide) hw192 (hx₁.trans (Nat.le_succ _)))
          (unitSer_tS_le w) (fun () => rfl) (Nat.add_le_add_left hall.2.2.2.2 _) le_rfl hall.1
        exact ⟨phaseOKG_rel_mono (fun _ _ h => ⟨h.1, le_rfl, le_rfl, hHp0.symm ▸ h.2⟩) hinit.1, hinit.2⟩
      ramCD := fun k rem snap s c₀ hI hR =>
        ⟨(hCD_at (max Sp (snap.touched.sup id + 1)) (Nat.le_max_left _ _)
            (shcrWire (authGame S)).cCh.decodeOut (fun c _ => nativeWire_decodeOut_encode lawful_bytes [] c)
            k rem snap s c₀ hI hR (snap_touched_lt_max Sp snap)).1,
         fun hT {outB c} =>
          let hS := hCD_at Sp le_rfl (sentinelDecBytes 1568) (fun c _ => sentinelDecBytes_encode 1568 c)
            k rem snap s c₀ hI hR hT
          and_imp_intro hS.2 (phaseOKG_out_elim_imp hS.1 fun v =>
            imp_comp (fun hlen hrel =>
              let ⟨chV, tail, hd⟩ := sentinelDecBytes_decode_some hrel.1 hlen
              ⟨chV, tail, hd, trivial⟩)
              ((shcr_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hR.2.2).2.1 v))⟩
      ramDone := fun c₀ snap s rem hI hR y hy =>
        hFinPair (auShcrHpD S b hw0 n) rem snap s c₀ y hI hR hy
          (auShcr_hp_le_hm hs (Nat.zero_le _) (Nat.zero_le _)).2.1
      ramPre := fun k rem snap s t kk hk hrem hq ⟨hr0, hr1, hN⟩ ⟨_, _, hS⟩ => by
        obtain ⟨hr0', hr1', _, hU0, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        have hall := (shcr_step_dom_short hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s t hq hS).2
        let tB := auShcrKindTB S b n Rd.handlePre.cost kk
        let tS := if kk = 0 then F.shcrTSP else auShcrKind1TS
        obtain ⟨hts, hFuel, hΔ, _⟩ := auShcr_stepSched hw0 rem kk hrem hr0 hr1 t hk Rd.handlePre.cost 15 le_rfl
        have hCW := (shcr_step_cost_work hs s t kk hk (fun h0 => (hU0 h0).1) hall.2.2.2.2).1
        exact mkRamPrePair hs Rd (shcrWire (authGame S)).cCh (fun _ => True) Sp
          (hp1Of rem) (hp1Of (updRem rem kk)) hm F.shcrXP tB F.shcrTDP tS F.shcrTSP
          (stepFuel w TR.tPre TR.tPreK (authGame S) t)
          (pqCanonHm_add_ts_le S b hts) (pqCanonHm_auth_natWidthAt hs hts)
          (hLayout Rd.handlePre hPh.2.1.2)
          (pbSer w 1568 [true]) (pbSer_t w 1568 [true]) (sentinelDecBytes 116508)
          (hGen.handlePreAt (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.handlePre)) t s snap hq hN hΔ
          (auShcr_hp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).1
          (Sum.elim (fun r => NoDhSecretsAuth r ∧
              (BitCodec.encode ((authCodec S).rdec t r)).length ≤ (if kk = 0 then 36000000 else 2720))
            (fun ch => kk = 0 ∧ ch.length ≤ 116508))
          (fun r s' => imp_comp (fun h => hRespPser kk t _ r hk h.1) (hall.2.1 (.inl (r, s'))))
          (fun ch pv s' => imp_comp (fun hv' => ⟨fin2_eq_zero_of_kind_zero hk hv'.1, hv'.2.1⟩)
            (hall.2.1 (.inr (ch, pv, s'))))
          (fun _ hr => hr.1) (fun r hr => (hRespTime kk t r hr).1)
          (fun ch ⟨h0, hlen⟩ => by
            have hpb := pbSer_time_pre_le w 1568 ch
            rw [bytes_encode_length] at hpb
            dsimp only [tS]
            rw [h0]
            simp only [↓reduceIte, F, canonAuthHeadlineFuels, canonAuthNatFuels]
            omega)
          (fun ch _ => by
            rw [pbSer_bits]
            exact nativeWire_decodeOut_encode lawful_bytes [] ch)
          (fun ch _ => by
            rw [pbSer_bits]
            exact sentinelDecBytes_encode 116508 ch)
          (fun ch chB hp hch =>
            let ⟨v, tl, hd⟩ := sentinelDecBytes_decode_some hch hp.2
            ⟨v, tl, hd, trivial⟩)
          ((authQ_ndesSlopeTD_le t hq).trans (by
            dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels]
            omega))
          hCW hFuel hall.1 (hInv₁ k (updRem rem kk)) (hInvP (updRem rem kk) t)
          (fun _ _ h => ⟨hr0', hr1', h⟩) (fun _ _ _ h => ⟨hr0', hr1', h⟩)
      ramRes := fun rem t snap pv s ⟨hr0, hr1, hN⟩ ⟨_, _, hm1, hPv, hS⟩ y hy => by
        have hall := (shcr_res_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) hm1 pv s y hS hPv hy).1
        exact mkRamResPair hs Rd.resume (shcrWire (authGame S)).cIn₂ Sp
          (hp1Of rem) (hp2Of rem) hm F.shcrXR F.shcrTDR F.shcrTSR TR.tRes
          (pqCanonHm_add_ts_le S b hTS.2.2.1) (pqCanonHm_auth_natWidthAt hs hTS.2.2.1)
          (hLayout Rd.resume hPh.2.2.2.1.2)
          (pbPairLay 32 1568) (layW_pbPair (by omega) 32 1568) (by decide)
          (hGen.resume (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.resume)) t pv s y snap hy hN
          (by
            dsimp only [hp2Of, auShcrHp₂, Rd, F, canonAuthHeadlineFuels, canonAuthNatFuels]
            exact le_rfl)
          ((Nat.le_add_right _ _).trans (auShcr_hp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2.2)
          (fun v => imp_comp (fun h => respOnOutW_noDh_and_len t h.1) (hall.2.1 v))
          (fun r hr => (authRSer_tS_le w t hr.1 hr.2).trans (by
            dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels]
            omega))
          (pbPair_layEnc 32 1568 y).symm (pbPair_layOK 32 1568 y) (shcr_pbPair_fits hs 32 1568 hy).1
          (lay_ndesSlopeTD_le _ (by decide) (by decide) hw192 (hy.trans (Nat.le_succ _)))
          hall.2.2.2.2 le_rfl hall.1 (hInv₂ y b.q_total rem) (fun _ _ h => ⟨hr0, hr1, h⟩)
      ramPostFin := fun y k rem snap s ⟨_, _, hN⟩ hR hy c₀ =>
        hFinPair (hp2Of rem) rem snap s c₀ y hN hR hy
          (auShcr_hp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2.2
      ramPost := fun y k rem snap s t kk hk hrem hq ⟨hr0, hr1, hN⟩ ⟨_, _, hS⟩ _ => by
        obtain ⟨hr0', hr1', _, hU0, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        have hall := (shcr_step_dom_short hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s t hq hS).1
        let tB := auShcrKindTB S b n Rd.handlePost.cost kk
        let tS := if kk = 0 then F.shcrTSO else auShcrKind1TS
        obtain ⟨hts, hFuel, _, hΔ⟩ := auShcr_stepSched hw0 rem kk hrem hr0 hr1 t hk Rd.handlePost.cost 7 (by decide)
        have hCW := (shcr_step_cost_work hs s t kk hk (fun h0 => (hU0 h0).1) hall.2.2.2.2).2
        exact mkRamPostPair hs Rd.handlePost Sp
          (hp2Of rem) (hp2Of (updRem rem kk)) hm F.shcrXO tB F.shcrTDO tS F.shcrTSO
          (stepFuel w TR.tPost TR.tPostK (authGame S) t)
          (pqCanonHm_add_ts_le S b hts) (pqCanonHm_auth_natWidthAt hs hts)
          (hLayout Rd.handlePost hPh.2.2.2.2.1.2)
          (hGen.handlePostAt (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.handlePost)) t s snap hq hN hΔ
          ((Nat.le_add_right _ _).trans (auShcr_hp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2.2)
          (fun r => NoDhSecretsAuth r ∧
            (BitCodec.encode ((authCodec S).rdec t r)).length ≤ (if kk = 0 then 36000000 else 2720))
          (fun v => imp_comp (fun h => hRespPser kk t _ v.1 hk h.1) (hall.2.1 v))
          (fun _ hr => hr.1) (fun r hr => (hRespTime kk t r hr).2)
          ((authQ_ndesSlopeTD_le t hq).trans (by
            dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels]
            omega))
          hCW hFuel hall.1 (hInv₂ y k (updRem rem kk)) (fun _ _ h => ⟨hr0', hr1', h⟩) }

private noncomputable def auShcrHonestPack {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Auth2StageHonestPack S b hs (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b)))
      (shcrWire (authGame S)) (fun _ => True) ShcrIn₁Honest ShcrIn₂Honest := by
  have hStW : RShp.le ShcrStTy (stShp true n0N) (stShp false n0N) = true := by krfl
  exact
    { HSt := fun rem s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
        SatW w 0 (authN0 b (kStep b rem)) (stShp true n0N) s
      HSt₂ := fun rem s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
        SatW w 0 (authN0 b (kStep b rem + 1)) (stShp true n0N) s
      HPause := fun rem _ t pv s =>
        rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧ 1 ≤ authKindCounts b 0 ∧
        ∃ M ≤ 116508,
          ((∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
           (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M)) ∧
          SatW w M (authN0 b (kStep b rem)) (pauseShp true) pv ∧
          SatW w 0 (authN0 b (kStep b rem)) (stShp true n0N) s
      hIn₁_fit := fun x₁ hx₁ => (shcrIn₁_fit (authGame S) n x₁ hx₁).trans (Nat.le_max_left _ _)
      hIn₂_fit := fun c y _ hy => (shcrIn₂_fit (authGame S) n c y hy).trans (Nat.le_max_left _ _)
      hInit := fun x₁ hx₁ v =>
        have h0 : kStep b (authKindCounts b) = 0 := by simp [kStep]
        imp_comp (fun h => ⟨le_rfl, le_rfl, h0.symm ▸ h⟩)
          ((shcr_init_all hs x₁ ((shcrIn₁_fit (authGame S) n x₁ hx₁).trans (Nat.le_max_left _ _))).2 hx₁ v)
      hPre := fun rem s t kk hk hrem ⟨hr0, hr1, hS⟩ hq v =>
        let ⟨hr0', hr1', hks', hU0, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        imp_comp (fun hv' => by
          rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
          · exact ⟨hv'.1, hr0', hr1', hks'.symm ▸ hv'.2⟩
          · obtain ⟨M, hM, hTag, hPv, hSt⟩ := hv'
            have hk0 : (authGame S).kind t = 0 := by
              rcases hTag with ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨_, _, _, _, _, rfl, _, _⟩
              all_goals rfl
            exact ⟨trivial, hr0', hr1', (hU0 (fin2_eq_zero_of_kind_zero hk hk0)).1, M, hM, hTag,
              hks'.symm ▸ hPv, hks'.symm ▸ hSt⟩)
          ((shcr_step_honest hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s t hq hS).2 v)
      hRes := fun rem c t pv s _ ⟨hr0, hr1, hm1, M, hM, hTag, hPv, hS⟩ y hy v =>
        imp_comp (fun ⟨hR, hSt⟩ => ⟨hR, hr0, hr1, hSt⟩)
          ((shcr_res_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) hm1 pv s y (sat_rshp_le hStW hS)
            (sat_pauseH_to_W hM hPv) ((shcrIn₂_fit (authGame S) n c y hy).trans (Nat.le_max_left _ _))).2
            (show M ≤ 2 ^ 17 by
              clear * - hM
              omega) hTag hS hPv v)
      hPost := fun rem s t kk _ hrem ⟨hr0, hr1, hS⟩ hq v =>
        let ⟨hr0', hr1', hks', _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        imp_comp (fun hv' => ⟨hv'.1, hr0', hr1', (congrArg (· + 1) hks').symm ▸ hv'.2⟩)
          ((shcr_step_honest hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s t hq hS).1 v) }

end IrredShcrPack

/-- **Closed `AuthShcrCH S`** (`0` open hypotheses): `chain_halts` + `honestResp` for `Auth.shcr`. -/
theorem authShcrCH_closed (S : Setup) : AuthShcrCH S where
  ok b w n hs := by
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n]
    exact (auShcrPack hs).chainHonest (auShcrHonestPack hs)

/-- **Closed `AuthShcrQC S`** (`0` open hypotheses): `primQueryBudget S b` query cap for `Auth.shcr`. -/
theorem authShcrQC_closed (S : Setup) : AuthShcrQC S where
  ok b w n hs := by
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n]
    exact (auShcrPack hs).queryCap (advOK := AuthAdvOK S b)

/-- **Closed `KernelSim2Q` for `Auth.shcr`** at `AuthDomShort (2 ^ 17)^3` (`0` open hypotheses). -/
theorem authShcr_kernelSim2Q_closed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (hw0 : 0 < w)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    {R : AuthReds} (hR : R.shcr = (canonAuthHeadlineReds S b w n).shcr) :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
        (shcrWire (authGame S)) R.shcr w b.q_total A.1.run (pk, sk) := by
  intro pk sk hkp P hP
  rw [hR, canonAuthHeadlineReds_of_ge64 S b hs.1.1 n]
  exact (auShcrPack hs).kernelSim2Q (YOK := shcrYOK P)
    (fun y ⟨pk0, r0, henc⟩ =>
      have hl := hP.kemEncaps_len pk0 r0 y.1 y.2 henc
      (shcrIn₂_fit (authGame S) n pk0 y ⟨hl.1, hl.2⟩).trans (Nat.le_max_left _ _))
    ((shcrIn₁_fit (authGame S) n (pk, sk) hkp).trans (Nat.le_max_left _ _))
    hFit (authAdv_isGameKindB_bounds A)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim
