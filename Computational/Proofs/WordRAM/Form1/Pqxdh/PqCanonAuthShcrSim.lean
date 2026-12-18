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
import Computational.Proofs.WordRAM.Compile.CompFitsVal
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
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Native.DesSlope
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

open Classical
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits RAMMacros RAMSnapshot ramRunPhase
  stepFuel)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  PreKeyBundleInput PreKeyMsg Primitives QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted (B authRT authRdec pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts authPrimIfacePrimQueryWeight authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame shcrWire)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext RS bindV buPqspkB caseOptV eCaseOpt
  initRecTy letV pauseTy pdBu preCheckC preCheckHC recvQTy recvRecTy sendQTy shcrGenSpkB
  shcrGenSpkB_queries shcrInit1KeyC shcrStTy tryPauseC tryPauseC_queries v)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename compRename_queries embedCtx
  embedTy mapComp mapComp_queries_le mapExpr projVal tlAuthPrim tlAuthPrim_primW)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
  (shcrAuth1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aRootKdfAtomicE authBaseShadowStTy authQueryAtomicTy authRecvQAtomicTy
  authRespAtomicTy authSendQAtomicTy baseRoCacheE baseRootRoCacheE baseSetRoCacheE
  baseSetRootRoCacheE corruptKB dispatchAuthQ genOpkKB initPrin1KeyKB registerKB roBaseShadowArmC
  roBothAvlTy roRootBaseShadowArmC roRootShadowStepC roShadowStepC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow0
  liftAuthPrim1 shcrAcceptKB shcrAuth1KeyKindProgH shcrBaseArmC shcrKindChDoneC shcrKindFinishC
  shcrKindHandlePostC shcrKindHandlePreC shcrKindInitC shcrKindResumeC shcrResumeKC shcrSendKC
  syncShcrShadowRespC)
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
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs OptTag)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (wireEval_renameM)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit)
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
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PBT canonAuthPrimC canonAuthPrimR2
  canonAuthPrimR2_totalQueries pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrAH_max32768)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage (Auth2StageHonestPack
  Auth2StagePack CapPat and_imp_intro au2Stage_inOK auPrim_gsuppFinite authN0 authN0_ge32
  authN0_mono_succ authN0_succ auth_ctx auth_q_fit capsOk_of_patEq cert_prim_dom1 cert_prim_dom2
  cert_prim_hon1 cert_prim_hon2 cert_prim_short compOkAt_post_mono compOkAt_syncRoBoth
  compOkAt_wrapInl compReq_auCapG_eq dispatchAuthQ_prePost_domShort fin2_eq_one_of_ne_zero
  gsupp_bind_ret_inl gsupp_dispatchAuthQ_prePost gsupp_pure_imp hw0OfSide imp_comp kStep
  kStep_le_two_q kStep_upd mkRamPostPair mkRamPrePair mkRamResPair phaseOKG_out_elim_imp
  prim_kind1_guarded prim_reSamp_dom_short sat_rshp_le sat_rshp_mono_noM sat_rshp_step
  tagsSmall_of_smallB valFitsW_of_sat_rshp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (CompOkAt SyncInTy authPTagInRangeB
  authStShpH authStShpW auth_lits_corrupt auth_lits_genOpk auth_lits_initPrin auth_lits_register
  b1568 b29 b3168 b32 bC baseShH baseShNextH baseShNextW baseShW bits_K_cap_le_three_q_succ
  bits_le_div16_add_7 cK canonAuthPrimC_costAtS_le_add_queries canonAuthPrimC_dispatchAuthQ
  capsOk_of_rawEq checkHon1 checkHon2 checkShort checkWp1 checkWp2 compLitsLeB compNatLitsOk_of_leB
  compOkAt_bind compOkAt_caseOpt compOkAt_compRename_eq compOkAt_liftAuthPrim1_raw compOkAt_mono
  compOkAt_of_certI compOkAt_of_certI_ex compOkAt_of_checkShort compOkAt_of_checkWp1 compOkAt_ret
  compQFit_compRename_eq compQFit_of_noQueriesB compQPred compRename_eq_renameM
  dispatchAuthQ_v1_costAtS_kind1_congr eval_corrupt_dom eval_corrupt_hon eval_genOpk_dom
  eval_genOpk_hon eval_genOpk_short eval_initPrin_dom eval_initPrin_hon eval_initPrin_short
  eval_register_dom eval_register_hon eval_register_short exprNatLitsOk_of_leB
  gsupp_canonAuthPrimC_reSamp_honest n0N nNext nonCanonOverhead o1 o1p prinShpH prinShpW r1
  rawPrimLift1 recvSh3 recvShH recvShShortH recvShW renHead respOffOutW respOffOutW_noDh_and_len
  respOnOutW respOnOutW_noDh_and_len roBothAvlShpW sendShH sendShW sentinelDecBytes
  sentinelDecBytes_decode_some sentinelDecBytes_encode sidShp snap_touched_lt_max syncBodyC tsSync
  wpOk wpOk_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk compLoopCaps
  evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (BaseShp FuelTag LinB NatB REnv
  RShp WorkP ioCapR_ok pbDom pqBaseAbs pqLevPred sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk RegimeCtx TagsSmall)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk AuthPTagDomQ
  AuthPTagDomSmall HonestPrimAnsR RespFitR authAdv_isGameKindB_bounds authQueryBaseShpH
  authQueryBaseShpH_sat authQueryOffShpC authQueryOffShpC_sat authQueryOnShp3 authQueryOnShp3_sat
  authQueryRecvShpH_sat authQueryRecvShortKemShpH_sat authQuerySendShpH_sat bMaxM bundleShp
  canonPrimReSamp_queries_unit linOfM pqPrimHonestSiteD pqPrimHooksDom pqPrimHooksDom_sound_plus
  pqPrimHooksHonest pqPrimHooksHonest_sound pqPrimHooksShort pqPrimHooksShort_sound pqPrimRawAns
  pqPrimRawSiteDPlus pqPrimReSampAns pqPrimShortRawAns pqPrimShortReSampAns preKeyMsgShp3
  respBaseOutH respBaseOutH_to_respFitR respRecvOutH respRecvOutH_to_respFitR respRecvShortKemOutH
  respRecvShortKemOutH_to_respFitR respSendOutH respSendOutH_to_respFitR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampIn2 clampPhase1
  clampPhase3 queries_clampPhase1 queries_clampPhase3 redOps2B_pqAuthMFOpB_clampIn2 renClamp1
  renClamp3 totalQueries_clampIn2)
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
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG
  pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (pqEMF_opX_pbytesTakeK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AuthAdvOK ShcrIn₁Honest
  ShcrIn₂Honest UnboundedAuthSide authNIO)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le authRSer_pre_tS_le
  authRSer_tS_le layW_bool layW_fin2Pair layW_pbPair unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth boolLay bool_layEnc
  bool_layOK fin2PairLay fin2Pair_layEnc fin2Pair_layOK flatSer_time_bits_le
  nativeWire_decodeOut_encode pbPairLay pbPair_layEnc pbPair_layOK pbSer pbSer_bits pbSer_time_le
  regLen_ge13 unitSer)

/-! ## §1. `Shcr` Shapes, Clamping, & Kernel `krfl` Certificates -/

private abbrev ShcrStTy : Ty pqAtomicSig := Ty.prod (embedTy shcrStTy) roBothAvlTy
private abbrev ShcrPauseTy : Ty pqAtomicSig := embedTy pauseTy
private abbrev ShcrIn1Ty : Ty pqAtomicSig := Ty.prod (PB 1568) (PB 3168)
private abbrev ShcrIn2Ty : Ty pqAtomicSig := Ty.prod (PB 32) (PB 1568)
private abbrev FK (S : Setup) (b : QueryBudget) : AuthKindFuels := AuthKindFuels.ofBudget S b
private abbrev SatW (w M N0 : ℕ) {t} (s : RShp t) (v : t.denote) : Prop :=
  AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s) v
private abbrev DomOk (w : ℕ) {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :=
  CompOkAt pqAuthPrimIface w pqPrimRawAns
    (fun g u => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g u ∧ AuthPTagDomSmall g u)
    (pqPrimRawSiteDPlus w) c
private abbrev shcrBaseC {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS) :=
  rawPrimLift1 (a := .prod authStateTy arg)
    (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a => step st a)

private def initRecShpW : RShp (embedTy initRecTy) := (n0N, (sidShp, (bMaxM, (bMaxM, bMaxM))))
private def recvRecShpW : RShp (embedTy recvRecTy) := (n0N, (n0N, (b29, (b29, (bMaxM, bMaxM)))))
private def shcrStShpW (nL : NatB) : RShp (embedTy shcrStTy) :=
  (authStShpW nL, ((OptTag.any, (n0N, n0N)), (b1568, (b3168, (nL,
    ((nL, initRecShpW), ((nL, recvRecShpW), (n0N, bMaxM))))))))
private def stW : RShp ShcrStTy := (shcrStShpW n0N, roBothAvlShpW n0N)
private def stWNext : RShp ShcrStTy := (shcrStShpW nNext, roBothAvlShpW nNext)
private def pauseW : RShp ShcrPauseTy :=
  (sidShp, (bundleShp bMaxM, ((bMaxM, bMaxM), (prinShpW, ((OptTag.any, (n0N, prinShpW)), bMaxM)))))

private def initRecShpH : RShp (embedTy initRecTy) := (n0N, (sidShp, (bMaxM, (bMaxM, bMaxM))))
private def recvRecShpH : RShp (embedTy recvRecTy) := (n0N, (n0N, (b1568, (b3168, (bMaxM, bMaxM)))))
private def shcrStShpH (nL : NatB) : RShp (embedTy shcrStTy) :=
  (authStShpH nL, ((OptTag.any, (n0N, n0N)), (b1568, (b3168, (nL,
    ((nL, initRecShpH), ((nL, recvRecShpH), (n0N, bMaxM))))))))
private def stH : RShp ShcrStTy := (shcrStShpH n0N, roBothAvlShpW n0N)
private def stHNext : RShp ShcrStTy := (shcrStShpH nNext, roBothAvlShpW nNext)
private def pauseH : RShp ShcrPauseTy :=
  (sidShp, (bundleShp bMaxM, ((linOfM, linOfM), (prinShpH, ((OptTag.any, (n0N, prinShpH)), linOfM)))))

private theorem shcr_sOk_of_side {S : Setup} {b : QueryBudget} {k : ℕ} (hS : SetupFits32 S) :
    S.N_id ≤ authN0 b k ∧ S.N_recv ≤ authN0 b k ∧
      min b.q_total S.N_send_tot ≤ authN0 b k ∧ 2 ^ 32 ≤ authN0 b k := by
  have h1 : S.N_id ≤ 2 ^ 32 := hS.1
  have h2 : S.N_recv ≤ 2 ^ 32 := hS.2.1
  have h3 : min b.q_total S.N_send_tot ≤ b.q_total := Nat.min_le_left _ _
  unfold authN0; omega

private theorem pbValFitsW_of_len {w : ℕ} (hw64 : 64 ≤ w) (k : ℕ+) {bs : Bytes}
    (hlen : bs.length ≤ 2 ^ 21) : ValFitsW w sEnc (PBT k) bs := by
  have h25 : 2 ^ 25 < 2 ^ w :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw64)
  have hEnc := (sat_pbDom (w := w) (L := 2 ^ 21) (m := k) hlen).2.2
  dsimp only [pbDom] at hEnc
  change Fits w (sEnc (S := pqAtomicSig) (.pbytes k) bs).length
  unfold Fits; omega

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
    dsimp only [_root_.ReductionDsl.Ops.ioW, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
      _root_.ReductionDsl.AtomicPureOp.eval, LinB.eval, LinB.const, PBT, PB] at h1 h2 ⊢
    omega
  unfold Fits opFitsK
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (Nat.add_le_add_right hio 1)
  omega

private theorem encode_pbPair_len_le {n : ℕ} {x : Bytes × Bytes}
    (hx : (BitCodec.encode (α := Bytes × Bytes) x).length ≤ n) :
    9 * (x.1.length + x.2.length) + 2 ≤ n := by
  have h0 : (BitCodec.encode (α := Bytes × Bytes) x).length =
      (BitCodec.encode x.1).length + (BitCodec.encode x.2).length := List.length_append
  rw [h0, bytes_encode_length, bytes_encode_length] at hx; omega

private def patTryPause : List CapPat :=
  [.tag o1, .tag o1, .minOnNdh, .minOnNdh, .tag o1, .minOnNdh, .tag o1, .minOnNdh, .tag o1, .minOnNdh]
private def patSend : List CapPat := patTryPause ++ [.tag r1, .tag r1, .tag o1, .tag o1]
private def patRecv (opk : Bool) : List CapPat :=
  if opk then
    [.tag o1, .minOnNdh, .tag o1, .tag o1, .tag o1, .tag o1, .tag o1, .tag r1, .tag r1, .minOnNdh, .tag o1, .tag o1]
  else
    [.tag o1, .minOnNdh, .tag o1, .tag o1, .tag o1, .tag o1, .tag r1, .tag r1, .minOnNdh, .tag o1]
private def tsRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 7 else 6) o1 ++ (if opk then [r1, r1, o1, o1, o1] else [r1, r1, o1, o1])

private def checkWpSnd {t1 t2} (out2 : RShp t2) (c0 c1 c2 c3 : ℕ) :
    Option (RShp (.prod t1 t2) × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => RShp.le t2 s.2 out2 && wpOk c0 c1 c2 c3 wp
  | _ => false

private def checkHonSnd {t1 t2} (out2 : RShp t2) :
    Option (RShp (.prod t1 t2) × WorkP × List FuelTag) → Bool
  | some (s, _, []) => RShp.le t2 s.2 out2
  | _ => false

private theorem cert_prim_domSnd {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqAuthPrimIface Γ (.prod t1 t2)}
    {out2 : RShp t2} {c0 c1 c2 c3 : ℕ}
    (hCert : checkWpSnd out2 c0 c1 c2 c3 (evalCompR pqAuthPrimIface pqPrimHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqAuthPrimIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {cap : ℕ} (hCapW : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    DomOk w c ρ (fun y => SatW w M N0 out2 y.2) cap :=
  compOkAt_of_certI pqAuthPrimIface (t := .prod t1 t2) (ts := ts) (ε := ε) (c := c) rfl hCtx
    (pqPrimHooksDom_sound_plus hCtx.hw192 hM)
    (fun (s : RShp (.prod t1 t2)) wp => RShp.le t2 s.2 out2 && wpOk c0 c1 c2 c3 wp)
    (by rcases h : evalCompR pqAuthPrimIface pqPrimHooksDom true ts ε c with _ | ⟨_, _, _ | _⟩ <;> rw [h] at hCert <;> exact hCert)
    hCaps hSm hLits ρ hF hρ fun s wp hp => by
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun y hy => sat_rshp_le hp.1 hy.2, (wpOk_eval hp.2 F M).trans hCapW⟩

private theorem cert_prim_honSnd {w M N0 : ℕ} {F : AuthKindFuels} (hCtx : RegimeCtx w M N0 F)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqAuthPrimIface Γ (.prod t1 t2)}
    {out2 : RShp t2}
    (hCert : checkHonSnd out2 (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqAuthPrimIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, CompOkAt pqAuthPrimIface w HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w) c ρ
      (fun y => SatW w M N0 out2 y.2) cap :=
  compOkAt_of_certI_ex pqAuthPrimIface (t := .prod t1 t2) (ts := ts) (ε := ε) (c := c) rfl hCtx
    pqPrimHooksHonest_sound (fun (s : RShp (.prod t1 t2)) => RShp.le t2 s.2 out2)
    (by rcases h : evalCompR pqAuthPrimIface pqPrimHooksHonest true ts ε c with _ | ⟨_, _, _ | _⟩ <;> rw [h] at hCert <;> exact hCert)
    hCaps hSm hLits ρ hF hρ fun _ hs _ hy => sat_rshp_le hs hy.2

private theorem liftP1_ok {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {a r : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps pqPrimIface [a] r} {x : (embedTy a).denote}
    {P : (embedTy r).denote → Prop} {cap : ℕ}
    (hc : CompOkAt pqAuthPrimIface w A Q W (rawPrimLift1 c) (.cons x .nil) P cap)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) (he : e.eval ρ = x)
    (hF : EnvFitsW w sEnc ρ) (hfe : exprFitsW w sEnc e ρ) (hwe : exprWork W.f e ρ = 0) :
    CompOkAt pqAuthPrimIface w A Q W (liftAuthPrim1 c e) ρ P cap :=
  compOkAt_liftAuthPrim1_raw c e ρ hF hfe hwe (he.symm ▸ hc)

private theorem stW_fitsOk : RShp.capsOk ShcrStTy stW = true := by krfl
private theorem stH_fitsOk : RShp.capsOk ShcrStTy stH = true := by krfl
private theorem pauseW_fitsOk : RShp.capsOk ShcrPauseTy pauseW = true := by krfl
private theorem sendShW_fitsOk : RShp.capsOk authSendQAtomicTy sendShW = true := by krfl
private theorem sendShH_fitsOk : RShp.capsOk authSendQAtomicTy sendShH = true := by krfl
private theorem stW_noM : RShp.noM ShcrStTy stW = true := by krfl
private theorem stH_noM : RShp.noM ShcrStTy stH = true := by krfl
private theorem pauseW_noM : RShp.noM ShcrPauseTy pauseW = true := by krfl
private theorem stWNext_leShift : RShp.leShift 1560 ShcrStTy stWNext stW = true := by krfl
private theorem stHNext_leShift : RShp.leShift 1560 ShcrStTy stHNext stH = true := by krfl
private theorem stW_mono_step : RShp.le ShcrStTy stW stWNext = true := by krfl
private theorem stH_mono_step : RShp.le ShcrStTy stH stHNext = true := by krfl

private theorem sat_pauseH_to_W {w M N0 : ℕ} (hM : M ≤ 116508) {pv : ShcrPauseTy.denote}
    (hpv : SatW w M N0 pauseH pv) : SatW w 0 N0 pauseW pv := by
  have hLin : ∀ {k : ℕ+} {bs : Bytes}, SatW w M N0 (t := PBT k) linOfM bs → SatW w 0 N0 (t := PBT k) bMaxM bs :=
    fun h => by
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
  · have ho := hpv.2.2.2.2.1; rw [hopt] at ho; exact ⟨ho.1, hPr pr ho.2⟩

private theorem clampFixedE_pbPair_ok {w : ℕ} {W : SiteD pqAtomicOps pqAuthPrimIface}
    (hWf : W.f = (pqAuthEMF w).opX) {k₁ k₂ : ℕ+} {Γ : List (Ty pqAtomicSig)}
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
    rw [hWf]; erw [pqEMF_opX_pbytesTakeK, pqEMF_opX_pbytesTakeK]; omega⟩

private theorem compOkAt_clampPhase1_pbPair {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} (hWf : W.f = (pqAuthEMF w).opX)
    {k₁ k₂ : ℕ+} {out : Ty pqAtomicSig} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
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
    fun _ _ hy => by subst hy; exact compOkAt_compRename_eq renClamp1 rfl hc

private theorem compOkAt_clampPhase3_pbPair {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} (hWf : W.f = (pqAuthEMF w).opX)
    {t₀ t₁ out : Ty pqAtomicSig} {k₁ k₂ : ℕ+} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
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
    (.cons v₀ (.cons v₁ (.cons (t := .prod (PBT k₁) (PBT k₂)) y .nil))) hw64 hw192 hy1 hy2 hk1 hk2
  compOkAt_bind (w1 := 38 * (y.1.length + y.2.length) + 132) (w2 := cap) hF
    (compOkAt_ret (P := fun z => z = (y.1.take k₁.val, y.2.take k₂.val)) hfitE rfl hwE)
    fun _ _ hz => by subst hz; exact compOkAt_compRename_eq renClamp3 rfl hc

private theorem eval_shcrInit_dom (S : Setup) (b : QueryBudget) :
    checkWpSnd stW 606100 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [] (.cons (b1568, b3168) .nil)
        (shcrKindInitC S b)) = true := by
  by_cases h0 : S.N_spk_tot * min b.q_total S.N_send_tot = 0 <;>
    simp only [shcrKindInitC, shcrInit1KeyC, h0, ↓reduceIte] <;> krfl

private theorem eval_shcrInit_hon (S : Setup) (b : QueryBudget) :
    checkHonSnd stH
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [] (.cons (b1568, b3168) .nil)
        (shcrKindInitC S b)) = true := by
  by_cases h0 : S.N_spk_tot * min b.q_total S.N_send_tot = 0 <;>
    simp only [shcrKindInitC, shcrInit1KeyC, h0, ↓reduceIte] <;> krfl

private theorem eval_shcrChDone_dom (S : Setup) (F : AuthKindFuels) :
    checkWp1 b1568 0 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true []
        (.cons stW (.cons BoolAbs.top .nil)) (shcrKindChDoneC S F)) = true := by krfl

private theorem eval_shcrFin_dom (S : Setup) (F : AuthKindFuels) :
    checkWp1 bMaxM 200 61712800 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [o1]
        (.cons stW (.cons BoolAbs.top (.cons (b32, b1568) .nil))) (shcrKindFinishC S F)) = true := by
  krfl

private theorem eval_shcrFin_short (S : Setup) (F : AuthKindFuels) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true [o1]
      (.cons stW (.cons BoolAbs.top (.cons (b32, b1568) .nil))) (shcrKindFinishC S F)) = true := by
  krfl

section PqEvalDirect
open _root_.SignalPqxdh.LegacyCosted (PSamp PTag)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedVar)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (compLitsLeBI exprLitsLeB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (RIfHooks)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (pqOpEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (evalExprR exprLoopCaps popTag)

private def exprLoopCapsPq : ∀ {Γ t}, Expr pqxdhOps Γ t → List ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => []
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => exprLoopCapsPq a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprLoopCapsPq a ++ exprLoopCapsPq b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprLoopCapsPq c ++ exprLoopCapsPq a ++ exprLoopCapsPq b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K :: (exprLoopCapsPq a ++ exprLoopCapsPq b)
  | _, _, .foldrB K l z f => K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ exprLoopCapsPq f)

private theorem exprLoopCaps_mapOpExpr {Γ} : (o : pqxdhOps.Op) →
    (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    exprLoopCaps (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') = exprLoopCaps e'
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem exprLoopCaps_mapExpr : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLoopCaps (mapExpr e) = exprLoopCapsPq e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprLoopCaps_mapExpr a
  | _, _, .op o a => (exprLoopCaps_mapOpExpr o (mapExpr a)).trans (exprLoopCaps_mapExpr a)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr c,
        exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]

private def compLoopCapsPrim : ∀ {Γ t}, Comp pqxdhOps pqPrimIface Γ t → List ℕ
  | _, _, .ret e | _, _, .query _ e => exprLoopCapsPq e
  | _, _, .sample _ _ => []
  | _, _, .bind c k => compLoopCapsPrim c ++ compLoopCapsPrim k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLoopCapsPq e ++ compLoopCapsPrim c ++ compLoopCapsPrim d
  | _, _, .iter K e bd | _, _, .findM K e bd | _, _, .anyM K e bd | _, _, .mapM K e bd =>
      K :: (exprLoopCapsPq e ++ compLoopCapsPrim bd)
  | _, _, .consumeFirstM K l p mk => K :: (exprLoopCapsPq l ++ compLoopCapsPrim p ++ exprLoopCapsPq mk)
  | _, _, .foldM K l z f => K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ compLoopCapsPrim f)

private theorem compLoopCaps_mapPrim : ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
    compLoopCaps pqAuthPrimIface (mapComp tlAuthPrim c) = compLoopCapsPrim c
  | _, _, .ret e => exprLoopCaps_mapExpr e
  | _, _, .sample s _ => by cases s <;> rfl
  | _, _, .query g e => by cases g <;> exact exprLoopCaps_mapExpr e
  | _, _, .bind c k => by
      simp only [mapComp, compLoopCaps, compLoopCapsPrim, compLoopCaps_mapPrim c, compLoopCaps_mapPrim k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      simp only [mapComp, compLoopCaps, compLoopCapsPrim, exprLoopCaps_mapExpr e,
        compLoopCaps_mapPrim c, compLoopCaps_mapPrim d]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      simp only [mapComp, compLoopCaps, compLoopCapsPrim, exprLoopCaps_mapExpr e, compLoopCaps_mapPrim bd]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [mapComp, compLoopCaps, compLoopCapsPrim, exprLoopCaps_mapExpr l,
        compLoopCaps_mapPrim p, exprLoopCaps_mapExpr mk]
  | _, _, .foldM _ l z f => by
      simp only [mapComp, compLoopCaps, compLoopCapsPrim, exprLoopCaps_mapExpr l,
        exprLoopCaps_mapExpr z, compLoopCaps_mapPrim f]

private def exprLitsLeBPq (B : ℕ) : ∀ {Γ t}, Expr pqxdhOps Γ t → Bool
  | _, _, .nat n => decide (n ≤ B)
  | _, _, .mulK k a => decide (k ≤ 1024) && exprLitsLeBPq B a
  | _, _, .divK k a | _, _, .modK k a => decide (k ≤ B) && exprLitsLeBPq B a
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .op _ a | _, _, .tconst a => exprLitsLeBPq B a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => exprLitsLeBPq B a && exprLitsLeBPq B b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => exprLitsLeBPq B c && exprLitsLeBPq B a && exprLitsLeBPq B b

private theorem exprLitsLeB_mapOpExpr (B : ℕ) {Γ} : (o : pqxdhOps.Op) →
    (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    exprLitsLeB B (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') = exprLitsLeB B e'
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem exprLitsLeB_mapExpr (B : ℕ) : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLitsLeB B (mapExpr e) = exprLitsLeBPq B e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .tconst a => exprLitsLeB_mapExpr B a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B a]
  | _, _, .op o a => (exprLitsLeB_mapOpExpr B o (mapExpr a)).trans (exprLitsLeB_mapExpr B a)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B a, exprLitsLeB_mapExpr B b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B c,
        exprLitsLeB_mapExpr B a, exprLitsLeB_mapExpr B b]

private def compLitsLeBPrim (B : ℕ) : ∀ {Γ t}, Comp pqxdhOps pqPrimIface Γ t → Bool
  | _, _, .ret e | _, _, .query _ e => exprLitsLeBPq B e
  | _, _, .sample s _ => match s with | .index n => decide (n ≤ B) | _ => true
  | _, _, .bind c k => compLitsLeBPrim B c && compLitsLeBPrim B k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLitsLeBPq B e && compLitsLeBPrim B c && compLitsLeBPrim B d
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd =>
      exprLitsLeBPq B e && compLitsLeBPrim B bd
  | _, _, .consumeFirstM _ l p mk => exprLitsLeBPq B l && compLitsLeBPrim B p && exprLitsLeBPq B mk
  | _, _, .foldM _ l z f => exprLitsLeBPq B l && exprLitsLeBPq B z && compLitsLeBPrim B f

private theorem compLitsLeB_mapPrim (B : ℕ) : ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
    compLitsLeB B (mapComp tlAuthPrim c) = compLitsLeBPrim B c
  | _, _, .ret e => exprLitsLeB_mapExpr B e
  | _, _, .sample s _ => by cases s with | index n => exact Bool.and_true (decide (n ≤ B)) | _ => rfl
  | _, _, .query g e => by cases g <;> exact exprLitsLeB_mapExpr B e
  | _, _, .bind c k => by
      simp only [compLitsLeB, mapComp, compLitsLeBI, compLitsLeBPrim,
        show compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim c) = compLitsLeBPrim B c from compLitsLeB_mapPrim B c,
        show compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim k) = compLitsLeBPrim B k from compLitsLeB_mapPrim B k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      simp only [compLitsLeB, mapComp, compLitsLeBI, compLitsLeBPrim, exprLitsLeB_mapExpr B e,
        show compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim c) = compLitsLeBPrim B c from compLitsLeB_mapPrim B c,
        show compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim d) = compLitsLeBPrim B d from compLitsLeB_mapPrim B d]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      simp only [compLitsLeB, mapComp, compLitsLeBI, compLitsLeBPrim, exprLitsLeB_mapExpr B e,
        show compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim bd) = compLitsLeBPrim B bd from compLitsLeB_mapPrim B bd]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [compLitsLeB, mapComp, compLitsLeBI, compLitsLeBPrim, exprLitsLeB_mapExpr B l,
        show compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim p) = compLitsLeBPrim B p from compLitsLeB_mapPrim B p,
        exprLitsLeB_mapExpr B mk]
  | _, _, .foldM _ l z f => by
      simp only [compLitsLeB, mapComp, compLitsLeBI, compLitsLeBPrim, exprLitsLeB_mapExpr B l,
        exprLitsLeB_mapExpr B z,
        show compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim f) = compLitsLeBPrim B f from compLitsLeB_mapPrim B f]

private inductive REnvP : List (Ty pqSig) → Type
  | nil : REnvP []
  | cons {t Γ} : RShp (embedTy t) → REnvP Γ → REnvP (t :: Γ)

private def REnvP.get : ∀ {Γ t}, REnvP Γ → Var Γ t → RShp (embedTy t)
  | _, _, .cons a _, .zero => a
  | _, _, .cons _ ε, .succ v => ε.get v

private def REnvP.toREnv : ∀ {Γ}, REnvP Γ → REnv (embedCtx Γ)
  | _, .nil => .nil
  | _, .cons a ε => .cons a ε.toREnv

private def REnvP.noI : ∀ {Γ}, REnvP Γ → Bool
  | _, .nil => true
  | t :: _, .cons a ε => RShp.le (embedTy t) a (RShp.collapseI (.const 0) (embedTy t) a) && ε.noI

private theorem REnvP.get_toREnv : ∀ {Γ t} (ε : REnvP Γ) (v : Var Γ t),
    ε.toREnv.get (embedVar v) = ε.get v
  | _, _, .cons _ _, .zero => rfl
  | _, _, .cons _ ε, .succ v => REnvP.get_toREnv ε v

private theorem REnvP.noI_toREnv : ∀ {Γ} (ε : REnvP Γ), ε.toREnv.noI = ε.noI
  | _, .nil => rfl
  | _ :: _, .cons a ε => by simp only [REnvP.toREnv, REnv.noI, REnvP.noI, REnvP.noI_toREnv ε]

private def evalPqOp (o : pqxdhOps.Op) (sa : RShp (embedTy (pqxdhOps.dom o))) :
    Option (RShp (embedTy (pqxdhOps.cod o)) × WorkP) :=
  match o with
  | .inl (.lit w v) => pqOpEval (.pbytesLit w v) sa
  | .inl (.cat m n) => pqOpEval (.pbytesCat m n) sa
  | .inl (.cons b w) => pqOpEval (.pbytesCons b w) sa
  | .inl (.widen w d) => pqOpEval (.pbytesWiden w d) sa
  | .inl (.takeK w k) => pqOpEval (.pbytesTakeK w k) sa
  | .inl (.take w) => pqOpEval (.pbytesTake w) sa
  | .inl (.drop w) => pqOpEval (.pbytesDrop w) sa
  | .inl (.len w) => pqOpEval (.pbytesLen w) sa
  | .inl (.eq m n) => pqOpEval (.pbytesEq m n) sa
  | .inl .varint => pqOpEval .pbVarint sa
  | .inr (.lit k) => pqOpEval (.pu32Lit k) sa
  | .inr .ofNat => pqOpEval .pu32OfNat sa
  | .inr .toNat => pqOpEval .pu32ToNat sa
  | .inr .eq => pqOpEval .pu32Eq sa

private def evalExprRPq (litNat : Bool := true) : ∀ {Γ t}, List FuelTag → REnvP Γ →
    Expr pqxdhOps Γ t → Option (RShp (embedTy t) × WorkP × List FuelTag)
  | _, _, ts, ε, .var v => some (ε.get v, WorkP.zero, ts)
  | _, _, ts, _, .unit => some ((), WorkP.zero, ts)
  | _, _, ts, _, .bool b => some (BoolAbs.ofBool b, WorkP.zero, ts)
  | _, _, ts, _, .nat k =>
      some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN, WorkP.zero, ts)
  | _, _, ts, ε, .add a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      let s := sa.add sb
      if s.fitsOk then some (s, wa.add wb, ts2) else none
  | _, _, ts, ε, .sub a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (_, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (sa, wa.add wb, ts2)
  | _, _, ts, ε, .mulK _ a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let s := sa.smul 1024
      if s.fitsOk then some (s, wa, ts1) else none
  | _, _, ts, ε, .divK _ a | _, _, ts, ε, .modK _ a => evalExprRPq litNat ts ε a
  | _, .tbl t, ts, ε, .tconst a => evalExprRPq (t := t) litNat ts ε a
  | _, _, ts, ε, .lt a b | _, _, ts, ε, .eqN a b => do
      let (_, wa, ts1) ← evalExprRPq litNat ts ε a
      let (_, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (.top, wa.add wb, ts2)
  | _, _, ts, ε, .not a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (BoolAbs.not sa, wa, ts1)
  | _, _, ts, ε, .and a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (BoolAbs.and sa sb, wa.add wb, ts2)
  | _, _, ts, ε, .ite c a b => do
      let (sc, wc, ts1) ← evalExprRPq litNat ts ε c
      let (sa, wa, ts2) ← evalExprRPq litNat ts1 ε a
      let (sb, wb, ts3) ← evalExprRPq litNat ts2 ε b
      match sc with
      | BoolAbs.bot => some (RShp.bot _, wc, ts3)
      | _ => some (RShp.join _ sa sb, wc.add (wa.join wb), ts3)
  | _, _, ts, ε, .pair a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some ((sa, sb), wa.add wb, ts2)
  | _, _, ts, ε, .fst a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (sa.1, wa, ts1)
  | _, _, ts, ε, .snd a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (sa.2, wa, ts1)
  | _, _, ts, ε, .inl a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.inl, sa, RShp.bot _), wa, ts1)
  | _, _, ts, ε, .inr a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.inr, RShp.bot _, sa), wa, ts1)
  | _, _, ts, _, .none => some ((.none, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .some a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.some, sa), wa, ts1)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprRPq litNat ts ε e
      let (sn, wn, ts2) ← evalExprRPq litNat ts1 ε n
      let (ss, ws, ts3) ← evalExprRPq litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprRPq litNat ts ε e
      let (sl, wl, ts2) ← evalExprRPq litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalExprRPq litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, ε, .letE a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 (.cons sa ε) b
      some (sb, wa.add wb, ts2)
  | _, _, ts, ε, .op o a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (s', wo) ← evalPqOp o sa
      some (s', wa.add wo, ts1)
  | _, _, ts, _, .nil => some ((NatB.const 0, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .cons x l => do
      let (sx, wx, ts1) ← evalExprRPq litNat ts ε x
      let ((ll, sl), wl, ts2) ← evalExprRPq litNat ts1 ε l
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', RShp.join _ sx sl), wx.add wl, ts2) else none
  | _, _, ts, ε, .len l => do
      let ((ll, _), wl, ts1) ← evalExprRPq litNat ts ε l; some (ll, wl, ts1)
  | _, _, ts, ε, .take n l => do
      let (_, wn, ts1) ← evalExprRPq litNat ts ε n
      let ((ll, sl), wl, ts2) ← evalExprRPq litNat ts1 ε l
      some ((ll, sl), wn.add wl, ts2)
  | _, _, ts, ε, .appendL _ a b => do
      let (tg, ts0) ← popTag ts
      let ((_, sa), wa, ts1) ← evalExprRPq litNat ts0 ε a
      let ((_, sb), wb, ts2) ← evalExprRPq litNat ts1 ε b
      some ((tg.toNatB, RShp.join _ sa sb), wa.add wb, ts2)
  | _, _, ts, ε, .findB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapB _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sf, wf, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .foldrB _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprRPq litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalExprRPq litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalExprRPq litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnvP.cons sl ε).noI then
          let invI := RShp.bumpDiff _ sf2 inv0
          let (sf3, wf3, _) ← evalExprRPq litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none
  | _, _, ts, ε, .tget m i => do
      let (sm, wm, ts1) ← evalExprRPq litNat ts ε m
      let (_, wi, ts2) ← evalExprRPq litNat ts1 ε i
      some (sm, wm.add wi, ts2)
  | _, _, ts, ε, .tset m i v => do
      let (sm, wm, ts1) ← evalExprRPq litNat ts ε m
      let (_, wi, ts2) ← evalExprRPq litNat ts1 ε i
      let (sv, wv, ts3) ← evalExprRPq litNat ts2 ε v
      some (RShp.join _ sm sv, (wm.add wi).add wv, ts3)

private theorem evalExprR_mapOpExpr (litNat : Bool) {Γ} (ts : List FuelTag) (ε : REnv Γ) :
    (o : pqxdhOps.Op) → (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    evalExprR litNat ts ε (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') =
      (do let (sa, wa, ts1) ← evalExprR litNat ts ε e'
          let (s', wo) ← evalPqOp o sa; some (s', wa.add wo, ts1))
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem evalExprR_mapExpr (litNat : Bool) : ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ)
    (e : Expr pqxdhOps Γ t),
    evalExprR litNat ts ε.toREnv (mapExpr e) = evalExprRPq litNat ts ε e
  | _, _, ts, ε, .var v => by simp only [mapExpr, evalExprR, evalExprRPq, REnvP.get_toREnv]
  | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, ts, ε, .divK _ a | _, _, ts, ε, .modK _ a | _, _, ts, ε, .tconst a =>
      evalExprR_mapExpr litNat ts ε a
  | _, _, ts, ε, .mulK _ a | _, _, ts, ε, .not a | _, _, ts, ε, .fst a | _, _, ts, ε, .snd a
  | _, _, ts, ε, .inl a | _, _, ts, ε, .inr a | _, _, ts, ε, .some a | _, _, ts, ε, .len a => by
      simp only [mapExpr, evalExprR, evalExprRPq, evalExprR_mapExpr litNat ts ε a]
  | _, _, ts, ε, .op o a => by
      rw [mapExpr, evalExprR_mapOpExpr, evalExprR_mapExpr litNat ts ε a]; rfl
  | _, _, ts, ε, .add a b | _, _, ts, ε, .sub a b | _, _, ts, ε, .lt a b | _, _, ts, ε, .eqN a b
  | _, _, ts, ε, .and a b | _, _, ts, ε, .pair a b | _, _, ts, ε, .cons a b | _, _, ts, ε, .take a b
  | _, _, ts, ε, .tget a b => by
      simp only [mapExpr, evalExprR, evalExprRPq, evalExprR_mapExpr litNat ts ε a]
      cases evalExprRPq litNat ts ε a with
      | none => rfl
      | some p => simp only [bind, Option.bind_some, evalExprR_mapExpr litNat _ ε b]
  | _, _, ts, ε, .letE a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε a]
      cases evalExprRPq litNat ts ε a with
      | none => rfl
      | some p =>
          rcases p with ⟨sa, wa, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons sa ε.toREnv = (REnvP.cons sa ε).toREnv from rfl,
            evalExprR_mapExpr litNat ts1 (.cons sa ε) b]
  | _, _, ts, ε, .ite c a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε c]
      cases evalExprRPq litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε a]
          cases evalExprRPq litNat ts1 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨sa, wa, ts2⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts2 ε b]
              cases sc <;> rfl
  | _, _, ts, ε, .tset c a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε c]
      cases evalExprRPq litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε a]
          cases evalExprRPq litNat ts1 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨sa, wa, ts2⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts2 ε b]
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some p =>
          rcases p with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε n]
          cases evalExprRPq litNat ts1 ε n with
          | none => rfl
          | some q =>
              rcases q with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ae ε.toREnv = (REnvP.cons ae ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts2 (.cons ae ε) s]
              cases tg <;> rfl
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some p =>
          rcases p with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons al ε.toREnv = (REnvP.cons al ε).toREnv from rfl,
            evalExprR_mapExpr litNat ts1 (.cons al ε) l]
          cases evalExprRPq litNat ts1 (.cons al ε) l with
          | none => rfl
          | some q =>
              rcases q with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ar ε.toREnv = (REnvP.cons ar ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts2 (.cons ar ε) r]
              cases tg <;> rfl
  | _, _, ts, ε, .appendL _ a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some p =>
          rcases p with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε a]
          cases evalExprRPq litNat ts0 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨⟨la, sa⟩, wa, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε b]
  | _, _, ts, ε, .findB _ l p | _, _, ts, ε, .anyB _ l p | _, _, ts, ε, .mapB _ l p => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [show REnv.cons sl ε.toREnv = (REnvP.cons sl ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .foldrB _ l z f => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε z]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalExprR litNat ts2 (.cons sl (.cons x ε.toREnv)) (mapExpr f) =
                      evalExprRPq litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalExprR_mapExpr litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalExprRPq litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalExprRPq litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              rw [show (REnv.cons sl ε.toREnv).noI = (REnvP.cons sl ε).noI from
                                REnvP.noI_toREnv (.cons sl ε)]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true =>
                                  simp only [↓reduceIte]
                                  rw [hF (RShp.bumpDiff _ sf2 (RShp.join _ sz sf1))]

private def evalSampPrim (H : RIfHooks pqAuthPrimIface) :
    (s : PSamp) → Option (RShp (embedTy s.ty) × WorkP)
  | .bool => H.smpEval .bool ()
  | .index N => H.smpEval (.index N) ()
  | .bytes32 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← pqOpEval .bv256ToPbytes32 s0
      some (s1, w0.add w1)
  | .random64 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (sc, wc) ← pqOpEval (.pbytesCat 32 32) (a0, a1)
      some (sc, w0.add (w1.add ((wa0.add wa1).add wc)))
  | .drKey96 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (s2, w2) ← H.smpEval (.base .bv256) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (a2, wa2) ← pqOpEval .bv256ToPbytes32 s2
      some ((a0, (a1, a2)), w0.add (w1.add (w2.add (wa0.add (wa1.add wa2)))))
  | .msgKeys80 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (s2, w2) ← H.smpEval (.base .bv128) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (b2, wb2) ← pqOpEval .bv128ToBytes16 s2
      let (a2, wa2) ← pqOpEval (.bytesToPbytes 16) b2
      some ((a0, (a1, a2)), w0.add (w1.add (w2.add (wa0.add (wa1.add (wb2.add wa2))))))

private theorem evalCompR_mapSamp (H : RIfHooks pqAuthPrimIface) (litNat : Bool)
    {Γ : List (Ty pqAtomicSig)} (ts : List FuelTag) (ε : REnv Γ) (s : PSamp) :
    evalCompR pqAuthPrimIface H litNat ts ε (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp aiAuthPrim s) =
      (do let (so, ws) ← evalSampPrim H s; some (so, ws, ts)) := by
  have hZero : ∀ w : WorkP, WorkP.zero.add w = w := fun ⟨_, _, _, _, _, _, _, _, _⟩ => by
    simp [WorkP.zero, WorkP.add]
  have hAssoc : ∀ a b c : WorkP, (a.add b).add c = a.add (b.add c) :=
    fun ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ => by
      simp [WorkP.add, Nat.add_assoc]
  cases s with
  | bool =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, evalSampPrim, evalCompR, evalExprR, bind, Option.bind]
      cases H.smpEval .bool () with | none => rfl | some p => rcases p with ⟨s0, w0⟩; dsimp only [Option.bind]; simp [hZero]
  | index N =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, evalSampPrim, evalCompR, evalExprR, bind, Option.bind]
      cases H.smpEval (.index N) () with | none => rfl | some p => rcases p with ⟨s0, w0⟩; dsimp only [Option.bind]; simp [hZero]
  | bytes32 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampPrim, evalCompR, evalExprR, Expr.v0, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl | some pa => rcases pa with ⟨a0, wa0⟩; dsimp only [Option.bind]; simp [hZero]
  | random64 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampPrim, evalCompR, evalExprR, Expr.v0, Expr.v1, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl
          | some pa =>
              rcases pa with ⟨a0, wa0⟩
              dsimp only [Option.bind]
              cases pqOpEval (.pbytesCat 32 32) (a0, a0) with
              | none => rfl | some pc => rcases pc with ⟨c0, wc0⟩; dsimp only [Option.bind]; simp [hZero, hAssoc]
  | drKey96 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampPrim, evalCompR, evalExprR, Expr.v0, Expr.v1, Expr.v2, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl | some pa => rcases pa with ⟨a0, wa0⟩; dsimp only [Option.bind]; simp [hZero]
  | msgKeys80 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampPrim, evalCompR, evalExprR, Expr.v0, Expr.v1, Expr.v2, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases H.smpEval (.base .bv128) () with
          | none => rfl
          | some p2 =>
              rcases p2 with ⟨s2, w2⟩
              change RShp (.base .bv128) at s2
              dsimp only [Option.bind, REnv.get]
              cases pqOpEval .bv256ToPbytes32 s0 with
              | none => rfl
              | some pa =>
                  rcases pa with ⟨a0, wa0⟩
                  dsimp only [Option.bind]
                  cases pqOpEval .bv128ToBytes16 s2 with
                  | none => rfl
                  | some pb =>
                      rcases pb with ⟨b2, wb2⟩
                      dsimp only [Option.bind]
                      cases pqOpEval (.bytesToPbytes 16) b2 with
                      | none => rfl | some pc => rcases pc with ⟨c2, wc2⟩; dsimp only [Option.bind]; simp [hZero]

private def evalQryPrim (H : RIfHooks pqAuthPrimIface) :
    (g : pqPrimIface.Tag) → RShp (embedTy (pqPrimIface.dom g)) →
      Option (RShp (embedTy (pqPrimIface.cod g)) × WorkP)
  | .x25519, sa => H.qryEval (.inl .x25519) sa
  | .x25519Base, sa => H.qryEval (.inl .x25519Base) sa
  | .isCanonical, sa => H.qryEval (.inl .isCanonical) sa
  | .pow8, sa => H.qryEval (.inl .pow8) sa
  | .sigPkGen, sa => H.qryEval (.inl .sigPkGen) sa
  | .sigSign m, sa => H.qryEval (.inl (.sigSign m)) sa
  | .sigVerify m, sa => H.qryEval (.inl (.sigVerify m)) sa
  | .kemKeyGen, sa => H.qryEval (.inl .kemKeyGen) sa
  | .kemEncaps, sa => H.qryEval (.inl .kemEncaps) sa
  | .kemDecaps, sa => H.qryEval (.inl .kemDecaps) sa
  | .hkdfDerive96 w, sa => H.qryEval (.inl (.hkdfDerive96 w)) sa
  | .rootCreateChain, sa => H.qryEval (.inr .rootCreateChain) sa
  | .chainKdfSeed, sa => H.qryEval (.inr .chainKdfSeed) sa
  | .chainKdfNext, sa => H.qryEval (.inr .chainKdfNext) sa
  | .spqrInitSend p c, sa => H.qryEval (.inr (.spqrInitSend p c)) sa
  | .spqrInitRecv p c, sa => H.qryEval (.inr (.spqrInitRecv p c)) sa
  | .deriveMsgKeys s, sa => H.qryEval (.inr (.deriveMsgKeys s)) sa
  | .aeadEnc a m c, sa => H.qryEval (.inr (.aeadEnc a m c)) sa
  | .aeadDec a c m, sa => H.qryEval (.inr (.aeadDec a c m)) sa

private def evalCompRPrim (H : RIfHooks pqAuthPrimIface) (litNat : Bool := true) :
    ∀ {Γ t}, List FuelTag → REnvP Γ → Comp pqxdhOps pqPrimIface Γ t →
      Option (RShp (embedTy t) × WorkP × List FuelTag)
  | _, _, ts, ε, .ret e => evalExprRPq litNat ts ε e
  | _, _, ts, ε, .bind c k => do
      let (sc, wc, ts1) ← evalCompRPrim H litNat ts ε c
      let (sk, wk, ts2) ← evalCompRPrim H litNat ts1 (.cons sc ε) k
      some (sk, wc.add wk, ts2)
  | _, _, ts, ε, .ite b c d => do
      let (sb, wb, ts1) ← evalExprRPq litNat ts ε b
      let (sc, wc, ts2) ← evalCompRPrim H litNat ts1 ε c
      let (sd, wd, ts3) ← evalCompRPrim H litNat ts2 ε d
      match sb with
      | BoolAbs.bot => some (RShp.bot _, wb, ts3)
      | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3)
      | BoolAbs.top => some (RShp.join _ sc sd, wb.add (wc.join wd), ts3)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprRPq litNat ts ε e
      let (sn, wn, ts2) ← evalCompRPrim H litNat ts1 ε n
      let (ss, ws, ts3) ← evalCompRPrim H litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprRPq litNat ts ε e
      let (sl, wl, ts2) ← evalCompRPrim H litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalCompRPrim H litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, _, .sample s _ => do
      let (so, ws) ← evalSampPrim H s
      some (so, ws, ts)
  | _, _, ts, ε, .query g e => do
      let (se, we, ts1) ← evalExprRPq litNat ts ε e
      let (so, wq) ← evalQryPrim H g se
      some (so, we.add wq, ts1)
  | _, _, ts, ε, .iter _ e bd => do
      let (tg, ts0) ← popTag ts
      let (se, we, ts1) ← evalExprRPq litNat ts0 ε e
      let (sb1, wb1, ts2) ← evalCompRPrim H litNat ts1 (.cons se ε) bd
      if RShp.le _ sb1 se then
        let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := RShp.join _ se sb1
        let (sb2, wb2, _) ← evalCompRPrim H litNat ts1 (.cons inv0 ε) bd
        if RShp.le _ sb2 inv0 then
          let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if ε.noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sb3, wb3, _) ← evalCompRPrim H litNat ts1 (.cons invI ε) bd
          if RShp.leStep _ sb3 invI then
            let wt ← WorkP.mulTag tg wb3; some (RShp.collapseI tg _ invI, we.add wt, ts2)
          else none
        else none
  | _, _, ts, ε, .findM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPrim H litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPrim H litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapM _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sf, wf, ts2) ← evalCompRPrim H litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .consumeFirstM _ l p mk => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPrim H litNat ts1 (.cons sl ε) p
      let (sm, wm, ts3) ← evalExprRPq litNat ts2 (.cons sl ε) mk
      if RShp.le _ sm sl then
        let wt ← WorkP.mulTag tg (wp.add wm); some ((.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := RShp.join _ sl sm
        let (_, wp2, _) ← evalCompRPrim H litNat ts1 (.cons sj ε) p
        let (sm2, wm2, _) ← evalExprRPq litNat ts2 (.cons sj ε) mk
        if RShp.le _ sm2 sj then
          let wt ← WorkP.mulTag tg (wp2.add wm2); some ((.top, (ll, sj)), wl.add wt, ts3)
        else none
  | _, _, ts, ε, .foldM _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprRPq litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalCompRPrim H litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalCompRPrim H litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnvP.cons sl ε).noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sf3, wf3, _) ← evalCompRPrim H litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none

private theorem evalCompR_mapPrim (H : RIfHooks pqAuthPrimIface) (litNat : Bool) :
    ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqPrimIface Γ t),
      evalCompR pqAuthPrimIface H litNat ts ε.toREnv (mapComp tlAuthPrim c) =
        evalCompRPrim H litNat ts ε c
  | _, _, ts, ε, .ret e => evalExprR_mapExpr litNat ts ε e
  | _, _, ts, ε, .sample s _ => evalCompR_mapSamp H litNat ts ε.toREnv s
  | _, _, ts, ε, .query g e => by
      have hQ : evalCompR pqAuthPrimIface H litNat ts ε.toREnv (mapComp tlAuthPrim (.query g e)) =
          (do let (se, we, ts1) ← evalExprR litNat ts ε.toREnv (mapExpr e)
              let (so, wq) ← evalQryPrim H g se; some (so, we.add wq, ts1)) := by
        cases g <;> rfl
      exact hQ.trans (congrArg
        (fun r => do let (se, we, ts1) ← r; let (so, wq) ← evalQryPrim H g se; some (so, we.add wq, ts1))
        (evalExprR_mapExpr litNat ts ε e))
  | _, _, ts, ε, .bind c k => by
      dsimp only [mapComp, evalCompR, evalCompRPrim, bind, Option.bind]
      rw [evalCompR_mapPrim H litNat ts ε c]
      cases evalCompRPrim H litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩; dsimp only [Option.bind]
          rw [show REnv.cons sc ε.toREnv = (REnvP.cons sc ε).toREnv from rfl,
            evalCompR_mapPrim H litNat ts1 (.cons sc ε) k]
  | _, _, ts, ε, .ite b c d => by
      dsimp only [mapComp, evalCompR, evalCompRPrim, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε b]
      cases evalExprRPq litNat ts ε b with
      | none => rfl
      | some pb =>
          rcases pb with ⟨sb, wb, ts1⟩; dsimp only [Option.bind]
          rw [evalCompR_mapPrim H litNat ts1 ε c]
          cases evalCompRPrim H litNat ts1 ε c with
          | none => rfl
          | some pc =>
              rcases pc with ⟨sc, wc, ts2⟩; dsimp only [Option.bind]
              rw [evalCompR_mapPrim H litNat ts2 ε d]
              cases evalCompRPrim H litNat ts2 ε d with
              | none => rfl
              | some pd => rcases pd with ⟨sd, wd, ts3⟩; cases sb <;> rfl
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [mapComp, evalCompR, evalCompRPrim, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, ae⟩, we, ts1⟩; dsimp only [Option.bind]
          rw [evalCompR_mapPrim H litNat ts1 ε n]
          cases evalCompRPrim H litNat ts1 ε n with
          | none => rfl
          | some pn =>
              rcases pn with ⟨sn, wn, ts2⟩; dsimp only [Option.bind]
              rw [show REnv.cons ae ε.toREnv = (REnvP.cons ae ε).toREnv from rfl,
                evalCompR_mapPrim H litNat ts2 (.cons ae ε) s]
              cases evalCompRPrim H litNat ts2 (.cons ae ε) s with
              | none => rfl
              | some ps => rcases ps with ⟨ss, ws, ts3⟩; cases tg <;> rfl
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [mapComp, evalCompR, evalCompRPrim, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, al, ar⟩, we, ts1⟩; dsimp only [Option.bind]
          rw [show REnv.cons al ε.toREnv = (REnvP.cons al ε).toREnv from rfl,
            evalCompR_mapPrim H litNat ts1 (.cons al ε) l]
          cases evalCompRPrim H litNat ts1 (.cons al ε) l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨sl, wl, ts2⟩; dsimp only [Option.bind]
              rw [show REnv.cons ar ε.toREnv = (REnvP.cons ar ε).toREnv from rfl,
                evalCompR_mapPrim H litNat ts2 (.cons ar ε) r]
              cases evalCompRPrim H litNat ts2 (.cons ar ε) r with
              | none => rfl
              | some pr => rcases pr with ⟨sr, wr, ts3⟩; cases tg <;> rfl
  | _, _, ts, ε, .iter _ e bd => by
      dsimp only [mapComp, evalCompR, evalCompRPrim, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε e]
          cases evalExprRPq litNat ts0 ε e with
          | none => rfl
          | some pe =>
              rcases pe with ⟨se, we, ts1⟩; dsimp only [Option.bind]
              have hB : ∀ x, evalCompR pqAuthPrimIface H litNat ts1 (.cons x ε.toREnv) (mapComp tlAuthPrim bd) =
                  evalCompRPrim H litNat ts1 (.cons x ε) bd := fun x =>
                evalCompR_mapPrim H litNat ts1 (.cons x ε) bd
              rw [hB se]
              cases evalCompRPrim H litNat ts1 (.cons se ε) bd with
              | none => rfl
              | some pb1 =>
                  rcases pb1 with ⟨sb1, wb1, ts2⟩; dsimp only [Option.bind]
                  by_cases h1 : RShp.le _ sb1 se = true
                  · simp only [h1, ↓reduceIte]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    rw [hB (RShp.join _ se sb1)]
                    cases evalCompRPrim H litNat ts1 (.cons (RShp.join _ se sb1) ε) bd with
                    | none => rfl
                    | some pb2 =>
                        rcases pb2 with ⟨sb2, wb2, ts3⟩; dsimp only [Option.bind]
                        by_cases h2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte, REnvP.noI_toREnv]
                          cases ε.noI with
                          | false => rfl
                          | true => simp only [↓reduceIte]; rw [hB (RShp.bumpI 2 _ (RShp.join _ se sb1))]
  | _, _, ts, ε, .findM _ l p | _, _, ts, ε, .anyM _ l p | _, _, ts, ε, .mapM _ l p => by
      dsimp only [mapComp, evalCompR, evalCompRPrim, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩; dsimp only [Option.bind]
              rw [show REnv.cons sl ε.toREnv = (REnvP.cons sl ε).toREnv from rfl,
                evalCompR_mapPrim H litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .consumeFirstM _ l p mk => by
      dsimp only [mapComp, evalCompR, evalCompRPrim, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩; dsimp only [Option.bind]
              have hP : ∀ x, evalCompR pqAuthPrimIface H litNat ts1 (.cons x ε.toREnv) (mapComp tlAuthPrim p) =
                  evalCompRPrim H litNat ts1 (.cons x ε) p := fun x =>
                evalCompR_mapPrim H litNat ts1 (.cons x ε) p
              rw [hP sl]
              cases evalCompRPrim H litNat ts1 (.cons sl ε) p with
              | none => rfl
              | some pp =>
                  rcases pp with ⟨sp, wp, ts2⟩; dsimp only [Option.bind]
                  have hM : ∀ x, evalExprR litNat ts2 (.cons x ε.toREnv) (mapExpr mk) =
                      evalExprRPq litNat ts2 (.cons x ε) mk := fun x =>
                    evalExprR_mapExpr litNat ts2 (.cons x ε) mk
                  rw [hM sl]
                  cases evalExprRPq litNat ts2 (.cons sl ε) mk with
                  | none => rfl
                  | some pm =>
                      rcases pm with ⟨sm, wm, ts3⟩; dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sm sl = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hP (RShp.join _ sl sm)]
                        cases evalCompRPrim H litNat ts1 (.cons (RShp.join _ sl sm) ε) p with
                        | none => rfl
                        | some pp2 => rcases pp2 with ⟨sp2, wp2, ts4⟩; dsimp only [Option.bind]; rw [hM (RShp.join _ sl sm)]
  | _, _, ts, ε, .foldM _ l z f => by
      dsimp only [mapComp, evalCompR, evalCompRPrim, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩; dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε z]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩; dsimp only [Option.bind]
                  have hF : ∀ x, evalCompR pqAuthPrimIface H litNat ts2 (.cons sl (.cons x ε.toREnv)) (mapComp tlAuthPrim f) =
                      evalCompRPrim H litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalCompR_mapPrim H litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalCompRPrim H litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩; dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalCompRPrim H litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩; dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              rw [show (REnv.cons sl ε.toREnv).noI = (REnvP.cons sl ε).noI from
                                REnvP.noI_toREnv (.cons sl ε)]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true => simp only [↓reduceIte]; rw [hF (RShp.bumpI 2 _ (RShp.join _ sz sf1))]

end PqEvalDirect

section FastShcrEval

open PqAuthRegimeDomain (LinB)
open PqAuthRegimePrim (authAtomicSmpEval linLeAtMaxM authPTagBitCap authPTagWorstOut authPTagShortOut authPTagHonestOut)
open PqAuthRegimeExpr (exprLoopCaps popTag evalExprR)
open PqAuthRegimeArms (exprLitsLeB compLitsLeBI)
open PqAuthRegimeComp (RIfHooks)
open _root_.SignalPqxdh.LegacyCosted (PSamp)
open _root_.ReductionDsl (Iface)

private def bAnd (a b : Bool) : Bool := match a with | false => false | true => b
private theorem bAnd_eq (a b : Bool) : bAnd a b = (a && b) := by cases a <;> rfl
private theorem bAnd2_eq {a1 a2 b1 b2 : Bool} (h1 : a1 = b1) (h2 : a2 = b2) :
    bAnd a1 a2 = (b1 && b2) :=
  (bAnd_eq a1 a2).trans (congrArg₂ (· && ·) h1 h2)
private def bGuard {α : Type} (c : Bool) (x : α) : Option α := match c with | false => none | true => some x

open _root_.SignalPqxdh.LegacyCosted (PSamp PTag pqPrimIface pqSig pqxdhOps)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag WorkP pqOpEval)

private abbrev PT := Ty pqSig

@[reducible] private noncomputable def LShp (t : PT) : Type :=
  @Ty.rec pqSig (fun _ => Type)
    (fun s => match s with | .bytes _ => LinB | .u32 => Unit)
    Unit BoolAbs NatB (fun _ r => OptTag × r) (fun _ _ r1 r2 => r1 × r2)
    (fun _ _ r1 r2 => SumTag × r1 × r2) (fun _ r => NatB × r) (fun _ r => r) t

private noncomputable def lToR (t : PT) : LShp t → RShp (embedTy t) :=
  @Ty.rec pqSig (fun t => LShp t → RShp (embedTy t))
    (fun s => match s with | .bytes _ => id | .u32 => id) id id id
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (a.1, r a.2)) (fun _ r => r) t

private noncomputable def lOfR (t : PT) : RShp (embedTy t) → LShp t :=
  @Ty.rec pqSig (fun t => RShp (embedTy t) → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id id
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (a.1, r a.2)) (fun _ r => r) t

private theorem lToR_ofR (t : PT) (s : RShp (embedTy t)) : lToR t (lOfR t s) = s := by
  induction t with
  | base s0 => cases s0 <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih s.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1) (ih2 s.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1) (ih2 s.2.2))
  | list _ ih => exact Prod.ext rfl (ih s.2)
  | tbl _ ih => exact ih s

private theorem lOfR_toR (t : PT) (a : LShp t) : lOfR t (lToR t a) = a := by
  induction t with
  | base s0 => cases s0 <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private noncomputable def lBot (t : PT) : LShp t :=
  @Ty.rec pqSig LShp
    (fun s => match s with | .bytes _ => LinB.const 0 | .u32 => ()) () BoolAbs.bot (NatB.const 0)
    (fun _ r => (OptTag.bot, r)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2)) (fun _ r => (NatB.const 0, r)) (fun _ r => r) t

private theorem lBot_toR (t : PT) : lToR t (lBot t) = RShp.bot (embedTy t) := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl ih
  | prod _ _ ih1 ih2 => exact Prod.ext ih1 ih2
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext ih1 ih2)
  | list _ ih => exact Prod.ext rfl ih
  | tbl _ ih => exact ih

private noncomputable def lBumpI (k : ℕ) (t : PT) : LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id (NatB.bumpI k)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (NatB.bumpI k a.1, r a.2)) (fun _ r => r) t

private theorem lBumpI_toR (k : ℕ) (t : PT) (a : LShp t) :
    lToR t (lBumpI k t a) = RShp.bumpI k (embedTy t) (lToR t a) := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private noncomputable def lCollapseI (tg : FuelTag) (t : PT) : LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id (FuelTag.collapseI tg)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (FuelTag.collapseI tg a.1, r a.2)) (fun _ r => r) t

private theorem lCollapseI_toR (tg : FuelTag) (t : PT) (a : LShp t) :
    lToR t (lCollapseI tg t a) = RShp.collapseI tg (embedTy t) (lToR t a) := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private def fMax (a b : ℕ) : ℕ := match Nat.ble a b with | true => b | false => a
private def fMin (a b : ℕ) : ℕ := match Nat.ble a b with | true => a | false => b

private theorem fMax_eq (a b : ℕ) : fMax a b = max a b := by
  unfold fMax; by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; exact (Nat.max_eq_right h).symm
  · have hf : Nat.ble a b = false := by cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h
    rw [hf]; exact (Nat.max_eq_left (Nat.le_of_not_ge h)).symm

private theorem fMin_eq (a b : ℕ) : fMin a b = min a b := by
  unfold fMin; by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; exact (Nat.min_eq_left h).symm
  · have hf : Nat.ble a b = false := by cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h
    rw [hf]; exact (Nat.min_eq_right (Nat.le_of_not_ge h)).symm

private def fLinAdd (a b : LinB) : LinB := ⟨Nat.add a.c b.c, Nat.add a.aM b.aM⟩
private def fNatAdd (a b : NatB) : NatB := ⟨Nat.add a.c b.c, Nat.add a.aI b.aI, Nat.add a.aN b.aN⟩
private def fNatSmul (k : ℕ) (a : NatB) : NatB := ⟨Nat.mul k a.c, Nat.mul k a.aI, Nat.mul k a.aN⟩
private def fWorkAdd (a b : WorkP) : WorkP :=
  ⟨Nat.add a.c0 b.c0, Nat.add a.cM b.cM, Nat.add a.cOn b.cOn, Nat.add a.cOnM b.cOnM,
   Nat.add a.cOn2 b.cOn2, Nat.add a.cRo b.cRo, Nat.add a.cRoM b.cRoM, Nat.add a.cCap b.cCap,
   Nat.add a.cCapM b.cCapM⟩
private def fWorkSmul (k : ℕ) (a : WorkP) : WorkP :=
  ⟨Nat.mul k a.c0, Nat.mul k a.cM, Nat.mul k a.cOn, Nat.mul k a.cOnM,
   Nat.mul k a.cOn2, Nat.mul k a.cRo, Nat.mul k a.cRoM, Nat.mul k a.cCap, Nat.mul k a.cCapM⟩
private theorem fWorkAdd_eq (a b : WorkP) : fWorkAdd a b = a.add b := rfl
private theorem fWorkSmul_eq (k : ℕ) (a : WorkP) : fWorkSmul k a = a.smul k := rfl

private theorem beq0_iff (a : ℕ) : (Nat.beq a 0 = true) ↔ a = 0 := Nat.beq_eq.to_iff
private theorem fLe_raw (a b : ℕ) : (Nat.ble a b = true) ↔ a ≤ b := Nat.ble_eq.to_iff
private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem matchBool_eq_if {α : Type} (c : Bool) (t e : α) :
    (match c with | true => t | false => e) = (if c = true then t else e) := by cases c <;> rfl
private theorem matchBool_none {α : Type} (c : Bool) (t : Option α) :
    (match c with | false => none | true => t) = (if c = true then t else none) := by cases c <;> rfl
private theorem matchBool_and (a b : Bool) : (match a with | true => b | false => false) = (a && b) := by
  cases a <;> rfl
private theorem matchBool_and' (a b : Bool) : (match a with | false => false | true => b) = (a && b) := by
  cases a <;> rfl
private theorem matchBool_and_true (a b : Bool) :
    ((match a with | true => b | false => false) = true) ↔ (a = true ∧ b = true) := by cases a <;> simp
private theorem matchBool_and_true' (a b : Bool) :
    ((match a with | false => false | true => b) = true) ↔ (a = true ∧ b = true) := by cases a <;> simp
private theorem matchBool_or_true (a b : Bool) :
    ((match a with | true => true | false => b) = true) ↔ (a = true ∨ b = true) := by cases a <;> simp
private theorem optGuard2 {α : Type} (b1 b2 : Bool) (v : α) :
    (match b1 with | false => none | true => match b2 with | false => none | true => some v) =
    (if b1 = true then if b2 = true then some v else none else none) := by cases b1 <;> cases b2 <;> rfl
private theorem optGuard3 {α : Type} (b1 b2 b3 : Bool) (v : α) :
    (match b1 with | false => none | true => match b2 with | false => none | true => match b3 with | false => none | true => some v) =
    (if b1 = true then if (b2 && b3) = true then some v else none else none) := by
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

private def fLinJoinCond (a b : LinB) : Bool :=
  match Nat.beq a.aM 0 with
  | true => Nat.ble (Nat.add b.c (Nat.mul 1048576 b.aM)) a.c
  | false => false

private def fLinJoin (a b : LinB) : LinB :=
  match fLinJoinCond a b with
  | true => a
  | false => match fLinJoinCond b a with | true => b | false => ⟨fMax a.c b.c, fMax a.aM b.aM⟩

private theorem fLinJoinCond_eq (a b : LinB) :
    fLinJoinCond a b = decide (a.aM = 0 ∧ b.c + b.aM * 2 ^ 20 ≤ a.c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinJoinCond, matchBool_and_true, beq0_iff, fLe_raw, nat_add_eq, nat_mul_eq,
    Nat.mul_comm 1048576 b.aM, decide_eq_true_eq, show (2 : ℕ) ^ 20 = 1048576 from rfl]

private theorem fLinJoin_eq (a b : LinB) : fLinJoin a b = a.join b := by
  unfold fLinJoin LinB.join
  rw [fLinJoinCond_eq, fLinJoinCond_eq, fMax_eq, fMax_eq]
  by_cases h1 : a.aM = 0 ∧ b.c + b.aM * 2 ^ 20 ≤ a.c
  · rw [decide_eq_true h1]; exact (ite_eq_left_iff.mpr fun hc => absurd h1 hc).symm
  · rw [decide_eq_false h1]
    refine Eq.trans ?_ (ite_eq_right_iff.mpr fun hc => absurd hc h1).symm
    by_cases h2 : b.aM = 0 ∧ a.c + a.aM * 2 ^ 20 ≤ b.c
    · rw [decide_eq_true h2]; exact (ite_eq_left_iff.mpr fun hc => absurd h2 hc).symm
    · rw [decide_eq_false h2]; exact (ite_eq_right_iff.mpr fun hc => absurd hc h2).symm

private def fLinLe (a b : LinB) : Bool :=
  match Nat.ble a.c b.c with | true => Nat.ble a.aM b.aM | false => false

private theorem fLinLe_eq (a b : LinB) : fLinLe a b = a.le b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinLe, LinB.le, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq]

private def fLinPick (a b : LinB) : LinB :=
  match Nat.ble (Nat.add a.aM 1) b.aM with
  | true => a
  | false => match Nat.ble (Nat.add b.aM 1) a.aM with
      | true => b
      | false => match Nat.ble a.c b.c with | true => a | false => b

private theorem fLinPick_eq (a b : LinB) : fLinPick a b = a.pick b := by
  unfold fLinPick LinB.pick; simp only [matchBool_eq_if, fLe_raw, nat_add_eq]
  split_ifs <;> first | rfl | omega

private def fLinFitsOk (b : LinB) : Bool :=
  match Nat.ble b.c 16777216 with | true => Nat.ble b.aM 16 | false => false

private theorem fLinFitsOk_eq (b : LinB) : fLinFitsOk b = b.fitsOk := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinFitsOk, LinB.fitsOk, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq,
    show (2 : ℕ) ^ 24 = 16777216 from rfl]

private def fNatJoin (a b : NatB) : NatB := ⟨fMax a.c b.c, fMax a.aI b.aI, fMax a.aN b.aN⟩
private theorem fNatJoin_eq (a b : NatB) : fNatJoin a b = a.join b := by
  unfold fNatJoin NatB.join; simp only [fMax_eq]

private def fNatLe (a b : NatB) : Bool :=
  match Nat.ble a.c b.c with
  | true => match Nat.ble a.aI b.aI with | true => Nat.ble a.aN b.aN | false => false
  | false => false

private theorem fNatLe_eq (a b : NatB) : fNatLe a b = a.le b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatLe, NatB.le, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq, and_assoc]

private def fNatLeStep (a b : NatB) : Bool :=
  match Nat.ble a.c (Nat.add b.c b.aI) with
  | true => match Nat.ble a.aI b.aI with | true => Nat.ble a.aN b.aN | false => false
  | false => false

private theorem fNatLeStep_eq (a b : NatB) : fNatLeStep a b = a.leStep b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatLeStep, NatB.leStep, matchBool_and_true, Bool.and_eq_true, fLe_raw, nat_add_eq,
    decide_eq_true_eq, and_assoc]

private def fNatBumpDiff (s a : NatB) : NatB :=
  match fNatLe s a with
  | true => a
  | false => ⟨a.c, Nat.add a.aI (fMin 2 (fMax 1 (Nat.sub s.c a.c))), a.aN⟩

private theorem fNatBumpDiff_eq (s a : NatB) : fNatBumpDiff s a = NatB.bumpDiff s a := by
  unfold fNatBumpDiff NatB.bumpDiff NatB.bumpI; rw [fNatLe_eq, fMin_eq, fMax_eq]; cases s.le a <;> rfl

private def fNatFitsOk (b : NatB) : Bool :=
  match (match Nat.beq b.aI 0 with
    | true => match Nat.beq b.aN 0 with
      | true => Nat.ble (Nat.add b.c 1) 18446744073709551616
      | false => false
    | false => false) with
  | true => true
  | false =>
      match Nat.ble b.c 8589934592 with
      | true => match Nat.ble b.aI 5000 with | true => Nat.ble b.aN 10000 | false => false
      | false => false

private theorem fNatFitsOk_eq (b : NatB) : fNatFitsOk b = b.fitsOk := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatFitsOk, NatB.fitsOk, matchBool_or_true, matchBool_and_true, Bool.or_eq_true,
    Bool.and_eq_true, beq0_iff, fLe_raw, nat_add_eq, decide_eq_true_eq,
    show (2 : ℕ) ^ 64 = 18446744073709551616 from rfl,
    show (2 : ℕ) ^ 33 = 8589934592 from rfl]
  omega

private def fWorkJoin (a b : WorkP) : WorkP :=
  ⟨fMax a.c0 b.c0, fMax a.cM b.cM, fMax a.cOn b.cOn, fMax a.cOnM b.cOnM, fMax a.cOn2 b.cOn2,
   fMax a.cRo b.cRo, fMax a.cRoM b.cRoM, fMax a.cCap b.cCap, fMax a.cCapM b.cCapM⟩

private theorem fWorkJoin_eq (a b : WorkP) : fWorkJoin a b = a.join b := by
  unfold fWorkJoin WorkP.join; simp only [fMax_eq]

private def fWorkMulTag : FuelTag → WorkP → Option WorkP
  | .const k, p => some (fWorkSmul k p)
  | .kOn m c, p =>
      match Nat.beq p.cOnM 0 with
      | false => none
      | true =>
        match Nat.beq p.cOn2 0 with
        | false => none
        | true =>
          match Nat.beq p.cRo 0 with
          | false => none
          | true =>
            match Nat.beq p.cRoM 0 with
            | false => none
            | true =>
              match Nat.beq p.cCap 0 with
              | false => none
              | true =>
                match Nat.beq p.cCapM 0 with
                | false => none
                | true =>
                  some (fWorkAdd (fWorkSmul c p) ⟨0, 0, Nat.mul m p.c0, Nat.mul m p.cM, Nat.mul m p.cOn, 0, 0, 0, 0⟩)
  | .kRo m c, p =>
      match Nat.beq p.cOn 0 with
      | false => none
      | true =>
        match Nat.beq p.cOnM 0 with
        | false => none
        | true =>
          match Nat.beq p.cOn2 0 with
          | false => none
          | true =>
            match Nat.beq p.cRo 0 with
            | false => none
            | true =>
              match Nat.beq p.cRoM 0 with
              | false => none
              | true =>
                match Nat.beq p.cCap 0 with
                | false => none
                | true =>
                  match Nat.beq p.cCapM 0 with
                  | false => none
                  | true =>
                    some (fWorkAdd (fWorkSmul c p) ⟨0, 0, 0, 0, 0, Nat.mul m p.c0, Nat.mul m p.cM, 0, 0⟩)
  | .kCap, p =>
      match Nat.beq p.cOn 0 with
      | false => none
      | true =>
        match Nat.beq p.cOnM 0 with
        | false => none
        | true =>
          match Nat.beq p.cOn2 0 with
          | false => none
          | true =>
            match Nat.beq p.cRo 0 with
            | false => none
            | true =>
              match Nat.beq p.cRoM 0 with
              | false => none
              | true =>
                match Nat.beq p.cCap 0 with
                | false => none
                | true =>
                  match Nat.beq p.cCapM 0 with
                  | false => none
                  | true =>
                    some ⟨0, 0, 0, 0, 0, 0, 0, p.c0, p.cM⟩

private theorem fWorkMulTag_eq (tg : FuelTag) (p : WorkP) : fWorkMulTag tg p = WorkP.mulTag tg p := by
  cases tg with
  | const k => rfl
  | kOn m c | kRo m c =>
      unfold fWorkMulTag WorkP.mulTag
      simp only [matchBool_none, beq0_iff, fWorkAdd_eq, fWorkSmul_eq]
      split_ifs <;> first | rfl | (exfalso; simp_all)
  | kCap =>
      unfold fWorkMulTag WorkP.mulTag
      simp only [matchBool_none, beq0_iff]
      split_ifs <;> first | rfl | (exfalso; simp_all)

private def fPbIo (s : LinB) : LinB :=
  ⟨Nat.add (Nat.div (Nat.add s.c 62) 32) 1, Nat.div (Nat.add s.aM 31) 32⟩

private noncomputable def fLegOpEval :
    (o : pqxdhOps.Op) → LShp (pqxdhOps.dom o) → Option (LShp (pqxdhOps.cod o) × WorkP)
  | .inl (.lit w v), _ =>
      let n := v.length
      match Nat.ble n 36 with
      | false => none
      | true =>
        match Nat.ble n 16777216 with
        | false => none
        | true =>
          let ib := fPbIo ⟨n, 0⟩
          match fLinFitsOk ib with
          | false => none
          | true =>
            some (⟨n, 0⟩, ⟨Nat.add (Nat.mul 1377 (Nat.add w.val n)) (Nat.mul 1377 (Nat.add 1 ib.c)),
              Nat.mul 1377 ib.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.cat _ _), (a, b) =>
      let s' := fLinAdd a b
      match fLinFitsOk s' with
      | false => none
      | true =>
        let ia1 := fPbIo a; let ia2 := fPbIo b; let ib := fPbIo s'
        match fLinFitsOk ⟨Nat.add (Nat.add 1 ia1.c) ia2.c, Nat.add ia1.aM ia2.aM⟩ with
        | false => none
        | true =>
          match fLinFitsOk ib with
          | false => none
          | true =>
            some (s', ⟨Nat.add (Nat.mul 38 s'.c) 66, Nat.mul 38 s'.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.cons _ _), a =>
      let s' : LinB := ⟨Nat.add a.c 1, a.aM⟩
      match fLinFitsOk s' with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with
        | false => none
        | true =>
          match fLinFitsOk (fPbIo s') with
          | false => none
          | true =>
            some (s', ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.widen _ _), a =>
      match fLinFitsOk a with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with | false => none | true => some (a, ⟨6, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.takeK _ k), a =>
      let s' : LinB := ⟨k.val, 0⟩
      match fLinFitsOk s' with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with
        | false => none
        | true =>
          match fLinFitsOk (fPbIo s') with
          | false => none
          | true =>
            some (s', ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.take w), (_, a) =>
      match fLinFitsOk a with
      | false => none
      | true =>
        let ia0 := fPbIo a; let ia : LinB := ⟨Nat.add 2 ia0.c, ia0.aM⟩
        match fLinFitsOk ia with
        | false => none
        | true =>
          match fLinFitsOk ia0 with
          | false => none
          | true =>
            some (a, ⟨Nat.add (Nat.mul 1377 (Nat.add w.val 1)) (Nat.mul 1377 (Nat.add ia.c ia0.c)),
              Nat.mul 1377 (Nat.add ia.aM ia0.aM), 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.drop _), (_, a) =>
      match fLinFitsOk a with
      | false => none
      | true =>
        let ia0 := fPbIo a
        match fLinFitsOk ⟨Nat.add 2 ia0.c, ia0.aM⟩ with
        | false => none
        | true =>
          match fLinFitsOk ia0 with
          | false => none
          | true =>
            some (a, ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.len _), a =>
      let s' : NatB := ⟨Nat.add a.c (Nat.mul 1048576 a.aM), 0, 0⟩
      match fNatFitsOk s' with
      | false => none
      | true =>
        match fLinFitsOk (fPbIo a) with | false => none | true => some (s', ⟨13, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.eq _ _), (a, b) =>
      let ia1 := fPbIo a; let ia2 := fPbIo b
      match fLinFitsOk ⟨Nat.add (Nat.add 1 ia1.c) ia2.c, Nat.add ia1.aM ia2.aM⟩ with
      | false => none
      | true =>
        let p := fLinPick a b
        some (BoolAbs.top, ⟨Nat.mul 139 (Nat.add (Nat.div p.c 64) 2), Nat.mul 3 p.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl .varint, _ => some (⟨193, 0⟩, ⟨26163, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr (.lit _), _ => some ((), ⟨4131, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .ofNat, _ => some ((), ⟨16, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .toNat, _ => some (⟨4294967295, 0, 0⟩, ⟨46818, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .eq, _ => some (BoolAbs.top, ⟨6885, 0, 0, 0, 0, 0, 0, 0, 0⟩)

private theorem optMap_id_of {α : Type} {x y : Option α} (h : x = y) : x.map id = y := by
  cases x <;> exact h

private theorem optMap_id_apply {α β : Type} {f : α → Option β} {x : Option β} {a : α}
    (h : x = f a) : x.map id = f a := by
  cases x <;> exact h

private theorem some_eq_ite_true {α : Type} {c : Bool} (hc : c = true) (v : α) :
    some v = (if c = true then some v else none) := by
  rw [hc]; rfl

private theorem match1_eq_ite {α : Type} {b c : Bool} (h : b = c) {v w : α} (hv : v = w) :
    (match (generalizing := false) b with | false => none | true => some v) = (if c = true then some w else none) := by
  subst h; subst hv; cases b <;> rfl

private theorem match1t_eq_ite {α : Type} {b c : Bool} (h : b = c) {v w : α} (hv : v = w) :
    (match (generalizing := false) b with | true => some v | false => none) = (if c = true then some w else none) := by
  subst h; subst hv; cases b <;> rfl

private theorem match2_eq_ite {α : Type} {b1 b2 c1 c2 : Bool} (h1 : b1 = c1) (h2 : b2 = c2) {v w : α} (hv : v = w) :
    (match (generalizing := false) b1 with | false => none | true => match (generalizing := false) b2 with | false => none | true => some v) =
    (if (c1 && c2) = true then some w else none) := by
  subst h1; subst h2; subst hv; cases b1 <;> cases b2 <;> rfl

private theorem match2_ite2 {α : Type} {b1 b2 c1 c2 : Bool} (h1 : b1 = c1) (h2 : b2 = c2) (v : α) :
    (match (generalizing := false) b1 with | false => none | true => match (generalizing := false) b2 with | false => none | true => some v) =
    (if c1 = true then if c2 = true then some v else none else none) := by
  subst h1; subst h2; cases b1 <;> cases b2 <;> rfl

private theorem match3_eq_ite {α : Type} {b1 b2 b3 c1 c2 c3 : Bool}
    (h1 : b1 = c1) (h2 : b2 = c2) (h3 : b3 = c3) (v : α) :
    (match (generalizing := false) b1 with | false => none | true => match (generalizing := false) b2 with | false => none | true => match (generalizing := false) b3 with | false => none | true => some v) =
    (if c1 = true then if (c2 && c3) = true then some v else none else none) := by
  subst h1; subst h2; subst h3; cases b1 <;> cases b2 <;> cases b3 <;> rfl

private theorem fLegOpEval_eq (o : pqxdhOps.Op) (a : LShp (pqxdhOps.dom o)) :
    (fLegOpEval o a).map (fun r => (lToR _ r.1, r.2)) = evalPqOp o (lToR _ a) := by
  have hFit1 : LinB.fitsOk ⟨1, 0⟩ = true := by rw [← fLinFitsOk_eq]; rfl
  rcases o with o | o
  · cases o with
    | lit w v =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthExtraOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqLitK, LinB.const, WorkP.lin,
          pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
          bind, Option.bind, Bool.or_false]
        have h0 : fPbIo ⟨v.length, 0⟩ = ⟨(v.length + 62) / 32 + 1, 0⟩ := by unfold fPbIo; simp [nat_div_eq]
        have h1 : Nat.ble v.length 36 = decide (v.length ≤ 36) := by
          apply Bool.eq_iff_iff.mpr; simp only [Nat.ble_eq, decide_eq_true_eq]
        have h2 : Nat.ble v.length 16777216 = LinB.fitsOk ⟨v.length, 0⟩ := by
          rw [← fLinFitsOk_eq]; unfold fLinFitsOk; cases Nat.ble v.length 16777216 <;> rfl
        have h4 : (0 + 31) / 32 = 0 := rfl
        simp only [fLinFitsOk_eq, h0, h1, h2, hFit1, h4, nat_add_eq, nat_mul_eq, Bool.or_false, Bool.true_and]
        cases decide (v.length ≤ 36) <;> cases LinB.fitsOk ⟨v.length, 0⟩ <;>
          cases LinB.fitsOk ⟨(v.length + 62) / 32 + 1, 0⟩ <;> rfl
    | cat m n =>
        refine optMap_id_apply (f := evalPqOp (.inl (.cat m n))) (a := a) ?_
        rcases a with ⟨⟨ac, am⟩, ⟨bc, bm⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin, LinB.add, fLinAdd,
          bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | cons b w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.cons b w))) (a := a) ?_
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | widen w d =>
        refine optMap_id_apply (f := evalPqOp (.inl (.widen w d))) (a := a) ?_
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.const, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_div_eq, Bool.true_or, ↓reduceIte, Bool.and_self]
        exact match2_ite2 rfl rfl _
    | takeK w k =>
        refine optMap_id_apply (f := evalPqOp (.inl (.takeK w k))) (a := a) ?_
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, LinB.const, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | take w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.take w))) (a := a) ?_
        rcases a with ⟨_, ⟨ac, am⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin,
          pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
          bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Nat.zero_add, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | drop w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.drop w))) (a := a) ?_
        rcases a with ⟨_, ⟨ac, am⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Nat.zero_add, Bool.true_or, ↓reduceIte]
        exact match3_eq_ite rfl rfl rfl _
    | len w =>
        refine optMap_id_apply (f := evalPqOp (.inl (.len w))) (a := a) ?_
        have hOp : Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB (.pbytesLen w) = true := by
          simp [Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
            Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB]
        have hOut : PqAuthRegimeDomain.pqOpOut (.pbytesLen w) a = some ⟨Nat.add a.c (Nat.mul 1048576 a.aM), 0, 0⟩ := by
          dsimp only [PqAuthRegimeDomain.pqOpOut, NatB.const]; congr 1; congr 1
          have hpow : (2 : ℕ) ^ 20 = 1048576 := by norm_num
          rw [Nat.mul_comm a.aM (2 ^ 20), hpow]; rfl
        dsimp only [fLegOpEval, evalPqOp]
        unfold pqOpEval
        rw [hOp, hOut]
        dsimp only [bind, Option.bind, ↓reduceIte, RShp.capsOk, PqAuthRegimeDomain.ioCapR,
          PqAuthRegimeDomain.baseIoCap, PqAuthRegimeDomain.pqOpWork, WorkP.const]
        have hIo : fLinFitsOk (fPbIo a) = (LinB.fitsOk (fPbIo a) && LinB.fitsOk ⟨1, 0⟩) := by
          rw [fLinFitsOk_eq, hFit1, Bool.and_true]
        exact match2_ite2 (fNatFitsOk_eq _) hIo _
    | eq m n =>
        refine optMap_id_apply (f := evalPqOp (.inl (.eq m n))) (a := a) ?_
        rcases a with ⟨⟨ac, am⟩, ⟨bc, bm⟩⟩
        dsimp only [fLegOpEval, evalPqOp, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin, bind, Option.bind]
        simp only [fLinFitsOk_eq, fLinPick_eq, fPbIo, hFit1, nat_add_eq, nat_mul_eq, nat_div_eq,
          Bool.true_or, ↓reduceIte, Bool.and_true]
        exact match1_eq_ite rfl rfl
    | varint =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthExtraOpB,
          LinB.const, WorkP.const, bind, Option.bind]
        simp only [← fLinFitsOk_eq]; rfl
  · cases o with
    | lit _ | ofNat | eq =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.const, bind, Option.bind]
        simp only [← fLinFitsOk_eq]; rfl
    | toNat =>
        dsimp only [fLegOpEval, evalPqOp, lToR, id, pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, NatB.const, WorkP.const, bind, Option.bind]
        simp only [← fNatFitsOk_eq, ← fLinFitsOk_eq]; rfl

private noncomputable def FEnv : List PT → Type
  | [] => Unit
  | t :: Γ => LShp t × FEnv Γ

private noncomputable def fEnvGet {Γ : List PT} {t : PT} (v : Var Γ t) : FEnv Γ → LShp t :=
  @Var.rec pqSig (fun Γ t _ => FEnv Γ → LShp t) (fun ε => ε.1) (fun _ r ε => r ε.2) Γ t v

private theorem lToR_bool (x : BoolAbs) : lToR .bool x = x := rfl
private theorem lToR_opt (a : PT) (x : LShp (.opt a)) : lToR (.opt a) x = (x.1, lToR a x.2) := rfl
private theorem lToR_prod (a b : PT) (x : LShp (.prod a b)) : lToR (.prod a b) x = (lToR a x.1, lToR b x.2) := rfl
private theorem lToR_sum (a b : PT) (x : LShp (.sum a b)) : lToR (.sum a b) x = (x.1, lToR a x.2.1, lToR b x.2.2) := rfl
private theorem lToR_list (a : PT) (x : LShp (.list a)) : lToR (.list a) x = (x.1, lToR a x.2) := rfl
private theorem lToR_tbl (a : PT) (x : LShp (.tbl a)) : lToR (.tbl a) x = lToR a x := rfl

private noncomputable def fEnvOfREnvP : ∀ {Γ : List PT}, REnvP Γ → FEnv Γ
  | [], .nil => ()
  | t :: _, .cons a ε => (lOfR t a, fEnvOfREnvP ε)

private theorem fEnvOfREnvP_cons {Γ : List PT} {t : PT} (x : LShp t) (ε : REnvP Γ) :
    (x, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR t x) ε) :=
  Prod.ext (lOfR_toR t x).symm rfl

private theorem fEnvGet_ofREnvP : ∀ {Γ : List PT} {t : PT} (ε : REnvP Γ) (v : Var Γ t),
    lToR t (fEnvGet v (fEnvOfREnvP ε)) = ε.get v
  | _ :: _, _, .cons a _, .zero => lToR_ofR _ a
  | _ :: _, _, .cons _ ε, .succ v => by
      dsimp only [fEnvGet, fEnvOfREnvP, REnvP.get]; exact fEnvGet_ofREnvP ε v

private noncomputable def lJoinF (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => fLinJoin | .u32 => fun _ _ => ())
    (fun _ _ => ()) BoolAbs.join fNatJoin
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (fNatJoin a.1 b.1, r a.2 b.2)) (fun _ r => r) t

private theorem lJoinF_toR (t : PT) (a b : LShp t) :
    lToR t (lJoinF t a b) = RShp.join (embedTy t) (lToR t a) (lToR t b) := by
  induction t with
  | base s => cases s with | bytes _ => exact fLinJoin_eq a b | u32 => rfl
  | unit | bool => rfl
  | nat => exact fNatJoin_eq a b
  | opt _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))
  | list _ ih => exact Prod.ext (fNatJoin_eq a.1 b.1) (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private noncomputable def lLeF (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => fLinLe | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB fNatLe
    (fun _ r a b => match PqAuthRegimeDomain.optLeB a.1 b.1 with | true => r a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match r1 a.1 b.1 with | true => r2 a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match PqAuthRegimeDomain.sumLeB a.1 b.1 with
      | true => match r1 a.2.1 b.2.1 with | true => r2 a.2.2 b.2.2 | false => false
      | false => false)
    (fun _ r a b => match fNatLe a.1 b.1 with | true => r a.2 b.2 | false => false) (fun _ r => r) t

private theorem lLeF_toR (t : PT) (a b : LShp t) :
    lLeF t a b = RShp.le (embedTy t) (lToR t a) (lToR t b) := by
  induction t with
  | base s => cases s with | bytes _ => exact fLinLe_eq a b | u32 => rfl
  | unit | bool => rfl
  | nat => exact fNatLe_eq a b
  | opt _ ih => exact (matchBool_and _ _).trans (congrArg _ (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      rw [show lLeF _ a b = (PqAuthRegimeDomain.sumLeB a.1 b.1 && (lLeF _ a.2.1 b.2.1 && lLeF _ a.2.2 b.2.2)) by
        dsimp only [lLeF]; rw [matchBool_and, matchBool_and]]
      rw [ih1, ih2]; simp only [RShp.le, lToR, embedTy, Bool.and_assoc]
  | list _ ih => exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (fNatLe_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

private noncomputable def lLeStepF (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => fLinLe | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB fNatLeStep
    (fun _ r a b => match PqAuthRegimeDomain.optLeB a.1 b.1 with | true => r a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match r1 a.1 b.1 with | true => r2 a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match PqAuthRegimeDomain.sumLeB a.1 b.1 with
      | true => match r1 a.2.1 b.2.1 with | true => r2 a.2.2 b.2.2 | false => false
      | false => false)
    (fun _ r a b => match fNatLeStep a.1 b.1 with | true => r a.2 b.2 | false => false) (fun _ r => r) t

private theorem lLeStepF_toR (t : PT) (a b : LShp t) :
    lLeStepF t a b = RShp.leStep (embedTy t) (lToR t a) (lToR t b) := by
  induction t with
  | base s => cases s with | bytes _ => exact fLinLe_eq a b | u32 => rfl
  | unit | bool => rfl
  | nat => exact fNatLeStep_eq a b
  | opt _ ih => exact (matchBool_and _ _).trans (congrArg _ (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      rw [show lLeStepF _ a b = (PqAuthRegimeDomain.sumLeB a.1 b.1 && (lLeStepF _ a.2.1 b.2.1 && lLeStepF _ a.2.2 b.2.2)) by
        dsimp only [lLeStepF]; rw [matchBool_and, matchBool_and]]
      rw [ih1, ih2]; simp only [RShp.leStep, lToR, embedTy, Bool.and_assoc]
  | list _ ih => exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (fNatLeStep_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

private noncomputable def lBumpDiffF (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => fun _ a => a | .u32 => fun _ a => a)
    (fun _ a => a) (fun _ a => a) fNatBumpDiff
    (fun _ r s a => (a.1, r s.2 a.2)) (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (fNatBumpDiff s.1 a.1, r s.2 a.2)) (fun _ r => r) t

private theorem lBumpDiffF_toR (t : PT) (s a : LShp t) :
    lToR t (lBumpDiffF t s a) = RShp.bumpDiff (embedTy t) (lToR t s) (lToR t a) := by
  induction t with
  | base s0 => cases s0 <;> rfl
  | unit | bool => rfl
  | nat => exact fNatBumpDiff_eq s a
  | opt _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1 a.1) (ih2 s.2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1 a.2.1) (ih2 s.2.2 a.2.2))
  | list _ ih => exact Prod.ext (fNatBumpDiff_eq s.1 a.1) (ih s.2 a.2)
  | tbl _ ih => exact ih s a

private noncomputable def lNoI (t : PT) : LShp t → Bool :=
  @Ty.rec pqSig (fun t => LShp t → Bool)
    (fun _ _ => true) (fun _ => true) (fun _ => true) (fun a => Nat.beq a.aI 0)
    (fun _ r a => r a.2)
    (fun _ _ r1 r2 a => match r1 a.1 with | true => r2 a.2 | false => false)
    (fun _ _ r1 r2 a => match r1 a.2.1 with | true => r2 a.2.2 | false => false)
    (fun _ r a => match Nat.beq a.1.aI 0 with | true => r a.2 | false => false) (fun _ r => r) t

private noncomputable def fEnvNoI : ∀ {Γ : List PT}, FEnv Γ → Bool
  | [], _ => true
  | t :: _, (a, ε) => match lNoI t a with | true => fEnvNoI ε | false => false

private theorem lNoI_toR (t : PT) (a : LShp t) :
    lNoI t a = RShp.le (embedTy t) (lToR t a) (RShp.collapseI (.const 0) (embedTy t) (lToR t a)) := by
  rw [← lCollapseI_toR, ← lLeF_toR]
  induction t with
  | base s =>
      cases s with
      | bytes _ =>
          dsimp only [lNoI, lLeF, lCollapseI, id]; symm; rw [fLinLe_eq]
          simp only [LinB.le, le_refl, decide_true, Bool.and_self]
      | u32 => rfl
  | unit => rfl
  | bool => cases a <;> rfl
  | nat =>
      dsimp only [lNoI, lLeF]; apply Bool.eq_iff_iff.mpr
      simp only [lCollapseI, FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]; omega
  | opt _ ih =>
      have h : PqAuthRegimeDomain.optLeB a.1 a.1 = true := by cases a.1 <;> rfl
      dsimp only [lNoI, lLeF, lCollapseI]; rw [h]; exact ih a.2
  | prod _ _ ih1 ih2 =>
      exact (matchBool_and _ _).trans ((congrArg₂ (· && ·) (ih1 a.1) (ih2 a.2)).trans (matchBool_and _ _).symm)
  | sum _ _ ih1 ih2 =>
      have h : PqAuthRegimeDomain.sumLeB a.1 a.1 = true := by cases a.1 <;> rfl
      dsimp only [lNoI, lLeF, lCollapseI]; rw [h]
      exact (matchBool_and _ _).trans ((congrArg₂ (· && ·) (ih1 a.2.1) (ih2 a.2.2)).trans (matchBool_and _ _).symm)
  | list _ ih =>
      have h : Nat.beq a.1.aI 0 = fNatLe a.1 (FuelTag.collapseI (.const 0) a.1) := by
        apply Bool.eq_iff_iff.mpr
        simp only [FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]; omega
      exact (matchBool_and _ _).trans ((congrArg₂ (· && ·) h (ih a.2)).trans (matchBool_and _ _).symm)
  | tbl _ ih => exact ih a

private theorem fEnvNoI_ofREnvP : ∀ {Γ : List PT} (ε : REnvP Γ), fEnvNoI (fEnvOfREnvP ε) = ε.noI
  | [], .nil => rfl
  | t :: _, .cons a ε => by
      change (match lNoI t (lOfR t a) with | true => fEnvNoI (fEnvOfREnvP ε) | false => false) = _
      rw [matchBool_and, lNoI_toR, lToR_ofR, fEnvNoI_ofREnvP ε]; rfl

private def optB {α β : Type} : Option α → (α → Option β) → Option β
  | none, _ => none
  | some a, f => f a

private def bIf {α : Type} : Bool → α → α → α
  | true, t, _ => t
  | false, _, e => e

private theorem optB_map_eq_bind {α β γ δ : Type} (fα : α → γ) (fβ : β → δ)
    (x : Option α) (y : Option γ) (h : x.map fα = y)
    (k₁ : α → Option β) (k₂ : γ → Option δ) (hk : ∀ a, (k₁ a).map fβ = k₂ (fα a)) :
    (optB x k₁).map fβ = (y >>= k₂) := by
  subst h; cases x with | none => rfl | some a => exact hk a

private theorem bIf_map_eq_ite {α β : Type} (f : α → β) {c1 c2 : Bool} (hc : c1 = c2)
    {t1 : Option α} {t2 : Option β} (ht : t1.map f = t2)
    {e1 : Option α} {e2 : Option β} (he : e1.map f = e2) :
    (bIf c1 t1 e1).map f = (if c2 = true then t2 else e2) := by
  subst hc; subst ht; subst he; cases c1 <;> rfl

private noncomputable def evalLegExprFast (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) : List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Expr.rec pqSig pqxdhOps
    (fun Γ t _ => List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun v ts ε => some (fEnvGet v ε, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ =>
      some (bIf litNat (bIf (Nat.ble k 1024) ⟨k, 0, 0⟩ NatB.ofN) NatB.ofN, WorkP.zero, ts))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      let s := fNatAdd ra.1 rb.1
      bIf (fNatFitsOk s) (some (s, fWorkAdd ra.2.1 rb.2.1, rb.2.2)) none)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (ra.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa ts ε => optB (fa ts ε) fun ra =>
      let s := fNatSmul 1024 ra.1
      bIf (fNatFitsOk s) (some (s, ra.2.1, ra.2.2)) none)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (BoolAbs.not ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.and ra.1 rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun {_ t} _ _ _ fc fa fb ts ε => optB (fc ts ε) fun rc => optB (fa rc.2.2 ε) fun ra =>
      optB (fb ra.2.2 ε) fun rb => match rc.1 with
        | BoolAbs.bot => some (lBot t, rc.2.1, rb.2.2)
        | _ => some (lJoinF t ra.1 rb.1, fWorkAdd rc.2.1 (fWorkJoin ra.2.1 rb.2.1), rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some ((ra.1, rb.1), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.1, ra.2.1, ra.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.2, ra.2.1, ra.2.2))
    (fun {_ _ u} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inl, ra.1, lBot u), ra.2.1, ra.2.2))
    (fun {_ t _} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inr, lBot t, ra.1), ra.2.1, ra.2.2))
    (fun {_ t} ts _ => some ((.none, lBot t), WorkP.zero, ts))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some ((OptTag.some, ra.1), ra.2.1, ra.2.2))
    (fun {_ _ u} _ _ _ fe fn fs ts ε => optB (fe ts ε) fun re => optB (fn re.2.2 ε) fun rn =>
      optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (lBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (lJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr ts ε => optB (fe ts ε) fun re => optB (fl re.2.2 (re.1.2.1, ε)) fun rl =>
      optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (lBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (lJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 (ra.1, ε)) fun rb =>
      some (rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun o _ fa ts ε => optB (fa ts ε) fun ra => optB (fLegOpEval o ra.1) fun ro =>
      some (ro.1, fWorkAdd ra.2.1 ro.2, ra.2.2))
    (fun {_ t} ts _ => some ((⟨0, 0, 0⟩, lBot t), WorkP.zero, ts))
    (fun {_ t} _ _ fx fl ts ε => optB (fx ts ε) fun rx => optB (fl rx.2.2 ε) fun rl =>
      let ll' : NatB := ⟨Nat.add rl.1.1.c 1, rl.1.1.aI, rl.1.1.aN⟩
      bIf (fNatFitsOk ll') (some ((ll', lJoinF t rx.1 rl.1.2), fWorkAdd rx.2.1 rl.2.1, rl.2.2)) none)
    (fun _ fl ts ε => optB (fl ts ε) fun rl => some (rl.1.1, rl.2.1, rl.2.2))
    (fun _ _ fn fl ts ε => optB (fn ts ε) fun rn => optB (fl rn.2.2 ε) fun rl =>
      some (rl.1, fWorkAdd rn.2.1 rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fa ts0 ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
          some ((tg.toNatB, lJoinF t ra.1.2 rb.1.2), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (ff rl.2.2 (rl.1.2, ε)) fun rf =>
          optB (fWorkMulTag tg rf.2.1) fun wt => some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ _ u} _ _ _ _ fl fz ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fz rl.2.2 ε) fun rz =>
          optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
            bIf (lLeF u rf1.1 rz.1)
              (optB (fWorkMulTag tg rf1.2.1) fun wt => some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
              (let inv0 := lJoinF u rz.1 rf1.1
               optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                 bIf (lLeF u rf2.1 inv0)
                   (optB (fWorkMulTag tg rf2.2.1) fun wt => some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                   (bIf (fEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                     (let invI := lBumpDiffF u rf2.1 inv0
                      optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                        bIf (lLeStepF u rf3.1 invI)
                          (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                            some (lCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                          none)
                     none)))
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      some (rm.1, fWorkAdd rm.2.1 ri.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fv ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      optB (fv ri.2.2 ε) fun rv => some (lJoinF t rm.1 rv.1, fWorkAdd (fWorkAdd rm.2.1 ri.2.1) rv.2.1, rv.2.2))
    Γ t e

private theorem evalLegExprFast_eq_pq (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) (ts : List FuelTag) (ε : REnvP Γ) :
    (evalLegExprFast litNat e ts (fEnvOfREnvP ε)).map (fun r => (lToR t r.1, r.2)) =
      evalExprRPq litNat ts ε e := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (fEnvGet_ofREnvP ε v)
  | unit | bool _ => rfl
  | none => exact congrArg (fun x => some ((OptTag.none, x), WorkP.zero, ts)) (lBot_toR _)
  | nil => exact congrArg (fun x => some ((NatB.const 0, x), WorkP.zero, ts)) (lBot_toR _)
  | nat k =>
      dsimp only [evalLegExprFast, evalExprRPq, Option.map, lToR, id]
      cases litNat
      · rfl
      · by_cases h : k ≤ 1024
        · simp only [bIf, Nat.ble_eq.mpr h, h, ↓reduceIte, NatB.const]
        · have hf : k.ble 1024 = false := by cases hb : k.ble 1024; rfl; exact absurd (Nat.ble_eq.mp hb) h
          simp only [bIf, hf, h, ↓reduceIte]
  | divK _ _ ih | modK _ _ ih | tconst _ ih => exact ih ts ε
  | not _ ih | fst _ ih | snd _ ih | some _ ih | len _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun _ => rfl
  | inl _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun _ => by simp only [Option.map, lToR_sum, lBot_toR]
  | inr _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun _ => by simp only [Option.map, lToR_sum, lBot_toR]
  | mulK _ _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun ⟨sa, _, _⟩ =>
        bIf_map_eq_ite _ (fNatFitsOk_eq (sa.smul 1024)) rfl rfl
  | op o _ ih =>
      exact optB_map_eq_bind _ _ _ _ (ih ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (fLegOpEval_eq o sa) _ _ fun _ => rfl
  | add _ _ iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (iha ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun ⟨sb, _, _⟩ =>
          bIf_map_eq_ite _ (fNatFitsOk_eq (sa.add sb)) rfl rfl
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (iha ts ε) _ _ fun _ =>
        optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun _ => rfl
  | letE _ _ iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (iha ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (by rw [show (sa, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sa) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihb _ (.cons (lToR _ sa) ε)) _ _ fun _ => rfl
  | cons _ _ ihx ihl =>
      exact optB_map_eq_bind _ _ _ _ (ihx ts ε) _ _ fun ⟨sx, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihl _ ε) _ _ fun ⟨⟨ll, sl⟩, _, _⟩ => by
          have hll : (⟨Nat.add ll.c 1, ll.aI, ll.aN⟩ : NatB) = ll.add (NatB.const 1) := by
            dsimp only [NatB.add, NatB.const]; simp only [nat_add_eq, Nat.add_zero]
          dsimp only [evalLegExprFast, evalExprRPq, lToR_list]
          rw [hll]
          exact bIf_map_eq_ite _ (fNatFitsOk_eq (ll.add (NatB.const 1)))
            (by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]) rfl
  | ite _ _ _ ihc iha ihb =>
      exact optB_map_eq_bind _ _ _ _ (ihc ts ε) _ _ fun ⟨sc, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (iha _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun _ => by
            cases sc <;> simp only [Option.map, lToR_bool, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact optB_map_eq_bind _ _ _ _ (ihe ts ε) _ _ fun ⟨⟨tg, ae⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihn _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (ae, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ ae) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihs _ (.cons (lToR _ ae) ε)) _ _ fun _ => by
            cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum _ _ _ ihe ihl ihr =>
      exact optB_map_eq_bind _ _ _ _ (ihe ts ε) _ _ fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (by rw [show (al, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ al) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihl _ (.cons (lToR _ al) ε)) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (ar, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ ar) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihr _ (.cons (lToR _ ar) ε)) _ _ fun _ => by
            cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | appendL _ _ _ iha ihb =>
      cases ts with
      | nil => rfl
      | cons _ ts0 =>
        exact optB_map_eq_bind _ _ _ _ (iha ts0 ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihb _ ε) _ _ fun _ => by
            simp only [Option.map, lToR_list, lJoinF_toR, fWorkAdd_eq]; rfl
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_map_eq_bind _ _ _ _ (ihl ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (sl, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sl) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihp _ (.cons (lToR _ sl) ε)) _ _ fun ⟨_, wp, _⟩ =>
            optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wp) _ _ fun _ => rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have hcons : ∀ {a b} (x : LShp a) (y : LShp b),
            (x, y, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) (.cons (lToR _ y) ε)) := by
          intro _ _ x y; exact Prod.ext (lOfR_toR _ x).symm (fEnvOfREnvP_cons y ε)
        exact optB_map_eq_bind _ _ _ _ (ihl ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _ (ihz _ ε) _ _ fun ⟨sz, _, ts2⟩ => by
            have hih1 := ihf ts2 (.cons (lToR _ sl) (.cons (lToR _ sz) ε))
            rw [← hcons] at hih1
            refine optB_map_eq_bind _ _ _ _ hih1 _ _ fun ⟨sf1, wf1, _⟩ => by
              refine bIf_map_eq_ite _ (lLeF_toR _ sf1 sz) ?_ ?_
              · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf1) _ _ fun _ => rfl
              · have hih2 := ihf ts2 (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε))
                rw [show fEnvOfREnvP (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε)) =
                    (sl, lJoinF _ sz sf1, fEnvOfREnvP ε) by rw [← lJoinF_toR, ← hcons]] at hih2
                refine optB_map_eq_bind _ _ _ _ hih2 _ _ fun ⟨sf2, wf2, _⟩ => by
                  refine bIf_map_eq_ite _ ((lLeF_toR _ sf2 (lJoinF _ sz sf1)).trans (congrArg (RShp.le _ _) (lJoinF_toR _ sz sf1))) ?_ ?_
                  · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf2) _ _
                      fun _ => by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]; rfl
                  · refine bIf_map_eq_ite _ (by rw [show (sl, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sl) ε) by
                        exact fEnvOfREnvP_cons _ ε]; exact fEnvNoI_ofREnvP (.cons (lToR _ sl) ε)) ?_ rfl
                    have hih3 := ihf ts2 (.cons (lToR _ sl) (.cons (RShp.bumpDiff _ (lToR _ sf2) (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε))
                    rw [show fEnvOfREnvP (.cons (lToR _ sl) (.cons (RShp.bumpDiff _ (lToR _ sf2) (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε)) =
                        (sl, lBumpDiffF _ sf2 (lJoinF _ sz sf1), fEnvOfREnvP ε) by rw [← lJoinF_toR, ← lBumpDiffF_toR, ← hcons]] at hih3
                    refine optB_map_eq_bind _ _ _ _ hih3 _ _ fun ⟨sf3, wf3, _⟩ => by
                      refine bIf_map_eq_ite _ ((lLeStepF_toR _ sf3 (lBumpDiffF _ sf2 (lJoinF _ sz sf1))).trans
                        (congrArg (RShp.leStep _ _) ((lBumpDiffF_toR _ sf2 _).trans (congrArg (RShp.bumpDiff _ _) (lJoinF_toR _ sz sf1))))) ?_ rfl
                      exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf3) _ _
                        fun _ => by simp only [Option.map, lCollapseI_toR, lBumpDiffF_toR, lJoinF_toR, fWorkAdd_eq]; rfl
  | tset _ _ _ ihm ihi ihv =>
      exact optB_map_eq_bind _ _ _ _ (ihm ts ε) _ _ fun _ =>
        optB_map_eq_bind _ _ _ _ (ihi _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihv _ ε) _ _ fun _ => by
            simp only [Option.map, lToR_tbl, lJoinF_toR, fWorkAdd_eq]; rfl

private noncomputable def legSmpEval : (s : PSamp) → Option (LShp s.ty × WorkP)
  | .bool => some (BoolAbs.top, WorkP.const 6)
  | .index _ => some (NatB.ofN, WorkP.const 6)
  | .bytes32 => some (LinB.const 32, WorkP.const 1442)
  | .random64 => some (LinB.const 64, WorkP.const 5382)
  | .drKey96 => some ((LinB.const 32, (LinB.const 32, LinB.const 32)), WorkP.const 4326)
  | .msgKeys80 => some ((LinB.const 32, (LinB.const 32, LinB.const 16)), WorkP.const 60724)

private theorem legSmpEval_eq (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (s : PSamp) :
    (legSmpEval s).map (fun r => (lToR s.ty r.1, r.2)) = evalSampPrim H s := by
  rcases H with ⟨smp, qry⟩; dsimp only at hSmp; subst hSmp; cases s <;> krfl

private noncomputable def evalShcrCompFast
    (qryEval : (g : pqPrimIface.Tag) → LShp (pqPrimIface.dom g) → Option (LShp (pqPrimIface.cod g) × WorkP))
    (litNat : Bool) {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Comp.rec pqSig _ _ pqxdhOps pqPrimIface
    (fun Γ t _ => List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun e ts ε => evalLegExprFast litNat e ts ε)
    (fun _ _ fc fk ts ε => optB (fc ts ε) fun rc => optB (fk rc.2.2 (rc.1, ε)) fun rk =>
      some (rk.1, fWorkAdd rc.2.1 rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd ts ε => optB (evalLegExprFast litNat b ts ε) fun rb =>
      optB (fc rb.2.2 ε) fun rc => optB (fd rc.2.2 ε) fun rd => match rb.1 with
        | BoolAbs.bot => some (lBot t, rb.2.1, rd.2.2)
        | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
        | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
        | BoolAbs.top => some (lJoinF t rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2))
    (fun {_ _ u} e _ _ fn fs ts ε => optB (evalLegExprFast litNat e ts ε) fun re =>
      optB (fn re.2.2 ε) fun rn => optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (lBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (lJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} e _ _ fl fr ts ε => optB (evalLegExprFast litNat e ts ε) fun re =>
      optB (fl re.2.2 (re.1.2.1, ε)) fun rl => optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (lBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (lJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun s _ ts _ => optB (legSmpEval s) fun rs => some (rs.1, rs.2, ts))
    (fun g e ts ε => optB (evalLegExprFast litNat e ts ε) fun re => optB (qryEval g re.1) fun rq =>
      some (rq.1, fWorkAdd re.2.1 rq.2, re.2.2))
    (fun {_ t} _ e _ fbd ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat e ts0 ε) fun re =>
          optB (fbd re.2.2 (re.1, ε)) fun rb1 =>
            bIf (lLeF t rb1.1 re.1)
              (optB (fWorkMulTag tg rb1.2.1) fun wt => some (re.1, fWorkAdd re.2.1 wt, rb1.2.2))
              (let inv0 := lJoinF t re.1 rb1.1
               optB (fbd re.2.2 (inv0, ε)) fun rb2 =>
                 bIf (lLeF t rb2.1 inv0)
                   (optB (fWorkMulTag tg rb2.2.1) fun wt => some (inv0, fWorkAdd re.2.1 wt, rb1.2.2))
                   (bIf (fEnvNoI ε)
                     (let invI := lBumpI 2 t inv0
                      optB (fbd re.2.2 (invI, ε)) fun rb3 =>
                        bIf (lLeStepF t rb3.1 invI)
                          (optB (fWorkMulTag tg rb3.2.1) fun wt =>
                            some (lCollapseI tg t invI, fWorkAdd re.2.1 wt, rb1.2.2))
                          none)
                     none)))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (ff rl.2.2 (rl.1.2, ε)) fun rf => optB (fWorkMulTag tg rf.2.1) fun wt =>
            some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ t} _ l _ mk fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (evalLegExprFast litNat mk rp.2.2 (rl.1.2, ε)) fun rm =>
            bIf (lLeF t rm.1 rl.1.2)
              (optB (fWorkMulTag tg (fWorkAdd rp.2.1 rm.2.1)) fun wt =>
                some ((BoolAbs.top, (rl.1.1, rl.1.2)), fWorkAdd rl.2.1 wt, rm.2.2))
              (let sj := lJoinF t rl.1.2 rm.1
               optB (fp rl.2.2 (sj, ε)) fun rp2 =>
                 optB (evalLegExprFast litNat mk rp.2.2 (sj, ε)) fun rm2 =>
                   bIf (lLeF t rm2.1 sj)
                     (optB (fWorkMulTag tg (fWorkAdd rp2.2.1 rm2.2.1)) fun wt =>
                       some ((BoolAbs.top, (rl.1.1, sj)), fWorkAdd rl.2.1 wt, rm.2.2))
                     none))
    (fun {_ _ u} _ l z _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (evalLegExprFast litNat z rl.2.2 ε) fun rz =>
            optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
              bIf (lLeF u rf1.1 rz.1)
                (optB (fWorkMulTag tg rf1.2.1) fun wt =>
                  some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                (let inv0 := lJoinF u rz.1 rf1.1
                 optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                   bIf (lLeF u rf2.1 inv0)
                     (optB (fWorkMulTag tg rf2.2.1) fun wt =>
                       some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                     (bIf (fEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                       (let invI := lBumpI 2 u inv0
                        optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                          bIf (lLeStepF u rf3.1 invI)
                            (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                              some (lCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                            none)
                       none)))
    Γ t c

private theorem evalShcrCompFast_eq (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval)
    (qryEval : (g : pqPrimIface.Tag) → LShp (pqPrimIface.dom g) → Option (LShp (pqPrimIface.cod g) × WorkP))
    (hQry : ∀ g a, (qryEval g a).map (fun r => (lToR _ r.1, r.2)) = evalQryPrim H g (lToR _ a))
    (litNat : Bool) {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t)
    (ts : List FuelTag) (ε : REnvP Γ) :
    (evalShcrCompFast qryEval litNat c ts (fEnvOfREnvP ε)).map (fun r => (lToR t r.1, r.2)) =
      evalCompRPrim H litNat ts ε c := by
  induction c generalizing ts with
  | ret e => exact evalLegExprFast_eq_pq litNat e ts ε
  | sample s _ =>
      exact optB_map_eq_bind _ _ _ _ (legSmpEval_eq H hSmp s) _ _ fun _ => rfl
  | query g e =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts ε) _ _ fun ⟨se, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (hQry g se) _ _ fun _ => rfl
  | bind _ _ ihc ihk =>
      exact optB_map_eq_bind _ _ _ _ (ihc ts ε) _ _ fun ⟨sc, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (by rw [show (sc, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sc) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihk _ (.cons (lToR _ sc) ε)) _ _ fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat b ts ε) _ _ fun ⟨sb, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihc _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (ihd _ ε) _ _ fun _ => by
            cases sb <;> simp only [Option.map, lToR_bool, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt e _ _ ihn ihs =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts ε) _ _ fun ⟨⟨tg, ae⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (ihn _ ε) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (ae, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ ae) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihs _ (.cons (lToR _ ae) ε)) _ _ fun _ => by
            cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum e _ _ ihl ihr =>
      exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts ε) _ _ fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_map_eq_bind _ _ _ _ (by rw [show (al, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ al) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihl _ (.cons (lToR _ al) ε)) _ _ fun _ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (ar, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ ar) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihr _ (.cons (lToR _ ar) ε)) _ _ fun _ => by
            cases tg <;> simp only [Option.map, lBot_toR, lJoinF_toR, fWorkJoin_eq, fWorkAdd_eq]
  | iter _ e _ ihb =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have h1 : ∀ {a} (x : LShp a), (x, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) ε) := by
          intro _ x; exact fEnvOfREnvP_cons x ε
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat e ts0 ε) _ _ fun ⟨se, _, ts1⟩ =>
          optB_map_eq_bind _ _ _ _ (by rw [h1]; exact ihb ts1 (.cons (lToR _ se) ε)) _ _ fun ⟨sb1, wb1, _⟩ => by
            refine bIf_map_eq_ite _ (lLeF_toR _ sb1 se) ?_ ?_
            · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wb1) _ _ fun _ => rfl
            · refine optB_map_eq_bind _ _ _ _ (by rw [h1, lJoinF_toR]; exact ihb ts1 (.cons (RShp.join _ (lToR _ se) (lToR _ sb1)) ε)) _ _
                fun ⟨sb2, wb2, _⟩ => by
                  refine bIf_map_eq_ite _ (by rw [← lJoinF_toR]; exact lLeF_toR _ sb2 (lJoinF _ se sb1)) ?_ ?_
                  · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wb2) _ _
                      fun _ => by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]; rfl
                  · refine bIf_map_eq_ite _ (fEnvNoI_ofREnvP ε) ?_ rfl
                    refine optB_map_eq_bind _ _ _ _
                      (by rw [h1, lBumpI_toR, lJoinF_toR]; exact ihb ts1 (.cons (RShp.bumpI 2 _ (RShp.join _ (lToR _ se) (lToR _ sb1))) ε)) _ _
                      fun ⟨sb3, wb3, _⟩ => by
                        refine bIf_map_eq_ite _ (by rw [← lJoinF_toR, ← lBumpI_toR]; exact lLeStepF_toR _ sb3 (lBumpI 2 _ (lJoinF _ se sb1))) ?_ rfl
                        exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wb3) _ _
                          fun _ => by simp only [Option.map, lCollapseI_toR, lBumpI_toR, lJoinF_toR, fWorkAdd_eq]; rfl
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _ (by rw [show (sl, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sl) ε) by exact fEnvOfREnvP_cons _ ε]; exact ihp _ (.cons (lToR _ sl) ε)) _ _ fun ⟨_, wp, _⟩ =>
            optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wp) _ _ fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have h1 : ∀ {a} (x : LShp a), (x, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) ε) := by
          intro _ x; exact fEnvOfREnvP_cons x ε
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          optB_map_eq_bind _ _ _ _ (by rw [h1]; exact ihp ts1 (.cons (lToR _ sl) ε)) _ _ fun ⟨_, wp, ts2⟩ =>
            optB_map_eq_bind _ _ _ _ (by rw [h1]; exact evalLegExprFast_eq_pq litNat mk ts2 (.cons (lToR _ sl) ε)) _ _
              fun ⟨sm, wm, _⟩ => by
                refine bIf_map_eq_ite _ (lLeF_toR _ sm sl) ?_ ?_
                · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg (wp.add wm)) _ _ fun _ => rfl
                · refine optB_map_eq_bind _ _ _ _ (by rw [h1, lJoinF_toR]; exact ihp ts1 (.cons (RShp.join _ (lToR _ sl) (lToR _ sm)) ε)) _ _
                    fun ⟨_, wp2, _⟩ =>
                      optB_map_eq_bind _ _ _ _ (by rw [h1, lJoinF_toR]; exact evalLegExprFast_eq_pq litNat mk ts2 (.cons (RShp.join _ (lToR _ sl) (lToR _ sm)) ε)) _ _
                        fun ⟨sm2, wm2, _⟩ => by
                          refine bIf_map_eq_ite _ ((lLeF_toR _ sm2 (lJoinF _ sl sm)).trans (congrArg (RShp.le _ _) (lJoinF_toR _ sl sm))) ?_ rfl
                          exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg (wp2.add wm2)) _ _
                            fun _ => by simp only [Option.map, lToR_prod, lToR_bool, lToR_list, lJoinF_toR, fWorkAdd_eq]; rfl
  | foldM _ l z _ ihf =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        have hcons : ∀ {a b} (x : LShp a) (y : LShp b),
            (x, y, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ x) (.cons (lToR _ y) ε)) := by
          intro _ _ x y; exact Prod.ext (lOfR_toR _ x).symm (fEnvOfREnvP_cons y ε)
        exact optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_map_eq_bind _ _ _ _ (evalLegExprFast_eq_pq litNat z _ ε) _ _ fun ⟨sz, _, ts2⟩ => by
            have hih1 := ihf ts2 (.cons (lToR _ sl) (.cons (lToR _ sz) ε))
            rw [← hcons] at hih1
            refine optB_map_eq_bind _ _ _ _ hih1 _ _ fun ⟨sf1, wf1, _⟩ => by
              refine bIf_map_eq_ite _ (lLeF_toR _ sf1 sz) ?_ ?_
              · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf1) _ _ fun _ => rfl
              · have hih2 := ihf ts2 (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε))
                rw [show fEnvOfREnvP (.cons (lToR _ sl) (.cons (RShp.join _ (lToR _ sz) (lToR _ sf1)) ε)) =
                    (sl, lJoinF _ sz sf1, fEnvOfREnvP ε) by rw [← lJoinF_toR, ← hcons]] at hih2
                refine optB_map_eq_bind _ _ _ _ hih2 _ _ fun ⟨sf2, wf2, _⟩ => by
                  refine bIf_map_eq_ite _ ((lLeF_toR _ sf2 (lJoinF _ sz sf1)).trans (congrArg (RShp.le _ _) (lJoinF_toR _ sz sf1))) ?_ ?_
                  · exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf2) _ _
                      fun _ => by simp only [Option.map, lJoinF_toR, fWorkAdd_eq]; rfl
                  · refine bIf_map_eq_ite _ (by rw [show (sl, fEnvOfREnvP ε) = fEnvOfREnvP (.cons (lToR _ sl) ε) by
                        exact fEnvOfREnvP_cons _ ε]; exact fEnvNoI_ofREnvP (.cons (lToR _ sl) ε)) ?_ rfl
                    have hih3 := ihf ts2 (.cons (lToR _ sl) (.cons (RShp.bumpI 2 _ (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε))
                    rw [show fEnvOfREnvP (.cons (lToR _ sl) (.cons (RShp.bumpI 2 _ (RShp.join _ (lToR _ sz) (lToR _ sf1))) ε)) =
                        (sl, lBumpI 2 _ (lJoinF _ sz sf1), fEnvOfREnvP ε) by rw [← lJoinF_toR, ← lBumpI_toR, ← hcons]] at hih3
                    refine optB_map_eq_bind _ _ _ _ hih3 _ _ fun ⟨sf3, wf3, _⟩ => by
                      refine bIf_map_eq_ite _ ((lLeStepF_toR _ sf3 (lBumpI 2 _ (lJoinF _ sz sf1))).trans
                        (congrArg (RShp.leStep _ _) ((lBumpI_toR 2 _ _).trans (congrArg (RShp.bumpI 2 _) (lJoinF_toR _ sz sf1))))) ?_ rfl
                      exact optB_map_eq_bind id _ _ _ (by simp only [Option.map_id_fun, id_eq]; exact fWorkMulTag_eq tg wf3) _ _
                        fun _ => by simp only [Option.map, lCollapseI_toR, lBumpI_toR, lJoinF_toR, fWorkAdd_eq]; rfl

private def fLinLeAtMaxM (B : ℕ) (b : LinB) : Bool := Nat.ble (Nat.add b.c (Nat.mul 116508 b.aM)) B

private theorem fLinLeAtMaxM_eq (B : ℕ) (b : LinB) :
    fLinLeAtMaxM B b = linLeAtMaxM B b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinLeAtMaxM, linLeAtMaxM, fLe_raw, nat_add_eq, nat_mul_eq,
    Nat.mul_comm 116508 b.aM, decide_eq_true_eq]



private noncomputable def fAuthPrimQryDom :
    (t : _root_.SignalPqxdh.LegacyCosted.PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP)
  | .x25519, (a1, a2) =>
      let b := authPTagBitCap (.inl .x25519) (a1, a2)
      bGuard (bAnd (fLinFitsOk a1) (fLinFitsOk a2)) (authPTagWorstOut (.inl .x25519),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inl .x25519) + 192 + 14326) (49 * b.aM))
  | .x25519Base, a =>
      let b := authPTagBitCap (.inl .x25519Base) a
      bGuard (fLinFitsOk a) (authPTagWorstOut (.inl .x25519Base),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inl .x25519Base) + 192 + 14326) (49 * b.aM))
  | .pow8, a =>
      let b := authPTagBitCap (.inl .pow8) a
      bGuard (fLinFitsOk a) (authPTagWorstOut (.inl .pow8),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inl .pow8) + 192 + 14326) (49 * b.aM))
  | .isCanonical, a =>
      let b := authPTagBitCap (.inl .isCanonical) a
      bGuard (fLinFitsOk a) (authPTagWorstOut (.inl .isCanonical),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inl .isCanonical) + 192 + 14326) (49 * b.aM))
  | .sigPkGen, a =>
      let b := authPTagBitCap (.inl .sigPkGen) a
      bGuard (fLinFitsOk a) (authPTagWorstOut (.inl .sigPkGen),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inl .sigPkGen) + 192 + 14326) (49 * b.aM))
  | .sigSign m, (a1, (a2, a3)) =>
      let b := authPTagBitCap (.inl (.sigSign m)) (a1, (a2, a3))
      bGuard (bAnd (fLinFitsOk a1) (bAnd (fLinFitsOk a2) (fLinFitsOk a3))) (authPTagWorstOut (.inl (.sigSign m)),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inl (.sigSign m)) + 192 + 14326) (49 * b.aM))
  | .sigVerify m, (a1, (a2, a3)) =>
      let b := authPTagBitCap (.inl (.sigVerify m)) (a1, (a2, a3))
      bGuard (bAnd (fLinFitsOk a1) (bAnd (fLinFitsOk a2) (fLinFitsOk a3))) (authPTagWorstOut (.inl (.sigVerify m)),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inl (.sigVerify m)) + 192 + 14326) (49 * b.aM))
  | .kemKeyGen, a =>
      let b := authPTagBitCap (.inl .kemKeyGen) a
      bGuard (fLinFitsOk a) (authPTagWorstOut (.inl .kemKeyGen),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inl .kemKeyGen) + 192 + 14326) (49 * b.aM))
  | .kemEncaps, (a1, a2) =>
      let b := authPTagBitCap (.inl .kemEncaps) (a1, a2)
      bGuard (bAnd (fLinFitsOk a1) (fLinFitsOk a2)) (authPTagWorstOut (.inl .kemEncaps),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inl .kemEncaps) + 192 + 14326) (49 * b.aM))
  | .kemDecaps, (a1, a2) =>
      let b := authPTagBitCap (.inl .kemDecaps) (a1, a2)
      bGuard (bAnd (fLinFitsOk a1) (fLinFitsOk a2)) (authPTagWorstOut (.inl .kemDecaps),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inl .kemDecaps) + 192 + 14326) (49 * b.aM))
  | .hkdfDerive96 w, a =>
      let b := authPTagBitCap (.inl (.hkdfDerive96 w)) a
      bGuard (fLinFitsOk a) (authPTagWorstOut (.inl (.hkdfDerive96 w)),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inl (.hkdfDerive96 w)) + 192 + 14326) (49 * b.aM))
  | .rootCreateChain, (a1, a2) =>
      let b := authPTagBitCap (.inr .rootCreateChain) (a1, a2)
      bGuard (bAnd (fLinFitsOk a1) (fLinFitsOk a2)) (authPTagWorstOut (.inr .rootCreateChain),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inr .rootCreateChain) + 192 + 14326) (49 * b.aM))
  | .chainKdfSeed, a =>
      let b := authPTagBitCap (.inr .chainKdfSeed) a
      bGuard (fLinFitsOk a) (authPTagWorstOut (.inr .chainKdfSeed),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inr .chainKdfSeed) + 192 + 14326) (49 * b.aM))
  | .chainKdfNext, a =>
      let b := authPTagBitCap (.inr .chainKdfNext) a
      bGuard (fLinFitsOk a) (authPTagWorstOut (.inr .chainKdfNext),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inr .chainKdfNext) + 192 + 14326) (49 * b.aM))
  | .spqrInitSend p c, (bk, br) =>
      let b := authPTagBitCap (.inr (.spqrInitSend p c)) (bk, br)
      bGuard (bAnd (bAnd (fLinLeAtMaxM 32 bk) (fLinLeAtMaxM 32 br)) (bAnd (fLinFitsOk bk) (fLinFitsOk br)))
        (authPTagWorstOut (.inr (.spqrInitSend p c)),
          WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inr (.spqrInitSend p c)) + 192 + 14326) (49 * b.aM))
  | .spqrInitRecv p c, (bk, bm) =>
      let b := authPTagBitCap (.inr (.spqrInitRecv p c)) (bk, bm)
      bGuard (bAnd (bAnd (fLinLeAtMaxM 32 bk) (fLinLeAtMaxM 131072 bm)) (bAnd (fLinFitsOk bk) (fLinFitsOk bm)))
        (authPTagWorstOut (.inr (.spqrInitRecv p c)),
          WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inr (.spqrInitRecv p c)) + 192 + 14326) (49 * b.aM))
  | .deriveMsgKeys s, (a1, (a2, a3)) =>
      let b := authPTagBitCap (.inr (.deriveMsgKeys s)) (a1, (a2, a3))
      bGuard (bAnd (fLinFitsOk a1) (fLinFitsOk a3)) (authPTagWorstOut (.inr (.deriveMsgKeys s)),
        WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inr (.deriveMsgKeys s)) + 192 + 14326) (49 * b.aM))
  | .aeadEnc a' m c, ((bk1, (bk2, bk3)), (bad, bpt)) =>
      let b := authPTagBitCap (.inr (.aeadEnc a' m c)) ((bk1, (bk2, bk3)), (bad, bpt))
      bGuard (bAnd (fLinLeAtMaxM 131072 bpt)
          (bAnd (bAnd (fLinFitsOk bk1) (bAnd (fLinFitsOk bk2) (fLinFitsOk bk3))) (bAnd (fLinFitsOk bad) (fLinFitsOk bpt))))
        (authPTagWorstOut (.inr (.aeadEnc a' m c)),
          WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inr (.aeadEnc a' m c)) + 192 + 14326) (49 * b.aM))
  | .aeadDec a' c m, ((bk1, (bk2, bk3)), (bad, bpt)) =>
      let b := authPTagBitCap (.inr (.aeadDec a' c m)) ((bk1, (bk2, bk3)), (bad, bpt))
      bGuard (bAnd (fLinLeAtMaxM 131072 bpt)
          (bAnd (bAnd (fLinFitsOk bk1) (bAnd (fLinFitsOk bk2) (fLinFitsOk bk3))) (bAnd (fLinFitsOk bad) (fLinFitsOk bpt))))
        (authPTagWorstOut (.inr (.aeadDec a' c m)),
          WorkP.lin (49 * b.c + 68 * PqQuerySerG.auAuthPrimCapG PqCanonSimHoles.authAnsCap (.inr (.aeadDec a' c m)) + 192 + 14326) (49 * b.aM))

private noncomputable def fAuthPrimQryShort :
    (t : _root_.SignalPqxdh.LegacyCosted.PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP)
  | .x25519, _ => some (authPTagShortOut (.inl .x25519), WorkP.zero)
  | .x25519Base, _ => some (authPTagShortOut (.inl .x25519Base), WorkP.zero)
  | .pow8, _ => some (authPTagShortOut (.inl .pow8), WorkP.zero)
  | .isCanonical, _ => some (authPTagShortOut (.inl .isCanonical), WorkP.zero)
  | .sigPkGen, _ => some (authPTagShortOut (.inl .sigPkGen), WorkP.zero)
  | .sigSign m, _ => some (authPTagShortOut (.inl (.sigSign m)), WorkP.zero)
  | .sigVerify m, _ => some (authPTagShortOut (.inl (.sigVerify m)), WorkP.zero)
  | .kemKeyGen, _ => some (authPTagShortOut (.inl .kemKeyGen), WorkP.zero)
  | .kemEncaps, _ => some (authPTagShortOut (.inl .kemEncaps), WorkP.zero)
  | .kemDecaps, _ => some (authPTagShortOut (.inl .kemDecaps), WorkP.zero)
  | .hkdfDerive96 w, _ => some (authPTagShortOut (.inl (.hkdfDerive96 w)), WorkP.zero)
  | .rootCreateChain, _ => some (authPTagShortOut (.inr .rootCreateChain), WorkP.zero)
  | .chainKdfSeed, _ => some (authPTagShortOut (.inr .chainKdfSeed), WorkP.zero)
  | .chainKdfNext, _ => some (authPTagShortOut (.inr .chainKdfNext), WorkP.zero)
  | .deriveMsgKeys s, _ => some (authPTagShortOut (.inr (.deriveMsgKeys s)), WorkP.zero)
  | .spqrInitSend p c, (bk, br) =>
      bGuard (bAnd (fLinLeAtMaxM 32 bk) (fLinLeAtMaxM 32 br)) (authPTagShortOut (.inr (.spqrInitSend p c)), WorkP.zero)
  | .spqrInitRecv p c, (bk, bm) =>
      bGuard (bAnd (fLinLeAtMaxM 32 bk) (fLinLeAtMaxM 131072 bm)) (authPTagShortOut (.inr (.spqrInitRecv p c)), WorkP.zero)
  | .aeadEnc a' m c, ((bk1, (bk2, bk3)), (bad, bpt)) =>
      bGuard (bAnd (bAnd (bAnd (bAnd (fLinLeAtMaxM 14563 bk1) (fLinLeAtMaxM 14563 bk2))
        (fLinLeAtMaxM 14563 bk3)) (fLinLeAtMaxM 260000 bad)) (fLinLeAtMaxM 131072 bpt))
        (authPTagShortOut (.inr (.aeadEnc a' m c)), WorkP.zero)
  | .aeadDec a' c m, ((bk1, (bk2, bk3)), (bad, bpt)) =>
      bGuard (bAnd (bAnd (bAnd (bAnd (fLinLeAtMaxM 14563 bk1) (fLinLeAtMaxM 14563 bk2))
        (fLinLeAtMaxM 14563 bk3)) (fLinLeAtMaxM 260000 bad)) (fLinLeAtMaxM 131072 bpt))
        (authPTagShortOut (.inr (.aeadDec a' c m)), WorkP.zero)

private noncomputable def fPrimQryHon :
    (t : _root_.SignalPqxdh.LegacyCosted.PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP)
  | .x25519, _ | .x25519Base, _ | .pow8, _ | .sigPkGen, _
  | .chainKdfSeed, _ | .chainKdfNext, _ => some (LinB.const 32, WorkP.zero)
  | .isCanonical, _ | .sigVerify _, _ => some (BoolAbs.top, WorkP.zero)
  | .sigSign _, _ => some (LinB.const 64, WorkP.zero)
  | .kemKeyGen, _ => some ((LinB.const 1568, LinB.const 3168), WorkP.zero)
  | .kemEncaps, _ => some ((.any, (LinB.const 32, LinB.const 1568)), WorkP.zero)
  | .kemDecaps, (_, bct) =>
      let o := match (match Nat.beq bct.aM 0 with | true => Nat.ble (Nat.add bct.c 1) 1568 | false => false) with
        | true => (.none, LinB.const 0) | false => (.any, LinB.const 32)
      some (o, WorkP.zero)
  | .hkdfDerive96 _, _ => some ((LinB.const 32, (LinB.const 32, LinB.const 32)), WorkP.zero)
  | .rootCreateChain, _ => some ((LinB.const 32, LinB.const 32), WorkP.zero)
  | .deriveMsgKeys _, _ => some ((LinB.const 32, (LinB.const 32, LinB.const 16)), WorkP.zero)
  | .spqrInitSend _ _, (bk, br) =>
      let cap := fLinAdd (LinB.const 8128) (fLinAdd bk br)
      bGuard (fLinFitsOk cap) ((.any, (cap, ((.any, LinB.const 32), cap))), WorkP.zero)
  | .spqrInitRecv _ _, (bk, bm) =>
      let cap := fLinAdd (LinB.const 8160) (fLinAdd bk bm)
      bGuard (fLinFitsOk cap) ((.any, (cap, (.any, LinB.const 32))), WorkP.zero)
  | .aeadEnc _ _ _, (_, (_, bpt)) =>
      let cap := fLinAdd bpt (LinB.const 24)
      bGuard (fLinFitsOk cap) (cap, WorkP.zero)
  | .aeadDec _ _ _, (_, (_, bct)) =>
      bGuard (fLinFitsOk bct) ((.any, bct), WorkP.zero)

private theorem linFitsOk_const_true {c : ℕ} (hc : c ≤ 16777216) : LinB.fitsOk (LinB.const c) = true := by
  rw [← fLinFitsOk_eq]; simp only [fLinFitsOk, LinB.const, matchBool_and_true, fLe_raw]; exact ⟨hc, by omega⟩

private theorem optMap_guard {α β : Type} (f : α → β) {c1 c2 : Bool} (hc : c1 = c2) {x : α} {y : β} (hxy : f x = y) :
    (bGuard c1 x).map f = if c2 = true then some y else none := by
  subst hc; subst hxy; cases c1 <;> rfl

private theorem fSome_eq_ite_true {α : Type} {c : Bool} (hc : c = true) (x : α) :
    some x = if c = true then some x else none := by rw [hc]; rfl

private theorem fAuthPrimQryDom_eq (t : _root_.SignalPqxdh.LegacyCosted.PTag) (a : LShp (pqPrimIface.dom t)) :
    (fAuthPrimQryDom t a).map (fun r => (lToR _ r.1, r.2)) = evalQryPrim pqPrimHooksDom t (lToR _ a) := by
  cases t with
  | x25519Base | pow8 | isCanonical | sigPkGen | kemKeyGen | hkdfDerive96 _ | chainKdfSeed | chainKdfNext =>
      exact optMap_guard _ ((fLinFitsOk_eq a).trans (Bool.true_and _).symm) rfl
  | x25519 | kemEncaps | kemDecaps | rootCreateChain =>
      rcases a with ⟨a1, a2⟩
      exact optMap_guard _ ((bAnd2_eq (fLinFitsOk_eq a1) (fLinFitsOk_eq a2)).trans (Bool.true_and _).symm) rfl
  | sigSign _ | sigVerify _ =>
      rcases a with ⟨a1, a2, a3⟩
      exact optMap_guard _ ((bAnd2_eq (fLinFitsOk_eq a1) (bAnd2_eq (fLinFitsOk_eq a2) (fLinFitsOk_eq a3))).trans (Bool.true_and _).symm) rfl
  | deriveMsgKeys _ =>
      rcases a with ⟨a1, _, a3⟩
      exact optMap_guard _ ((bAnd2_eq (fLinFitsOk_eq a1) ((fLinFitsOk_eq a3).trans (Bool.true_and _).symm)).trans (Bool.true_and _).symm) rfl
  | spqrInitSend _ _ =>
      rcases a with ⟨bk, br⟩
      exact optMap_guard _
        (bAnd2_eq (bAnd2_eq (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 32 br)) (bAnd2_eq (fLinFitsOk_eq bk) (fLinFitsOk_eq br))) rfl
  | spqrInitRecv _ _ =>
      rcases a with ⟨bk, bm⟩
      exact optMap_guard _
        (bAnd2_eq (bAnd2_eq (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 131072 bm)) (bAnd2_eq (fLinFitsOk_eq bk) (fLinFitsOk_eq bm))) rfl
  | aeadEnc _ _ _ | aeadDec _ _ _ =>
      rcases a with ⟨⟨bk1, bk2, bk3⟩, bad, bpt⟩
      exact optMap_guard _
        (bAnd2_eq (fLinLeAtMaxM_eq 131072 bpt)
          (bAnd2_eq (bAnd2_eq (fLinFitsOk_eq bk1) (bAnd2_eq (fLinFitsOk_eq bk2) (fLinFitsOk_eq bk3)))
            (bAnd2_eq (fLinFitsOk_eq bad) (fLinFitsOk_eq bpt)))) rfl

private theorem fAuthPrimQryShort_eq (t : _root_.SignalPqxdh.LegacyCosted.PTag) (a : LShp (pqPrimIface.dom t)) :
    (fAuthPrimQryShort t a).map (fun r => (lToR _ r.1, r.2)) = evalQryPrim pqPrimHooksShort t (lToR _ a) := by
  cases t with
  | spqrInitSend _ _ =>
      rcases a with ⟨bk, br⟩
      exact optMap_guard _ (bAnd2_eq (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 32 br)) rfl
  | spqrInitRecv _ _ =>
      rcases a with ⟨bk, bm⟩
      exact optMap_guard _ (bAnd2_eq (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 131072 bm)) rfl
  | aeadEnc _ _ _ | aeadDec _ _ _ =>
      rcases a with ⟨⟨bk1, bk2, bk3⟩, bad, bpt⟩
      exact optMap_guard _
        (bAnd2_eq (bAnd2_eq (bAnd2_eq (bAnd2_eq (fLinLeAtMaxM_eq 14563 bk1) (fLinLeAtMaxM_eq 14563 bk2))
          (fLinLeAtMaxM_eq 14563 bk3)) (fLinLeAtMaxM_eq 260000 bad)) (fLinLeAtMaxM_eq 131072 bpt)) rfl
  | x25519 | x25519Base | pow8 | isCanonical | sigPkGen | sigSign _ | sigVerify _
  | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96 _ | rootCreateChain | chainKdfSeed
  | chainKdfNext | deriveMsgKeys _ => rfl

private theorem kemDecaps_hon_eq {c1 c2 : Bool} (hc : c1 = c2)
    (h0 : LinB.fitsOk (LinB.const 0) = true) (h32 : LinB.fitsOk (LinB.const 32) = true) :
    some (match (generalizing := false) c1 with | true => (OptTag.none, LinB.const 0) | false => (OptTag.any, LinB.const 32), WorkP.zero) =
      if RShp.capsOk (embedTy (pqPrimIface.cod .kemDecaps))
          (if c2 = true then (OptTag.none, LinB.const 0) else (OptTag.any, LinB.const 32)) = true
      then some (if c2 = true then (OptTag.none, LinB.const 0) else (OptTag.any, LinB.const 32), WorkP.zero)
      else none := by
  subst hc; cases c1
  · change some ((OptTag.any, LinB.const 32), WorkP.zero) =
      if LinB.fitsOk (LinB.const 32) = true then some ((OptTag.any, LinB.const 32), WorkP.zero) else none
    rw [h32]; rfl
  · change some ((OptTag.none, LinB.const 0), WorkP.zero) =
      if LinB.fitsOk (LinB.const 0) = true then some ((OptTag.none, LinB.const 0), WorkP.zero) else none
    rw [h0]; rfl

private theorem spqrInitSend_hon_eq {a b : LinB} (hab : a = b) (h32 : LinB.fitsOk (LinB.const 32) = true) :
    bGuard (fLinFitsOk a) ((OptTag.any, (a, ((OptTag.any, LinB.const 32), a))), WorkP.zero) =
      if (LinB.fitsOk b && (LinB.fitsOk (LinB.const 32) && LinB.fitsOk b)) = true
      then some ((OptTag.any, (b, ((OptTag.any, LinB.const 32), b))), WorkP.zero) else none := by
  subst hab
  rw [fLinFitsOk_eq, h32, Bool.true_and, Bool.and_self]
  cases a.fitsOk <;> rfl

private theorem spqrInitRecv_hon_eq {a b : LinB} (hab : a = b) (h32 : LinB.fitsOk (LinB.const 32) = true) :
    bGuard (fLinFitsOk a) ((OptTag.any, (a, (OptTag.any, LinB.const 32))), WorkP.zero) =
      if (LinB.fitsOk b && LinB.fitsOk (LinB.const 32)) = true
      then some ((OptTag.any, (b, (OptTag.any, LinB.const 32))), WorkP.zero) else none := by
  subst hab
  rw [fLinFitsOk_eq, h32, Bool.and_true]
  cases a.fitsOk <;> rfl

private theorem fPrimQryHon_eq (t : _root_.SignalPqxdh.LegacyCosted.PTag) (a : LShp (pqPrimIface.dom t)) :
    (fPrimQryHon t a).map (fun r => (lToR _ r.1, r.2)) = evalQryPrim pqPrimHooksHonest t (lToR _ a) := by
  have h0 := linFitsOk_const_true (c := 0) (by omega)
  have h16 := linFitsOk_const_true (c := 16) (by omega)
  have h32 := linFitsOk_const_true (c := 32) (by omega)
  have h64 := linFitsOk_const_true (c := 64) (by omega)
  have h1568 := linFitsOk_const_true (c := 1568) (by omega)
  have h3168 := linFitsOk_const_true (c := 3168) (by omega)
  have h1568_3168 : (LinB.fitsOk (LinB.const 1568) && LinB.fitsOk (LinB.const 3168)) = true := by rw [h1568, h3168]; rfl
  have h32_1568 : (LinB.fitsOk (LinB.const 32) && LinB.fitsOk (LinB.const 1568)) = true := by rw [h32, h1568]; rfl
  have h32_32 : (LinB.fitsOk (LinB.const 32) && LinB.fitsOk (LinB.const 32)) = true := by rw [h32]; rfl
  have h32_32_32 : (LinB.fitsOk (LinB.const 32) && (LinB.fitsOk (LinB.const 32) && LinB.fitsOk (LinB.const 32))) = true := by rw [h32]; rfl
  have h32_32_16 : (LinB.fitsOk (LinB.const 32) && (LinB.fitsOk (LinB.const 32) && LinB.fitsOk (LinB.const 16))) = true := by rw [h32, h16]; rfl
  cases t with
  | x25519 | x25519Base | pow8 | sigPkGen | chainKdfSeed | chainKdfNext =>
      exact fSome_eq_ite_true h32 _
  | isCanonical | sigVerify _ => rfl
  | sigSign _ => exact fSome_eq_ite_true h64 _
  | kemKeyGen => exact fSome_eq_ite_true h1568_3168 _
  | kemEncaps => exact fSome_eq_ite_true h32_1568 _
  | kemDecaps =>
      rcases a with ⟨_, bct⟩
      have hc : (match Nat.beq bct.aM 0 with | true => Nat.ble (Nat.add bct.c 1) 1568 | false => false) =
          (bct.aM == 0 && decide (bct.c < 1568)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [matchBool_and_true, Bool.and_eq_true, beq0_iff, fLe_raw, nat_add_eq, beq_iff_eq, decide_eq_true_eq]; omega
      exact kemDecaps_hon_eq hc h0 h32
  | hkdfDerive96 _ => exact fSome_eq_ite_true h32_32_32 _
  | rootCreateChain => exact fSome_eq_ite_true h32_32 _
  | deriveMsgKeys _ => exact fSome_eq_ite_true h32_32_16 _
  | spqrInitSend p c =>
      rcases a with ⟨bk, br⟩
      have hcap : fLinAdd (LinB.const 8128) (fLinAdd bk br) = LinB.add bk (LinB.add br (LinB.const 8128)) := by
        dsimp only [fLinAdd, LinB.add, LinB.const]; simp only [nat_add_eq]; congr 1 <;> omega
      have hl : lToR (pqPrimIface.dom (.spqrInitSend p c)) (bk, br) = (bk, br) := rfl
      rw [hl]
      dsimp only [fPrimQryHon, evalQryPrim, pqPrimHooksHonest, PqAuthRegimePrim.authPTagHonestOut,
        RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk]
      refine Eq.trans ?_ (spqrInitSend_hon_eq hcap h32)
      cases fLinFitsOk (fLinAdd (LinB.const 8128) (fLinAdd bk br)) <;> rfl
  | spqrInitRecv p c =>
      rcases a with ⟨bk, bm⟩
      have hcap : fLinAdd (LinB.const 8160) (fLinAdd bk bm) = LinB.add bk (LinB.add bm (LinB.const 8160)) := by
        dsimp only [fLinAdd, LinB.add, LinB.const]; simp only [nat_add_eq]; congr 1 <;> omega
      have hl : lToR (pqPrimIface.dom (.spqrInitRecv p c)) (bk, bm) = (bk, bm) := rfl
      rw [hl]
      dsimp only [fPrimQryHon, evalQryPrim, pqPrimHooksHonest, PqAuthRegimePrim.authPTagHonestOut,
        RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk]
      refine Eq.trans ?_ (spqrInitRecv_hon_eq hcap h32)
      cases fLinFitsOk (fLinAdd (LinB.const 8160) (fLinAdd bk bm)) <;> rfl
  | aeadEnc _ _ _ =>
      rcases a with ⟨_, _, bpt⟩
      exact optMap_guard _ (fLinFitsOk_eq _) rfl
  | aeadDec _ _ _ =>
      rcases a with ⟨_, _, bct⟩
      exact optMap_guard _ (fLinFitsOk_eq bct) rfl

private def fWpOkG (c0 cM cOn cOn2 cRo cCap : ℕ) (w : WorkP) : Bool :=
  bAnd (Nat.ble w.c0 c0)
    (bAnd (Nat.ble w.cM cM)
      (bAnd (Nat.ble w.cOn cOn)
        (bAnd (Nat.beq w.cOnM 0)
          (bAnd (Nat.ble w.cRo cRo)
            (bAnd (Nat.ble w.cCap cCap)
              (bAnd (Nat.ble w.cOn2 cOn2) (bAnd (Nat.beq w.cRoM 0) (Nat.beq w.cCapM 0))))))))

private theorem fWpOkG_eq (c0 cM cOn cOn2 cRo cCap : ℕ) (w : WorkP) :
    fWpOkG c0 cM cOn cOn2 cRo cCap w = PqAuthRegimeArms.wpOkG c0 cM cOn cOn2 cRo cCap w := by
  apply Bool.eq_iff_iff.mpr
  simp only [fWpOkG, PqAuthRegimeArms.wpOkG, bAnd_eq, Bool.and_eq_true, fLe_raw, beq0_iff,
    beq_iff_eq, decide_eq_true_eq, and_assoc]

private noncomputable def checkWp1L {t : PT} (outS : LShp t) (c0 cOn cRo cCap : ℕ) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => bAnd (lLeF t s outS) (fWpOkG c0 0 cOn 0 cRo cCap wp)
  | _ => false

private noncomputable def checkWp2L {t1 t2 : PT} (out1 : LShp t1) (out2 : LShp t2)
    (c0 cOn cRo cCap : ℕ) : Option ((LShp t1 × LShp t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), wp, []) =>
      bAnd (lLeF t1 s1 out1) (bAnd (lLeF t2 s2 out2) (fWpOkG c0 0 cOn 0 cRo cCap wp))
  | _ => false

private noncomputable def checkShortL {t : PT} : Option (LShp t × WorkP × List FuelTag) → Bool
  | some (_, _, []) => true
  | _ => false

private noncomputable def checkHon1L {t : PT} (outS : LShp t) : Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, _, []) => lLeF t s outS
  | _ => false

private noncomputable def checkHon2L {t1 t2 : PT} (out1 : LShp t1) (out2 : LShp t2) :
    Option ((LShp t1 × LShp t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), _, []) => bAnd (lLeF t1 s1 out1) (lLeF t2 s2 out2)
  | _ => false

private theorem checkWp1_shcr_dom {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b) (ts : List FuelTag)
    (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1L (lOfR b outS) c0 c1 c2 c3 (evalShcrCompFast fAuthPrimQryDom true c ts (lOfR a s, ())) = true) :
    checkWp1 outS c0 c1 c2 c3 (evalCompR pqAuthPrimIface pqPrimHooksDom true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  have heq : evalCompR pqAuthPrimIface pqPrimHooksDom true ts (.cons s .nil) (rawPrimLift1 c) =
      (evalShcrCompFast fAuthPrimQryDom true c ts (lOfR a s, ())).map (fun r => (lToR b r.1, r.2)) :=
    (evalCompR_mapPrim pqPrimHooksDom true ts (.cons s .nil) c).trans
      (evalShcrCompFast_eq pqPrimHooksDom rfl fAuthPrimQryDom fAuthPrimQryDom_eq true c ts (.cons s .nil)).symm
  rw [heq]
  cases hr : evalShcrCompFast fAuthPrimQryDom true c ts (lOfR a s, ()) with
  | none => rw [hr] at h; cases h
  | some r =>
      rcases r with ⟨sr, wp, ts'⟩
      cases ts' with
      | cons _ _ => rw [hr] at h; cases h
      | nil =>
          rw [hr] at h
          dsimp only [checkWp1L] at h
          dsimp only [Option.map, checkWp1, PqAuthRegimeArms.wpOk]
          rw [← lToR_ofR b outS, ← lLeF_toR, ← fWpOkG_eq]
          exact (bAnd_eq _ _).symm.trans h

private theorem checkWp2_shcr_dom {a b1 b2 : PT} (c : Comp pqxdhOps pqPrimIface [a] (.prod b1 b2)) (ts : List FuelTag)
    (s : RShp (embedTy a)) (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp2L (lOfR b1 out1) (lOfR b2 out2) c0 c1 c2 c3 (evalShcrCompFast fAuthPrimQryDom true c ts (lOfR a s, ())) = true) :
    checkWp2 out1 out2 c0 c1 c2 c3 (evalCompR pqAuthPrimIface pqPrimHooksDom true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  have heq : evalCompR pqAuthPrimIface pqPrimHooksDom true ts (.cons s .nil) (rawPrimLift1 c) =
      (evalShcrCompFast fAuthPrimQryDom true c ts (lOfR a s, ())).map (fun r => (lToR (.prod b1 b2) r.1, r.2)) :=
    (evalCompR_mapPrim pqPrimHooksDom true ts (.cons s .nil) c).trans
      (evalShcrCompFast_eq pqPrimHooksDom rfl fAuthPrimQryDom fAuthPrimQryDom_eq true c ts (.cons s .nil)).symm
  rw [heq]
  cases hr : evalShcrCompFast fAuthPrimQryDom true c ts (lOfR a s, ()) with
  | none => rw [hr] at h; cases h
  | some r =>
      rcases r with ⟨⟨s1, s2⟩, wp, ts'⟩
      cases ts' with
      | cons _ _ => rw [hr] at h; cases h
      | nil =>
          rw [hr] at h
          dsimp only [checkWp2L] at h
          dsimp only [Option.map, checkWp2, PqAuthRegimeArms.wpOk]
          change (RShp.le (embedTy b1) (lToR b1 s1) out1 && RShp.le (embedTy b2) (lToR b2 s2) out2 && PqAuthRegimeArms.wpOkG c0 0 c1 0 c2 c3 wp) = true
          rw [← lToR_ofR b1 out1, ← lToR_ofR b2 out2, ← lLeF_toR, ← lLeF_toR, ← fWpOkG_eq]
          rw [Bool.and_assoc]; exact (bAnd_eq _ _).symm.trans ((congrArg (bAnd _) (bAnd_eq _ _).symm).trans h)

private theorem checkShort_shcr_short {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b) (ts : List FuelTag)
    (s : RShp (embedTy a))
    (h : checkShortL (evalShcrCompFast fAuthPrimQryShort true c ts (lOfR a s, ())) = true) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  have heq : evalCompR pqAuthPrimIface pqPrimHooksShort true ts (.cons s .nil) (rawPrimLift1 c) =
      (evalShcrCompFast fAuthPrimQryShort true c ts (lOfR a s, ())).map (fun r => (lToR b r.1, r.2)) :=
    (evalCompR_mapPrim pqPrimHooksShort true ts (.cons s .nil) c).trans
      (evalShcrCompFast_eq pqPrimHooksShort rfl fAuthPrimQryShort fAuthPrimQryShort_eq true c ts (.cons s .nil)).symm
  rw [heq]
  cases hr : evalShcrCompFast fAuthPrimQryShort true c ts (lOfR a s, ()) with
  | none => rw [hr] at h; cases h
  | some r =>
      rcases r with ⟨sr, wp, ts'⟩
      cases ts' with
      | cons _ _ => rw [hr] at h; cases h
      | nil => rfl

private theorem checkHon1_shcr_hon {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b) (ts : List FuelTag)
    (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (h : checkHon1L (lOfR b outS) (evalShcrCompFast fPrimQryHon true c ts (lOfR a s, ())) = true) :
    checkHon1 outS (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  have heq : evalCompR pqAuthPrimIface pqPrimHooksHonest true ts (.cons s .nil) (rawPrimLift1 c) =
      (evalShcrCompFast fPrimQryHon true c ts (lOfR a s, ())).map (fun r => (lToR b r.1, r.2)) :=
    (evalCompR_mapPrim pqPrimHooksHonest true ts (.cons s .nil) c).trans
      (evalShcrCompFast_eq pqPrimHooksHonest rfl fPrimQryHon fPrimQryHon_eq true c ts (.cons s .nil)).symm
  rw [heq]
  cases hr : evalShcrCompFast fPrimQryHon true c ts (lOfR a s, ()) with
  | none => rw [hr] at h; cases h
  | some r =>
      rcases r with ⟨sr, wp, ts'⟩
      cases ts' with
      | cons _ _ => rw [hr] at h; cases h
      | nil =>
          rw [hr] at h
          dsimp only [checkHon1L] at h
          dsimp only [Option.map, checkHon1]
          rw [← lToR_ofR b outS, ← lLeF_toR]; exact h

private theorem checkHon2_shcr_hon {a b1 b2 : PT} (c : Comp pqxdhOps pqPrimIface [a] (.prod b1 b2)) (ts : List FuelTag)
    (s : RShp (embedTy a)) (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2))
    (h : checkHon2L (lOfR b1 out1) (lOfR b2 out2) (evalShcrCompFast fPrimQryHon true c ts (lOfR a s, ())) = true) :
    checkHon2 out1 out2 (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  have heq : evalCompR pqAuthPrimIface pqPrimHooksHonest true ts (.cons s .nil) (rawPrimLift1 c) =
      (evalShcrCompFast fPrimQryHon true c ts (lOfR a s, ())).map (fun r => (lToR (.prod b1 b2) r.1, r.2)) :=
    (evalCompR_mapPrim pqPrimHooksHonest true ts (.cons s .nil) c).trans
      (evalShcrCompFast_eq pqPrimHooksHonest rfl fPrimQryHon fPrimQryHon_eq true c ts (.cons s .nil)).symm
  rw [heq]
  cases hr : evalShcrCompFast fPrimQryHon true c ts (lOfR a s, ()) with
  | none => rw [hr] at h; cases h
  | some r =>
      rcases r with ⟨⟨s1, s2⟩, wp, ts'⟩
      cases ts' with
      | cons _ _ => rw [hr] at h; cases h
      | nil =>
          rw [hr] at h
          dsimp only [checkHon2L] at h
          dsimp only [Option.map, checkHon2]
          change (RShp.le (embedTy b1) (lToR b1 s1) out1 && RShp.le (embedTy b2) (lToR b2 s2) out2) = true
          rw [← lToR_ofR b1 out1, ← lToR_ofR b2 out2, ← lLeF_toR, ← lLeF_toR]
          exact (bAnd_eq _ _).symm.trans h

/-! ### Fast Legacy & Atomic Caps/Lits + Atomic FastAtEval (zero fAtOpEval) -/

private noncomputable def exprLoopCapsPqAcc {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) : List ℕ → List ℕ :=
  @Expr.rec pqSig pqxdhOps (fun _ _ _ => List ℕ → List ℕ)
    (fun _ acc => acc) (fun acc => acc) (fun _ acc => acc) (fun _ acc => acc)
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ _ fa acc => fa acc) (fun _ _ fa acc => fa acc) (fun _ _ fa acc => fa acc)
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ fa acc => fa acc) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ _ _ fc fa fb acc => fc (fa (fb acc))) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ fa acc => fa acc) (fun _ fa acc => fa acc) (fun _ fa acc => fa acc) (fun _ fa acc => fa acc)
    (fun acc => acc) (fun _ fa acc => fa acc)
    (fun _ _ _ fe fn fs acc => fe (fn (fs acc))) (fun _ _ _ fe fl fr acc => fe (fl (fr acc)))
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ _ fa acc => fa acc) (fun acc => acc)
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ fa acc => fa acc) (fun _ _ fa fb acc => fa (fb acc))
    (fun K _ _ fa fb acc => K :: fa (fb acc)) (fun K _ _ fa fb acc => K :: fa (fb acc))
    (fun K _ _ fa fb acc => K :: fa (fb acc)) (fun K _ _ fa fb acc => K :: fa (fb acc))
    (fun K _ _ _ fl fz ff acc => K :: fl (fz (ff acc)))
    (fun _ fa acc => fa acc) (fun _ _ fm fi acc => fm (fi acc)) (fun _ _ _ fm fi fv acc => fm (fi (fv acc)))
    Γ t e

private theorem exprLoopCapsPq_eq_acc : ∀ {Γ t} (e : Expr pqxdhOps Γ t) (acc : List ℕ),
    exprLoopCapsPq e ++ acc = exprLoopCapsPqAcc e acc
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .mulK _ a, acc | _, _, .divK _ a, acc | _, _, .modK _ a, acc | _, _, .not a, acc | _, _, .fst a, acc
  | _, _, .snd a, acc | _, _, .inl a, acc | _, _, .inr a, acc | _, _, .some a, acc | _, _, .op _ a, acc
  | _, _, .len a, acc | _, _, .tconst a, acc => exprLoopCapsPq_eq_acc a acc
  | _, _, .add a b, acc | _, _, .sub a b, acc | _, _, .lt a b, acc | _, _, .eqN a b, acc | _, _, .and a b, acc
  | _, _, .pair a b, acc | _, _, .letE a b, acc | _, _, .cons a b, acc | _, _, .take a b, acc | _, _, .tget a b, acc => by
      change exprLoopCapsPq a ++ exprLoopCapsPq b ++ acc = exprLoopCapsPqAcc a (exprLoopCapsPqAcc b acc)
      rw [← exprLoopCapsPq_eq_acc b acc, ← exprLoopCapsPq_eq_acc a, List.append_assoc]
  | _, _, .ite c a b, acc | _, _, .caseOpt c a b, acc | _, _, .caseSum c a b, acc | _, _, .tset c a b, acc => by
      change exprLoopCapsPq c ++ exprLoopCapsPq a ++ exprLoopCapsPq b ++ acc =
        exprLoopCapsPqAcc c (exprLoopCapsPqAcc a (exprLoopCapsPqAcc b acc))
      rw [← exprLoopCapsPq_eq_acc b acc, ← exprLoopCapsPq_eq_acc a, ← exprLoopCapsPq_eq_acc c, List.append_assoc, List.append_assoc]
  | _, _, .appendL K a b, acc | _, _, .findB K a b, acc | _, _, .anyB K a b, acc | _, _, .mapB K a b, acc => by
      change K :: (exprLoopCapsPq a ++ exprLoopCapsPq b) ++ acc = K :: exprLoopCapsPqAcc a (exprLoopCapsPqAcc b acc)
      rw [← exprLoopCapsPq_eq_acc b acc, ← exprLoopCapsPq_eq_acc a, List.cons_append, List.append_assoc]
  | _, _, .foldrB K l z f, acc => by
      change K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ exprLoopCapsPq f) ++ acc =
        K :: exprLoopCapsPqAcc l (exprLoopCapsPqAcc z (exprLoopCapsPqAcc f acc))
      rw [← exprLoopCapsPq_eq_acc f acc, ← exprLoopCapsPq_eq_acc z, ← exprLoopCapsPq_eq_acc l,
        List.cons_append, List.append_assoc, List.append_assoc]

private noncomputable def compLoopCapsPqAcc {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) : List ℕ → List ℕ :=
  @Comp.rec pqSig _ _ pqxdhOps pqPrimIface (fun _ _ _ => List ℕ → List ℕ)
    (fun e acc => exprLoopCapsPqAcc e acc)
    (fun _ _ fc fk acc => fc (fk acc))
    (fun e _ _ fc fd acc => exprLoopCapsPqAcc e (fc (fd acc)))
    (fun e _ _ fn fs acc => exprLoopCapsPqAcc e (fn (fs acc)))
    (fun e _ _ fl fr acc => exprLoopCapsPqAcc e (fl (fr acc)))
    (fun _ _ acc => acc)
    (fun _ e acc => exprLoopCapsPqAcc e acc)
    (fun K e _ fb acc => K :: exprLoopCapsPqAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsPqAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsPqAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsPqAcc e (fb acc))
    (fun K l _ mk fp acc => K :: exprLoopCapsPqAcc l (fp (exprLoopCapsPqAcc mk acc)))
    (fun K l z _ ff acc => K :: exprLoopCapsPqAcc l (exprLoopCapsPqAcc z (ff acc)))
    Γ t c

private theorem compLoopCapsPq_eq_acc_aux :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t) (acc : List ℕ), compLoopCapsPrim c ++ acc = compLoopCapsPqAcc c acc
  | _, _, .ret e, acc | _, _, .query _ e, acc => exprLoopCapsPq_eq_acc e acc
  | _, _, .sample _ _, _ => rfl
  | _, _, .bind c k, acc => by
      change compLoopCapsPrim c ++ compLoopCapsPrim k ++ acc = compLoopCapsPqAcc c (compLoopCapsPqAcc k acc)
      rw [← compLoopCapsPq_eq_acc_aux k acc, ← compLoopCapsPq_eq_acc_aux c, List.append_assoc]
  | _, _, .ite e c d, acc | _, _, .caseOpt e c d, acc | _, _, .caseSum e c d, acc => by
      change exprLoopCapsPq e ++ compLoopCapsPrim c ++ compLoopCapsPrim d ++ acc =
        exprLoopCapsPqAcc e (compLoopCapsPqAcc c (compLoopCapsPqAcc d acc))
      rw [← compLoopCapsPq_eq_acc_aux d acc, ← compLoopCapsPq_eq_acc_aux c, ← exprLoopCapsPq_eq_acc e,
        List.append_assoc, List.append_assoc]
  | _, _, .iter K e bd, acc | _, _, .findM K e bd, acc | _, _, .anyM K e bd, acc | _, _, .mapM K e bd, acc => by
      change K :: (exprLoopCapsPq e ++ compLoopCapsPrim bd) ++ acc = K :: exprLoopCapsPqAcc e (compLoopCapsPqAcc bd acc)
      rw [← compLoopCapsPq_eq_acc_aux bd acc, ← exprLoopCapsPq_eq_acc e, List.cons_append, List.append_assoc]
  | _, _, .consumeFirstM K l p mk, acc => by
      change K :: (exprLoopCapsPq l ++ compLoopCapsPrim p ++ exprLoopCapsPq mk) ++ acc =
        K :: exprLoopCapsPqAcc l (compLoopCapsPqAcc p (exprLoopCapsPqAcc mk acc))
      rw [← exprLoopCapsPq_eq_acc mk acc, ← compLoopCapsPq_eq_acc_aux p, ← exprLoopCapsPq_eq_acc l,
        List.cons_append, List.append_assoc, List.append_assoc]
  | _, _, .foldM K l z f, acc => by
      change K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ compLoopCapsPrim f) ++ acc =
        K :: exprLoopCapsPqAcc l (exprLoopCapsPqAcc z (compLoopCapsPqAcc f acc))
      rw [← compLoopCapsPq_eq_acc_aux f acc, ← exprLoopCapsPq_eq_acc z, ← exprLoopCapsPq_eq_acc l,
        List.cons_append, List.append_assoc, List.append_assoc]

private theorem compLoopCapsPq_eq_acc {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLoopCapsPrim c = compLoopCapsPqAcc c [] :=
  (List.append_nil _).symm.trans (compLoopCapsPq_eq_acc_aux c [])

private noncomputable def exprLitsLeBPqFast (B : ℕ) {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) : Bool :=
  @Expr.rec pqSig pqxdhOps (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun n => Nat.ble n B)
    (fun _ _ a b => bAnd a b) (fun _ _ a b => bAnd a b)
    (fun k _ a => bAnd (Nat.ble k 1024) a) (fun k _ a => bAnd (Nat.ble k B) a) (fun k _ a => bAnd (Nat.ble k B) a)
    (fun _ _ a b => bAnd a b) (fun _ _ a b => bAnd a b) (fun _ a => a) (fun _ _ a b => bAnd a b)
    (fun _ _ _ c a b => bAnd c (bAnd a b)) (fun _ _ a b => bAnd a b)
    (fun _ a => a) (fun _ a => a) (fun _ a => a) (fun _ a => a)
    true (fun _ a => a)
    (fun _ _ _ c a b => bAnd c (bAnd a b)) (fun _ _ _ c a b => bAnd c (bAnd a b))
    (fun _ _ a b => bAnd a b) (fun _ _ a => a) true
    (fun _ _ a b => bAnd a b) (fun _ a => a) (fun _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b) (fun _ _ _ a b => bAnd a b) (fun _ _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b) (fun _ _ _ _ c a b => bAnd c (bAnd a b))
    (fun _ a => a) (fun _ _ a b => bAnd a b) (fun _ _ _ c a b => bAnd c (bAnd a b))
    Γ t e

private theorem exprLitsLeBPq_eq_fast (B : ℕ) : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLitsLeBPq B e = exprLitsLeBPqFast B e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => rfl
  | _, _, .nat n => Bool.eq_iff_iff.mpr (by simp only [exprLitsLeBPq, exprLitsLeBPqFast, Nat.ble_eq, decide_eq_true_eq])
  | _, _, .mulK k a => by
      change (decide (k ≤ 1024) && exprLitsLeBPq B a) = bAnd (Nat.ble k 1024) (exprLitsLeBPqFast B a)
      rw [bAnd_eq, ← exprLitsLeBPq_eq_fast B a]
      exact congrArg (· && exprLitsLeBPq B a) (Bool.eq_iff_iff.mpr (by simp only [Nat.ble_eq, decide_eq_true_eq]))
  | _, _, .divK k a | _, _, .modK k a => by
      change (decide (k ≤ B) && exprLitsLeBPq B a) = bAnd (Nat.ble k B) (exprLitsLeBPqFast B a)
      rw [bAnd_eq, ← exprLitsLeBPq_eq_fast B a]
      exact congrArg (· && exprLitsLeBPq B a) (Bool.eq_iff_iff.mpr (by simp only [Nat.ble_eq, decide_eq_true_eq]))
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .op _ a | _, _, .tconst a => exprLitsLeBPq_eq_fast B a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      change (exprLitsLeBPq B a && exprLitsLeBPq B b) = bAnd (exprLitsLeBPqFast B a) (exprLitsLeBPqFast B b)
      rw [bAnd_eq, ← exprLitsLeBPq_eq_fast B a, ← exprLitsLeBPq_eq_fast B b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      change ((exprLitsLeBPq B c && exprLitsLeBPq B a) && exprLitsLeBPq B b) =
        bAnd (exprLitsLeBPqFast B c) (bAnd (exprLitsLeBPqFast B a) (exprLitsLeBPqFast B b))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeBPq_eq_fast B c, ← exprLitsLeBPq_eq_fast B a, ← exprLitsLeBPq_eq_fast B b, Bool.and_assoc]

private def psampLitsLeBFast (B : ℕ) : PSamp → Bool
  | .index n => Nat.ble n B
  | .bytes32 | .drKey96 | .bool | .random64 | .msgKeys80 => true

private noncomputable def compLitsLeBPqFast (B : ℕ) {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps pqPrimIface (fun _ _ _ => Bool)
    (fun e => exprLitsLeBPqFast B e)
    (fun _ _ fc fk => bAnd fc fk)
    (fun e _ _ fc fd => bAnd (exprLitsLeBPqFast B e) (bAnd fc fd))
    (fun e _ _ fn fs => bAnd (exprLitsLeBPqFast B e) (bAnd fn fs))
    (fun e _ _ fl fr => bAnd (exprLitsLeBPqFast B e) (bAnd fl fr))
    (fun s _ => psampLitsLeBFast B s)
    (fun _ e => exprLitsLeBPqFast B e)
    (fun _ e _ fb => bAnd (exprLitsLeBPqFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBPqFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBPqFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBPqFast B e) fb)
    (fun _ l _ mk fp => bAnd (exprLitsLeBPqFast B l) (bAnd fp (exprLitsLeBPqFast B mk)))
    (fun _ l z _ ff => bAnd (exprLitsLeBPqFast B l) (bAnd (exprLitsLeBPqFast B z) ff))
    Γ t c

private theorem compLitsLeBPrim_eq_fast (B : ℕ) :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t), compLitsLeBPrim B c = compLitsLeBPqFast B c
  | _, _, .ret e | _, _, .query _ e => exprLitsLeBPq_eq_fast B e
  | _, _, .sample s _ => by
      cases s with
      | index n => exact Bool.eq_iff_iff.mpr (by simp only [compLitsLeBPrim, compLitsLeBPqFast, psampLitsLeBFast, Nat.ble_eq, decide_eq_true_eq])
      | bytes32 | drKey96 | bool | random64 | msgKeys80 => rfl
  | _, _, .bind c k => by
      change (compLitsLeBPrim B c && compLitsLeBPrim B k) =
        bAnd (compLitsLeBPqFast B c) (compLitsLeBPqFast B k)
      rw [bAnd_eq, ← compLitsLeBPrim_eq_fast B c, ← compLitsLeBPrim_eq_fast B k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      change ((exprLitsLeBPq B e && compLitsLeBPrim B c) && compLitsLeBPrim B d) =
        bAnd (exprLitsLeBPqFast B e) (bAnd (compLitsLeBPqFast B c) (compLitsLeBPqFast B d))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeBPq_eq_fast B e, ← compLitsLeBPrim_eq_fast B c,
        ← compLitsLeBPrim_eq_fast B d, Bool.and_assoc]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      change (exprLitsLeBPq B e && compLitsLeBPrim B bd) =
        bAnd (exprLitsLeBPqFast B e) (compLitsLeBPqFast B bd)
      rw [bAnd_eq, ← exprLitsLeBPq_eq_fast B e, ← compLitsLeBPrim_eq_fast B bd]
  | _, _, .consumeFirstM _ l p mk => by
      change ((exprLitsLeBPq B l && compLitsLeBPrim B p) && exprLitsLeBPq B mk) =
        bAnd (exprLitsLeBPqFast B l) (bAnd (compLitsLeBPqFast B p) (exprLitsLeBPqFast B mk))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeBPq_eq_fast B l, ← compLitsLeBPrim_eq_fast B p,
        ← exprLitsLeBPq_eq_fast B mk, Bool.and_assoc]
  | _, _, .foldM _ l z f => by
      change ((exprLitsLeBPq B l && exprLitsLeBPq B z) && compLitsLeBPrim B f) =
        bAnd (exprLitsLeBPqFast B l) (bAnd (exprLitsLeBPqFast B z) (compLitsLeBPqFast B f))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeBPq_eq_fast B l, ← exprLitsLeBPq_eq_fast B z,
        ← compLitsLeBPrim_eq_fast B f, Bool.and_assoc]

/-! ### Atomic FastAtEval (zero fAtOpEval) + Atomic Caps/Lits -/

private abbrev AtT := Ty pqAtomicSig

private noncomputable def exprLoopCapsAtAcc {Γ : List AtT} {t : AtT} (e : Expr pqAtomicOps Γ t) : List ℕ → List ℕ :=
  @Expr.rec pqAtomicSig pqAtomicOps (fun _ _ _ => List ℕ → List ℕ)
    (fun _ acc => acc) (fun acc => acc) (fun _ acc => acc) (fun _ acc => acc)
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ _ fa acc => fa acc) (fun _ _ fa acc => fa acc) (fun _ _ fa acc => fa acc)
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ fa acc => fa acc) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ _ _ fc fa fb acc => fc (fa (fb acc))) (fun _ _ fa fb acc => fa (fb acc))
    (fun _ fa acc => fa acc) (fun _ fa acc => fa acc) (fun _ fa acc => fa acc) (fun _ fa acc => fa acc)
    (fun acc => acc) (fun _ fa acc => fa acc)
    (fun _ _ _ fe fn fs acc => fe (fn (fs acc))) (fun _ _ _ fe fl fr acc => fe (fl (fr acc)))
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ _ fa acc => fa acc) (fun acc => acc)
    (fun _ _ fa fb acc => fa (fb acc)) (fun _ fa acc => fa acc) (fun _ _ fa fb acc => fa (fb acc))
    (fun K _ _ fa fb acc => K :: fa (fb acc)) (fun K _ _ fa fb acc => K :: fa (fb acc))
    (fun K _ _ fa fb acc => K :: fa (fb acc)) (fun K _ _ fa fb acc => K :: fa (fb acc))
    (fun K _ _ _ fl fz ff acc => K :: fl (fz (ff acc)))
    (fun _ fa acc => fa acc) (fun _ _ fm fi acc => fm (fi acc)) (fun _ _ _ fm fi fv acc => fm (fi (fv acc)))
    Γ t e

private theorem exprLoopCaps_eq_acc : ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (acc : List ℕ),
    exprLoopCaps e ++ acc = exprLoopCapsAtAcc e acc
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .mulK _ a, acc | _, _, .divK _ a, acc | _, _, .modK _ a, acc | _, _, .not a, acc | _, _, .fst a, acc
  | _, _, .snd a, acc | _, _, .inl a, acc | _, _, .inr a, acc | _, _, .some a, acc | _, _, .op _ a, acc
  | _, _, .len a, acc | _, _, .tconst a, acc => exprLoopCaps_eq_acc a acc
  | _, _, .add a b, acc | _, _, .sub a b, acc | _, _, .lt a b, acc | _, _, .eqN a b, acc | _, _, .and a b, acc
  | _, _, .pair a b, acc | _, _, .letE a b, acc | _, _, .cons a b, acc | _, _, .take a b, acc | _, _, .tget a b, acc => by
      change exprLoopCaps a ++ exprLoopCaps b ++ acc = exprLoopCapsAtAcc a (exprLoopCapsAtAcc b acc)
      rw [← exprLoopCaps_eq_acc b acc, ← exprLoopCaps_eq_acc a, List.append_assoc]
  | _, _, .ite c a b, acc | _, _, .caseOpt c a b, acc | _, _, .caseSum c a b, acc | _, _, .tset c a b, acc => by
      change exprLoopCaps c ++ exprLoopCaps a ++ exprLoopCaps b ++ acc =
        exprLoopCapsAtAcc c (exprLoopCapsAtAcc a (exprLoopCapsAtAcc b acc))
      rw [← exprLoopCaps_eq_acc b acc, ← exprLoopCaps_eq_acc a, ← exprLoopCaps_eq_acc c, List.append_assoc, List.append_assoc]
  | _, _, .appendL K a b, acc | _, _, .findB K a b, acc | _, _, .anyB K a b, acc | _, _, .mapB K a b, acc => by
      change K :: (exprLoopCaps a ++ exprLoopCaps b) ++ acc = K :: exprLoopCapsAtAcc a (exprLoopCapsAtAcc b acc)
      rw [← exprLoopCaps_eq_acc b acc, ← exprLoopCaps_eq_acc a, List.cons_append, List.append_assoc]
  | _, _, .foldrB K l z f, acc => by
      change K :: (exprLoopCaps l ++ exprLoopCaps z ++ exprLoopCaps f) ++ acc =
        K :: exprLoopCapsAtAcc l (exprLoopCapsAtAcc z (exprLoopCapsAtAcc f acc))
      rw [← exprLoopCaps_eq_acc f acc, ← exprLoopCaps_eq_acc z, ← exprLoopCaps_eq_acc l,
        List.cons_append, List.append_assoc, List.append_assoc]

private noncomputable def compLoopCapsAtAcc {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {Γ : List AtT} {t : AtT} (c : Comp pqAtomicOps I Γ t) : List ℕ → List ℕ :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps I (fun _ _ _ => List ℕ → List ℕ)
    (fun e acc => exprLoopCapsAtAcc e acc)
    (fun _ _ fc fk acc => fc (fk acc))
    (fun e _ _ fc fd acc => exprLoopCapsAtAcc e (fc (fd acc)))
    (fun e _ _ fn fs acc => exprLoopCapsAtAcc e (fn (fs acc)))
    (fun e _ _ fl fr acc => exprLoopCapsAtAcc e (fl (fr acc)))
    (fun _ e acc => exprLoopCapsAtAcc e acc)
    (fun _ e acc => exprLoopCapsAtAcc e acc)
    (fun K e _ fb acc => K :: exprLoopCapsAtAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsAtAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsAtAcc e (fb acc))
    (fun K e _ fb acc => K :: exprLoopCapsAtAcc e (fb acc))
    (fun K l _ mk fp acc => K :: exprLoopCapsAtAcc l (fp (exprLoopCapsAtAcc mk acc)))
    (fun K l z _ ff acc => K :: exprLoopCapsAtAcc l (exprLoopCapsAtAcc z (ff acc)))
    Γ t c

private theorem compLoopCaps_eq_acc_aux {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t) (acc : List ℕ), compLoopCaps I c ++ acc = compLoopCapsAtAcc I c acc
  | _, _, .ret e, acc | _, _, .sample _ e, acc | _, _, .query _ e, acc => exprLoopCaps_eq_acc e acc
  | _, _, .bind c k, acc => by
      change compLoopCaps I c ++ compLoopCaps I k ++ acc = compLoopCapsAtAcc I c (compLoopCapsAtAcc I k acc)
      rw [← compLoopCaps_eq_acc_aux I k acc, ← compLoopCaps_eq_acc_aux I c, List.append_assoc]
  | _, _, .ite e c d, acc | _, _, .caseOpt e c d, acc | _, _, .caseSum e c d, acc => by
      change exprLoopCaps e ++ compLoopCaps I c ++ compLoopCaps I d ++ acc =
        exprLoopCapsAtAcc e (compLoopCapsAtAcc I c (compLoopCapsAtAcc I d acc))
      rw [← compLoopCaps_eq_acc_aux I d acc, ← compLoopCaps_eq_acc_aux I c, ← exprLoopCaps_eq_acc e,
        List.append_assoc, List.append_assoc]
  | _, _, .iter K e bd, acc | _, _, .findM K e bd, acc | _, _, .anyM K e bd, acc | _, _, .mapM K e bd, acc => by
      change K :: (exprLoopCaps e ++ compLoopCaps I bd) ++ acc = K :: exprLoopCapsAtAcc e (compLoopCapsAtAcc I bd acc)
      rw [← compLoopCaps_eq_acc_aux I bd acc, ← exprLoopCaps_eq_acc e, List.cons_append, List.append_assoc]
  | _, _, .consumeFirstM K l p mk, acc => by
      change K :: (exprLoopCaps l ++ compLoopCaps I p ++ exprLoopCaps mk) ++ acc =
        K :: exprLoopCapsAtAcc l (compLoopCapsAtAcc I p (exprLoopCapsAtAcc mk acc))
      rw [← exprLoopCaps_eq_acc mk acc, ← compLoopCaps_eq_acc_aux I p, ← exprLoopCaps_eq_acc l,
        List.cons_append, List.append_assoc, List.append_assoc]
  | _, _, .foldM K l z f, acc => by
      change K :: (exprLoopCaps l ++ exprLoopCaps z ++ compLoopCaps I f) ++ acc =
        K :: exprLoopCapsAtAcc l (exprLoopCapsAtAcc z (compLoopCapsAtAcc I f acc))
      rw [← compLoopCaps_eq_acc_aux I f acc, ← exprLoopCaps_eq_acc z, ← exprLoopCaps_eq_acc l,
        List.cons_append, List.append_assoc, List.append_assoc]

private theorem compLoopCaps_eq_acc {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {Γ t} (c : Comp pqAtomicOps I Γ t) : compLoopCaps I c = compLoopCapsAtAcc I c [] :=
  (List.append_nil _).symm.trans (compLoopCaps_eq_acc_aux I c [])

private noncomputable def exprLitsLeBAtFast (B : ℕ) {Γ : List AtT} {t : AtT} (e : Expr pqAtomicOps Γ t) : Bool :=
  @Expr.rec pqAtomicSig pqAtomicOps (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun n => Nat.ble n B)
    (fun _ _ a b => bAnd a b) (fun _ _ a b => bAnd a b)
    (fun k _ a => bAnd (Nat.ble k 1024) a) (fun k _ a => bAnd (Nat.ble k B) a) (fun k _ a => bAnd (Nat.ble k B) a)
    (fun _ _ a b => bAnd a b) (fun _ _ a b => bAnd a b) (fun _ a => a) (fun _ _ a b => bAnd a b)
    (fun _ _ _ c a b => bAnd c (bAnd a b)) (fun _ _ a b => bAnd a b)
    (fun _ a => a) (fun _ a => a) (fun _ a => a) (fun _ a => a)
    true (fun _ a => a)
    (fun _ _ _ c a b => bAnd c (bAnd a b)) (fun _ _ _ c a b => bAnd c (bAnd a b))
    (fun _ _ a b => bAnd a b) (fun _ _ a => a) true
    (fun _ _ a b => bAnd a b) (fun _ a => a) (fun _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b) (fun _ _ _ a b => bAnd a b) (fun _ _ _ a b => bAnd a b)
    (fun _ _ _ a b => bAnd a b) (fun _ _ _ _ c a b => bAnd c (bAnd a b))
    (fun _ a => a) (fun _ _ a b => bAnd a b) (fun _ _ _ c a b => bAnd c (bAnd a b))
    Γ t e

private theorem exprLitsLeB_eq_fast (B : ℕ) : ∀ {Γ t} (e : Expr pqAtomicOps Γ t),
    exprLitsLeB B e = exprLitsLeBAtFast B e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => rfl
  | _, _, .nat n => Bool.eq_iff_iff.mpr (by simp only [exprLitsLeB, exprLitsLeBAtFast, Nat.ble_eq, decide_eq_true_eq])
  | _, _, .mulK k a => by
      change (decide (k ≤ 1024) && exprLitsLeB B a) = bAnd (Nat.ble k 1024) (exprLitsLeBAtFast B a)
      rw [bAnd_eq, ← exprLitsLeB_eq_fast B a]
      exact congrArg (· && exprLitsLeB B a) (Bool.eq_iff_iff.mpr (by simp only [Nat.ble_eq, decide_eq_true_eq]))
  | _, _, .divK k a | _, _, .modK k a => by
      change (decide (k ≤ B) && exprLitsLeB B a) = bAnd (Nat.ble k B) (exprLitsLeBAtFast B a)
      rw [bAnd_eq, ← exprLitsLeB_eq_fast B a]
      exact congrArg (· && exprLitsLeB B a) (Bool.eq_iff_iff.mpr (by simp only [Nat.ble_eq, decide_eq_true_eq]))
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .op _ a | _, _, .tconst a => exprLitsLeB_eq_fast B a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      change (exprLitsLeB B a && exprLitsLeB B b) = bAnd (exprLitsLeBAtFast B a) (exprLitsLeBAtFast B b)
      rw [bAnd_eq, ← exprLitsLeB_eq_fast B a, ← exprLitsLeB_eq_fast B b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      change ((exprLitsLeB B c && exprLitsLeB B a) && exprLitsLeB B b) =
        bAnd (exprLitsLeBAtFast B c) (bAnd (exprLitsLeBAtFast B a) (exprLitsLeBAtFast B b))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeB_eq_fast B c, ← exprLitsLeB_eq_fast B a, ← exprLitsLeB_eq_fast B b, Bool.and_assoc]

private noncomputable def compLitsLeBPrimFast (B : ℕ) {Γ : List AtT} {t : AtT} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) : Bool :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps pqAuthPrimIface (fun _ _ _ => Bool)
    (fun e => exprLitsLeBAtFast B e)
    (fun _ _ fc fk => bAnd fc fk)
    (fun e _ _ fc fd => bAnd (exprLitsLeBAtFast B e) (bAnd fc fd))
    (fun e _ _ fn fs => bAnd (exprLitsLeBAtFast B e) (bAnd fn fs))
    (fun e _ _ fl fr => bAnd (exprLitsLeBAtFast B e) (bAnd fl fr))
    (fun s e => bAnd (match s with | .index n => Nat.ble n B | _ => true) (exprLitsLeBAtFast B e))
    (fun _ e => exprLitsLeBAtFast B e)
    (fun _ e _ fb => bAnd (exprLitsLeBAtFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBAtFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBAtFast B e) fb)
    (fun _ e _ fb => bAnd (exprLitsLeBAtFast B e) fb)
    (fun _ l _ mk fp => bAnd (exprLitsLeBAtFast B l) (bAnd fp (exprLitsLeBAtFast B mk)))
    (fun _ l z _ ff => bAnd (exprLitsLeBAtFast B l) (bAnd (exprLitsLeBAtFast B z) ff))
    Γ t c

private theorem compLitsLeB_prim_eq_fast (B : ℕ) : ∀ {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t),
    compLitsLeB B c = compLitsLeBPrimFast B c
  | _, _, .ret e | _, _, .query _ e => exprLitsLeB_eq_fast B e
  | _, _, .sample s e => by
      cases s with
      | index n =>
          change (decide (n ≤ B) && exprLitsLeB B e) = bAnd (Nat.ble n B) (exprLitsLeBAtFast B e)
          rw [bAnd_eq, ← exprLitsLeB_eq_fast B e]
          exact congrArg (· && exprLitsLeB B e) (Bool.eq_iff_iff.mpr (by simp only [Nat.ble_eq, decide_eq_true_eq]))
      | _ =>
          change exprLitsLeB B e = exprLitsLeBAtFast B e
          exact exprLitsLeB_eq_fast B e
  | _, _, .bind c k => by
      change (compLitsLeB B c && compLitsLeB B k) =
        bAnd (compLitsLeBPrimFast B c) (compLitsLeBPrimFast B k)
      rw [bAnd_eq, ← compLitsLeB_prim_eq_fast B c, ← compLitsLeB_prim_eq_fast B k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      change ((exprLitsLeB B e && compLitsLeB B c) && compLitsLeB B d) =
        bAnd (exprLitsLeBAtFast B e) (bAnd (compLitsLeBPrimFast B c) (compLitsLeBPrimFast B d))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeB_eq_fast B e, ← compLitsLeB_prim_eq_fast B c, ← compLitsLeB_prim_eq_fast B d, Bool.and_assoc]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      change (exprLitsLeB B e && compLitsLeB B bd) =
        bAnd (exprLitsLeBAtFast B e) (compLitsLeBPrimFast B bd)
      rw [bAnd_eq, ← exprLitsLeB_eq_fast B e, ← compLitsLeB_prim_eq_fast B bd]
  | _, _, .consumeFirstM _ l p mk => by
      change ((exprLitsLeB B l && compLitsLeB B p) && exprLitsLeB B mk) =
        bAnd (exprLitsLeBAtFast B l) (bAnd (compLitsLeBPrimFast B p) (exprLitsLeBAtFast B mk))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeB_eq_fast B l, ← compLitsLeB_prim_eq_fast B p, ← exprLitsLeB_eq_fast B mk, Bool.and_assoc]
  | _, _, .foldM _ l z f => by
      change ((exprLitsLeB B l && exprLitsLeB B z) && compLitsLeB B f) =
        bAnd (exprLitsLeBAtFast B l) (bAnd (exprLitsLeBAtFast B z) (compLitsLeBPrimFast B f))
      rw [bAnd_eq, bAnd_eq, ← exprLitsLeB_eq_fast B l, ← exprLitsLeB_eq_fast B z, ← compLitsLeB_prim_eq_fast B f, Bool.and_assoc]

private noncomputable def aBot (t : AtT) : RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t)
    (fun s => match s with
      | .pbytes _ | .bytes _ => ⟨0, 0⟩
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
      | .fin _ | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => ())
    () BoolAbs.bot ⟨0, 0, 0⟩ (fun _ r => (OptTag.bot, r)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2)) (fun _ r => (⟨0, 0, 0⟩, r)) (fun _ r => r) t

private theorem aBot_eq (t : AtT) : aBot t = RShp.bot t := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl ih
  | prod _ _ ih1 ih2 => exact Prod.ext ih1 ih2
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext ih1 ih2)
  | list _ ih => exact Prod.ext rfl ih
  | tbl _ ih => exact ih

private noncomputable def aJoinF (t : AtT) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t)
    (fun s => match s with
      | .pbytes _ | .bytes _ => fLinJoin
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
      | .fin _ | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => fun _ _ => ())
    (fun _ _ => ()) BoolAbs.join fNatJoin
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (fNatJoin a.1 b.1, r a.2 b.2))
    (fun _ r => r) t

private theorem aJoinF_eq (t : AtT) (a b : RShp t) : aJoinF t a b = RShp.join t a b := by
  induction t with
  | base s => cases s with | pbytes _ | bytes _ => exact fLinJoin_eq a b | _ => rfl
  | unit | bool => rfl
  | nat => exact fNatJoin_eq a b
  | opt _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))
  | list _ ih => exact Prod.ext (fNatJoin_eq a.1 b.1) (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private noncomputable def aLeF (t : AtT) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool)
    (fun s => match s with
      | .pbytes _ | .bytes _ => fLinLe
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
      | .fin _ | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB fNatLe
    (fun _ r a b => bAnd (PqAuthRegimeDomain.optLeB a.1 b.1) (r a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (r1 a.1 b.1) (r2 a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (PqAuthRegimeDomain.sumLeB a.1 b.1) (bAnd (r1 a.2.1 b.2.1) (r2 a.2.2 b.2.2)))
    (fun _ r a b => bAnd (fNatLe a.1 b.1) (r a.2 b.2))
    (fun _ r => r) t

private theorem aLeF_eq (t : AtT) (a b : RShp t) : aLeF t a b = RShp.le t a b := by
  induction t with
  | base s => cases s with | pbytes _ | bytes _ => exact fLinLe_eq a b | _ => rfl
  | unit | bool => rfl
  | nat => exact fNatLe_eq a b
  | opt _ ih => exact (bAnd_eq _ _).trans (congrArg _ (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      exact ((bAnd_eq _ _).trans (congrArg (PqAuthRegimeDomain.sumLeB a.1 b.1 && ·)
        ((bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))))).trans
        (Bool.and_assoc _ _ _).symm
  | list _ ih => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (fNatLe_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

private noncomputable def aLeStepF (t : AtT) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool)
    (fun s => match s with
      | .pbytes _ | .bytes _ => fLinLe
      | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512
      | .fin _ | .pk | .idKey | .plain | .pt | .ghostSt | .binSt => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB fNatLeStep
    (fun _ r a b => bAnd (PqAuthRegimeDomain.optLeB a.1 b.1) (r a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (r1 a.1 b.1) (r2 a.2 b.2))
    (fun _ _ r1 r2 a b => bAnd (PqAuthRegimeDomain.sumLeB a.1 b.1) (bAnd (r1 a.2.1 b.2.1) (r2 a.2.2 b.2.2)))
    (fun _ r a b => bAnd (fNatLeStep a.1 b.1) (r a.2 b.2))
    (fun _ r => r) t

private theorem aLeStepF_eq (t : AtT) (a b : RShp t) : aLeStepF t a b = RShp.leStep t a b := by
  induction t with
  | base s => cases s with | pbytes _ | bytes _ => exact fLinLe_eq a b | _ => rfl
  | unit | bool => rfl
  | nat => exact fNatLeStep_eq a b
  | opt _ ih => exact (bAnd_eq _ _).trans (congrArg _ (ih a.2 b.2))
  | prod _ _ ih1 ih2 => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      exact ((bAnd_eq _ _).trans (congrArg (PqAuthRegimeDomain.sumLeB a.1 b.1 && ·)
        ((bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))))).trans
        (Bool.and_assoc _ _ _).symm
  | list _ ih => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (fNatLeStep_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

private noncomputable def aBumpI (k : ℕ) (t : AtT) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t)
    (fun _ x => x) (fun x => x) (fun x => x) (fun b => ⟨b.c, Nat.add b.aI k, b.aN⟩)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2))
    (fun _ r a => (⟨a.1.c, Nat.add a.1.aI k, a.1.aN⟩, r a.2)) (fun _ r => r) t

private theorem aBumpI_eq (k : ℕ) (t : AtT) (a : RShp t) : aBumpI k t a = RShp.bumpI k t a := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private noncomputable def aBumpDiffF (t : AtT) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t)
    (fun _ _ a => a) (fun _ a => a) (fun _ a => a) fNatBumpDiff
    (fun _ r s a => (a.1, r s.2 a.2)) (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (fNatBumpDiff s.1 a.1, r s.2 a.2)) (fun _ r => r) t

private theorem aBumpDiffF_eq (t : AtT) (s a : RShp t) : aBumpDiffF t s a = RShp.bumpDiff t s a := by
  induction t with
  | base s' => cases s' <;> rfl
  | unit | bool => rfl
  | nat => exact fNatBumpDiff_eq s a
  | opt _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1 a.1) (ih2 s.2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1 a.2.1) (ih2 s.2.2 a.2.2))
  | list _ ih => exact Prod.ext (fNatBumpDiff_eq s.1 a.1) (ih s.2 a.2)
  | tbl _ ih => exact ih s a

private noncomputable def aCollapseI (tg : FuelTag) (t : AtT) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t)
    (fun _ x => x) (fun x => x) (fun x => x) (FuelTag.collapseI tg)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2))
    (fun _ r a => (FuelTag.collapseI tg a.1, r a.2)) (fun _ r => r) t

private theorem aCollapseI_eq (tg : FuelTag) (t : AtT) (a : RShp t) :
    aCollapseI tg t a = RShp.collapseI tg t a := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private noncomputable def aNoI (t : AtT) : RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → Bool)
    (fun _ _ => true) (fun _ => true) (fun _ => true) (fun b => Nat.beq b.aI 0)
    (fun _ r a => r a.2) (fun _ _ r1 r2 a => bAnd (r1 a.1) (r2 a.2))
    (fun _ _ r1 r2 a => bAnd (r1 a.2.1) (r2 a.2.2))
    (fun _ r a => bAnd (Nat.beq a.1.aI 0) (r a.2)) (fun _ r => r) t

private theorem aNoI_eq (t : AtT) (a : RShp t) :
    aNoI t a = RShp.le t a (RShp.collapseI (.const 0) t a) := by
  have hLin : ∀ x : LinB, LinB.le x x = true := fun x => by
    simp only [LinB.le, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hNat : ∀ x : NatB, Nat.beq x.aI 0 = NatB.le x (FuelTag.collapseI (.const 0) x) := fun x => by
    rw [← fNatLe_eq]; apply Bool.eq_iff_iff.mpr
    simp only [FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]; omega
  have hOpt : ∀ x : OptTag, PqAuthRegimeDomain.optLeB x x = true := fun x => by cases x <;> rfl
  have hSum : ∀ x : SumTag, PqAuthRegimeDomain.sumLeB x x = true := fun x => by cases x <;> rfl
  induction t with
  | base s => cases s with | pbytes _ | bytes _ => exact (hLin a).symm | _ => rfl
  | unit => rfl
  | bool => cases a <;> rfl
  | nat => exact hNat a
  | opt _ ih => exact (ih a.2).trans (by rw [RShp.le, RShp.collapseI, hOpt, Bool.true_and])
  | prod _ _ ih1 ih2 => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (ih1 a.1) (ih2 a.2))
  | sum _ _ ih1 ih2 =>
      exact (bAnd_eq _ _).trans ((congrArg₂ (· && ·) (ih1 a.2.1) (ih2 a.2.2)).trans
        (by rw [RShp.le, RShp.collapseI, hSum, Bool.true_and]))
  | list _ ih => exact (bAnd_eq _ _).trans (congrArg₂ (· && ·) (hNat a.1) (ih a.2))
  | tbl _ ih => exact ih a

@[reducible] private noncomputable def FAtEnv : List AtT → Type
  | [] => Unit
  | t :: Γ => RShp t × FAtEnv Γ

private noncomputable def fAtEnvOfREnv : ∀ {Γ : List AtT}, REnv Γ → FAtEnv Γ
  | [], .nil => ()
  | _ :: _, .cons a ε => (a, fAtEnvOfREnv ε)

private noncomputable def fAtEnvGet {Γ : List AtT} {t : AtT} (v : Var Γ t) : FAtEnv Γ → RShp t :=
  @Var.rec pqAtomicSig (fun Γ t _ => FAtEnv Γ → RShp t)
    (fun ε => ε.1) (fun _ ih ε => ih ε.2) Γ t v

private theorem fAtEnvGet_ofREnv : ∀ {Γ : List AtT} {t : AtT} (v : Var Γ t) (ε : REnv Γ),
    fAtEnvGet v (fAtEnvOfREnv ε) = ε.get v
  | _ :: _, _, .zero, .cons _ _ => rfl
  | _ :: _, _, .succ v, .cons _ ε => fAtEnvGet_ofREnv v ε

private noncomputable def fAtEnvNoI : ∀ {Γ : List AtT}, FAtEnv Γ → Bool
  | [], _ => true
  | t :: _, (a, ε) => bAnd (aNoI t a) (fAtEnvNoI ε)

private theorem fAtEnvNoI_ofREnv : ∀ {Γ : List AtT} (ε : REnv Γ),
    fAtEnvNoI (fAtEnvOfREnv ε) = ε.noI
  | [], .nil => rfl
  | t :: _, .cons a ε => by
      change bAnd (aNoI t a) (fAtEnvNoI (fAtEnvOfREnv ε)) =
        (RShp.le t a (RShp.collapseI (.const 0) t a) && ε.noI)
      rw [bAnd_eq, aNoI_eq, fAtEnvNoI_ofREnv ε]

private theorem optB_eq_bind {α β : Type} {o1 o2 : Option α} (ho : o1 = o2)
    {f1 f2 : α → Option β} (hf : ∀ x, f1 x = f2 x) :
    optB o1 f1 = (o2 >>= f2) := by
  subst ho; cases o1 with | none => rfl | some x => exact hf x

private noncomputable def evalAtExprFast (litNat : Bool) {Γ : List AtT} {t : AtT}
    (e : Expr pqAtomicOps Γ t) : List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Expr.rec pqAtomicSig pqAtomicOps
    (fun Γ t _ => List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun v ts ε => some (fAtEnvGet v ε, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ =>
      some (bIf litNat (bIf (Nat.ble k 1024) ⟨k, 0, 0⟩ NatB.ofN) NatB.ofN, WorkP.zero, ts))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      let s := fNatAdd ra.1 rb.1
      bIf (fNatFitsOk s) (some (s, fWorkAdd ra.2.1 rb.2.1, rb.2.2)) none)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (ra.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa ts ε => optB (fa ts ε) fun ra =>
      let s := fNatSmul 1024 ra.1
      bIf (fNatFitsOk s) (some (s, ra.2.1, ra.2.2)) none)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (BoolAbs.not ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.and ra.1 rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun {_ t} _ _ _ fc fa fb ts ε => optB (fc ts ε) fun rc => optB (fa rc.2.2 ε) fun ra =>
      optB (fb ra.2.2 ε) fun rb => match rc.1 with
        | BoolAbs.bot => some (aBot t, rc.2.1, rb.2.2)
        | _ => some (aJoinF t ra.1 rb.1, fWorkAdd rc.2.1 (fWorkJoin ra.2.1 rb.2.1), rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some ((ra.1, rb.1), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.1, ra.2.1, ra.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.2, ra.2.1, ra.2.2))
    (fun {_ _ u} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inl, ra.1, aBot u), ra.2.1, ra.2.2))
    (fun {_ t _} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inr, aBot t, ra.1), ra.2.1, ra.2.2))
    (fun {_ t} ts _ => some ((.none, aBot t), WorkP.zero, ts))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some ((OptTag.some, ra.1), ra.2.1, ra.2.2))
    (fun {_ _ u} _ _ _ fe fn fs ts ε => optB (fe ts ε) fun re => optB (fn re.2.2 ε) fun rn =>
      optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (aBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (aJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr ts ε => optB (fe ts ε) fun re => optB (fl re.2.2 (re.1.2.1, ε)) fun rl =>
      optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (aBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (aJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 (ra.1, ε)) fun rb =>
      some (rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun o _ fa ts ε => optB (fa ts ε) fun ra => optB (pqOpEval o ra.1) fun ro =>
      some (ro.1, fWorkAdd ra.2.1 ro.2, ra.2.2))
    (fun {_ t} ts _ => some ((⟨0, 0, 0⟩, aBot t), WorkP.zero, ts))
    (fun {_ t} _ _ fx fl ts ε => optB (fx ts ε) fun rx => optB (fl rx.2.2 ε) fun rl =>
      let ll' : NatB := ⟨Nat.add rl.1.1.c 1, rl.1.1.aI, rl.1.1.aN⟩
      bIf (fNatFitsOk ll') (some ((ll', aJoinF t rx.1 rl.1.2), fWorkAdd rx.2.1 rl.2.1, rl.2.2)) none)
    (fun _ fl ts ε => optB (fl ts ε) fun rl => some (rl.1.1, rl.2.1, rl.2.2))
    (fun _ _ fn fl ts ε => optB (fn ts ε) fun rn => optB (fl rn.2.2 ε) fun rl =>
      some (rl.1, fWorkAdd rn.2.1 rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fa ts0 ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
          some ((tg.toNatB, aJoinF t ra.1.2 rb.1.2), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (ff rl.2.2 (rl.1.2, ε)) fun rf =>
          optB (fWorkMulTag tg rf.2.1) fun wt => some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ _ u} _ _ _ _ fl fz ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fz rl.2.2 ε) fun rz =>
          optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
            bIf (aLeF u rf1.1 rz.1)
              (optB (fWorkMulTag tg rf1.2.1) fun wt => some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
              (let inv0 := aJoinF u rz.1 rf1.1
               optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                 bIf (aLeF u rf2.1 inv0)
                   (optB (fWorkMulTag tg rf2.2.1) fun wt => some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                   (bIf (fAtEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                     (let invI := aBumpDiffF u rf2.1 inv0
                      optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                        bIf (aLeStepF u rf3.1 invI)
                          (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                            some (aCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                          none)
                     none)))
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      some (rm.1, fWorkAdd rm.2.1 ri.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fv ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      optB (fv ri.2.2 ε) fun rv => some (aJoinF t rm.1 rv.1, fWorkAdd (fWorkAdd rm.2.1 ri.2.1) rv.2.1, rv.2.2))
    Γ t e

private theorem bIf_eq_ite {α : Type} {c1 c2 : Bool} (hc : c1 = c2) {t1 t2 e1 e2 : α}
    (ht : t1 = t2) (he : e1 = e2) : bIf c1 t1 e1 = (if c2 = true then t2 else e2) := by
  subst hc; subst ht; subst he; cases c1 <;> rfl

private theorem evalAtExprFast_eq (litNat : Bool) {Γ : List AtT} {t : AtT}
    (e : Expr pqAtomicOps Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    evalAtExprFast litNat e ts (fAtEnvOfREnv ε) = evalExprR litNat ts ε e := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (fAtEnvGet_ofREnv v ε)
  | unit | bool _ => rfl
  | none => exact congrArg (fun x => some ((OptTag.none, x), WorkP.zero, ts)) (aBot_eq _)
  | nil => exact congrArg (fun x => some ((NatB.const 0, x), WorkP.zero, ts)) (aBot_eq _)
  | nat k =>
      dsimp only [evalAtExprFast, evalExprR]
      cases litNat
      · rfl
      · by_cases h : k ≤ 1024
        · simp only [bIf, Nat.ble_eq.mpr h, h, ↓reduceIte, NatB.const]
        · have hf : k.ble 1024 = false := by cases hb : k.ble 1024; rfl; exact absurd (Nat.ble_eq.mp hb) h
          simp only [bIf, hf, h, ↓reduceIte]
  | divK _ _ ih | modK _ _ ih | tconst _ ih => exact ih ts ε
  | not _ ih | fst _ ih | snd _ ih | some _ ih | len _ ih =>
      exact optB_eq_bind (ih ts ε) fun _ => rfl
  | inl _ ih => exact optB_eq_bind (ih ts ε) fun _ => by simp only [aBot_eq]
  | inr _ ih => exact optB_eq_bind (ih ts ε) fun _ => by simp only [aBot_eq]
  | mulK _ _ ih =>
      exact optB_eq_bind (ih ts ε) fun ⟨sa, _, _⟩ => bIf_eq_ite (fNatFitsOk_eq (sa.smul 1024)) rfl rfl
  | op o _ ih =>
      exact optB_eq_bind (ih ts ε) fun ⟨sa, _, _⟩ => optB_eq_bind rfl fun _ => rfl
  | add _ _ iha ihb =>
      exact optB_eq_bind (iha ts ε) fun ⟨sa, _, _⟩ => optB_eq_bind (ihb _ ε) fun ⟨sb, _, _⟩ =>
        bIf_eq_ite (fNatFitsOk_eq (sa.add sb)) rfl rfl
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact optB_eq_bind (iha ts ε) fun _ => optB_eq_bind (ihb _ ε) fun _ => rfl
  | letE _ _ iha ihb =>
      exact optB_eq_bind (iha ts ε) fun ⟨sa, _, _⟩ => optB_eq_bind (ihb _ (.cons sa ε)) fun _ => rfl
  | cons _ _ ihx ihl =>
      exact optB_eq_bind (ihx ts ε) fun ⟨sx, _, _⟩ => optB_eq_bind (ihl _ ε) fun ⟨⟨ll, sl⟩, _, _⟩ => by
        have hll : (⟨Nat.add ll.c 1, ll.aI, ll.aN⟩ : NatB) = ll.add (NatB.const 1) := by
          dsimp only [NatB.add, NatB.const]; simp only [nat_add_eq, Nat.add_zero]
        dsimp only [evalAtExprFast, evalExprR]; rw [hll]
        exact bIf_eq_ite (fNatFitsOk_eq (ll.add (NatB.const 1))) (by simp only [aJoinF_eq, fWorkAdd_eq]) rfl
  | ite _ _ _ ihc iha ihb =>
      exact optB_eq_bind (ihc ts ε) fun ⟨sc, _, _⟩ => optB_eq_bind (iha _ ε) fun _ =>
        optB_eq_bind (ihb _ ε) fun _ => by cases sc <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact optB_eq_bind (ihe ts ε) fun ⟨⟨tg, ae⟩, _, _⟩ => optB_eq_bind (ihn _ ε) fun _ =>
        optB_eq_bind (ihs _ (.cons ae ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum _ _ _ ihe ihl ihr =>
      exact optB_eq_bind (ihe ts ε) fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_eq_bind (ihl _ (.cons al ε)) fun _ => optB_eq_bind (ihr _ (.cons ar ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | appendL _ _ _ iha ihb =>
      cases ts with | nil => rfl | cons _ ts0 =>
        exact optB_eq_bind (iha ts0 ε) fun _ => optB_eq_bind (ihb _ ε) fun _ => by
          simp only [aJoinF_eq, fWorkAdd_eq]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (ihl ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (ihp _ (.cons sl ε)) fun ⟨_, wp, _⟩ =>
            optB_eq_bind (fWorkMulTag_eq tg wp) fun _ => rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (ihl ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (ihz _ ε) fun ⟨sz, _, ts2⟩ =>
            optB_eq_bind (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, wf1, _⟩ =>
              bIf_eq_ite (aLeF_eq _ sf1 sz)
                (optB_eq_bind (fWorkMulTag_eq tg wf1) fun _ => rfl)
                (by
                  rw [aJoinF_eq]
                  refine optB_eq_bind (ihf ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε))) fun ⟨sf2, wf2, _⟩ =>
                    bIf_eq_ite (aLeF_eq _ sf2 _)
                      (optB_eq_bind (fWorkMulTag_eq tg wf2) fun _ => rfl)
                      (bIf_eq_ite (fAtEnvNoI_ofREnv (.cons sl ε))
                        (by
                          rw [aBumpDiffF_eq]
                          refine optB_eq_bind (ihf ts2 (.cons sl (.cons (RShp.bumpDiff _ sf2 (RShp.join _ sz sf1)) ε)))
                            fun ⟨sf3, wf3, _⟩ =>
                            bIf_eq_ite (aLeStepF_eq _ sf3 _)
                              (optB_eq_bind (fWorkMulTag_eq tg wf3) fun _ => by simp only [aCollapseI_eq, fWorkAdd_eq])
                              rfl)
                        rfl))
  | tset _ _ _ ihm ihi ihv =>
      exact optB_eq_bind (ihm ts ε) fun _ => optB_eq_bind (ihi _ ε) fun _ =>
        optB_eq_bind (ihv _ ε) fun _ => by simp only [aJoinF_eq, fWorkAdd_eq]; rfl


private abbrev PrimAtComp := Comp pqAtomicOps pqAuthPrimIface

private noncomputable def evalPrimCompAtFast
    (qryEval : (g : pqAuthPrimIface.Tag) → RShp (pqAuthPrimIface.dom g) → Option (RShp (pqAuthPrimIface.cod g) × WorkP))
    (litNat : Bool) {Γ : List AtT} {t : AtT} (c : PrimAtComp Γ t) :
    List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps pqAuthPrimIface
    (fun Γ t _ => List FuelTag → FAtEnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun e ts ε => evalAtExprFast litNat e ts ε)
    (fun _ _ fc fk ts ε => optB (fc ts ε) fun rc => optB (fk rc.2.2 (rc.1, ε)) fun rk =>
      some (rk.1, fWorkAdd rc.2.1 rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd ts ε => optB (evalAtExprFast litNat b ts ε) fun rb =>
      optB (fc rb.2.2 ε) fun rc => optB (fd rc.2.2 ε) fun rd => match rb.1 with
        | BoolAbs.bot => some (aBot t, rb.2.1, rd.2.2)
        | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
        | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
        | BoolAbs.top => some (aJoinF t rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2))
    (fun {_ _ u} e _ _ fn fs ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (fn re.2.2 ε) fun rn => optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (aBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (aJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} e _ _ fl fr ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (fl re.2.2 (re.1.2.1, ε)) fun rl => optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (aBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (aJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun s e ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (authAtomicSmpEval s re.1) fun rs => some (rs.1, fWorkAdd re.2.1 rs.2, re.2.2))
    (fun g e ts ε => optB (evalAtExprFast litNat e ts ε) fun re =>
      optB (qryEval g re.1) fun rq => some (rq.1, fWorkAdd re.2.1 rq.2, re.2.2))
    (fun {_ t} _ e _ fbd ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat e ts0 ε) fun re =>
          optB (fbd re.2.2 (re.1, ε)) fun rb1 =>
            bIf (aLeF t rb1.1 re.1)
              (optB (fWorkMulTag tg rb1.2.1) fun wt => some (re.1, fWorkAdd re.2.1 wt, rb1.2.2))
              (let inv0 := aJoinF t re.1 rb1.1
               optB (fbd re.2.2 (inv0, ε)) fun rb2 =>
                 bIf (aLeF t rb2.1 inv0)
                   (optB (fWorkMulTag tg rb2.2.1) fun wt => some (inv0, fWorkAdd re.2.1 wt, rb1.2.2))
                   (bIf (fAtEnvNoI ε)
                     (let invI := aBumpI 2 t inv0
                      optB (fbd re.2.2 (invI, ε)) fun rb3 =>
                        bIf (aLeStepF t rb3.1 invI)
                          (optB (fWorkMulTag tg rb3.2.1) fun wt =>
                            some (aCollapseI tg t invI, fWorkAdd re.2.1 wt, rb1.2.2))
                          none)
                     none)))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (ff rl.2.2 (rl.1.2, ε)) fun rf => optB (fWorkMulTag tg rf.2.1) fun wt =>
            some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ t} _ l _ mk fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (evalAtExprFast litNat mk rp.2.2 (rl.1.2, ε)) fun rm =>
            bIf (aLeF t rm.1 rl.1.2)
              (optB (fWorkMulTag tg (fWorkAdd rp.2.1 rm.2.1)) fun wt =>
                some ((BoolAbs.top, (rl.1.1, rl.1.2)), fWorkAdd rl.2.1 wt, rm.2.2))
              (let sj := aJoinF t rl.1.2 rm.1
               optB (fp rl.2.2 (sj, ε)) fun rp2 =>
                 optB (evalAtExprFast litNat mk rp.2.2 (sj, ε)) fun rm2 =>
                   bIf (aLeF t rm2.1 sj)
                     (optB (fWorkMulTag tg (fWorkAdd rp2.2.1 rm2.2.1)) fun wt =>
                       some ((BoolAbs.top, (rl.1.1, sj)), fWorkAdd rl.2.1 wt, rm.2.2))
                     none))
    (fun {_ _ u} _ l z _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalAtExprFast litNat l ts0 ε) fun rl =>
          optB (evalAtExprFast litNat z rl.2.2 ε) fun rz =>
            optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
              bIf (aLeF u rf1.1 rz.1)
                (optB (fWorkMulTag tg rf1.2.1) fun wt =>
                  some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                (let inv0 := aJoinF u rz.1 rf1.1
                 optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                   bIf (aLeF u rf2.1 inv0)
                     (optB (fWorkMulTag tg rf2.2.1) fun wt =>
                       some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                     (bIf (fAtEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                       (let invI := aBumpI 2 u inv0
                        optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                          bIf (aLeStepF u rf3.1 invI)
                            (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                              some (aCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                            none)
                       none)))
    Γ t c

private theorem evalPrimCompAtFast_eq (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval)
    (qryEval : (g : pqAuthPrimIface.Tag) → RShp (pqAuthPrimIface.dom g) → Option (RShp (pqAuthPrimIface.cod g) × WorkP))
    (hQry : ∀ g a, qryEval g a = H.qryEval g a)
    (litNat : Bool) {Γ : List AtT} {t : AtT} (c : PrimAtComp Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    evalPrimCompAtFast qryEval litNat c ts (fAtEnvOfREnv ε) = evalCompR pqAuthPrimIface H litNat ts ε c := by
  induction c generalizing ts with
  | ret e => exact evalAtExprFast_eq litNat e ts ε
  | sample s e =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨se, _, _⟩ =>
        optB_eq_bind (by rw [hSmp]) fun _ => rfl
  | query g e =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨se, _, _⟩ =>
        optB_eq_bind (hQry g se) fun _ => rfl
  | bind _ _ ihc ihk =>
      exact optB_eq_bind (ihc ts ε) fun ⟨sc, _, _⟩ => optB_eq_bind (ihk _ (.cons sc ε)) fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact optB_eq_bind (evalAtExprFast_eq litNat b ts ε) fun ⟨sb, _, _⟩ =>
        optB_eq_bind (ihc _ ε) fun _ => optB_eq_bind (ihd _ ε) fun _ => by
          cases sb <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt e _ _ ihn ihs =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨⟨tg, ae⟩, _, _⟩ =>
        optB_eq_bind (ihn _ ε) fun _ => optB_eq_bind (ihs _ (.cons ae ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum e _ _ ihl ihr =>
      exact optB_eq_bind (evalAtExprFast_eq litNat e ts ε) fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optB_eq_bind (ihl _ (.cons al ε)) fun _ => optB_eq_bind (ihr _ (.cons ar ε)) fun _ => by
          cases tg <;> simp only [aBot_eq, aJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | iter _ e _ ihb =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat e ts0 ε) fun ⟨se, _, ts1⟩ =>
          optB_eq_bind (ihb ts1 (.cons se ε)) fun ⟨sb1, wb1, _⟩ =>
            bIf_eq_ite (aLeF_eq _ sb1 se)
              (optB_eq_bind (fWorkMulTag_eq tg wb1) fun _ => rfl)
              (by
                rw [aJoinF_eq]
                refine optB_eq_bind (ihb ts1 (.cons (RShp.join _ se sb1) ε)) fun ⟨sb2, wb2, _⟩ =>
                  bIf_eq_ite (aLeF_eq _ sb2 _)
                    (optB_eq_bind (fWorkMulTag_eq tg wb2) fun _ => rfl)
                    (bIf_eq_ite (fAtEnvNoI_ofREnv ε)
                      (by
                        rw [aBumpI_eq]
                        refine optB_eq_bind (ihb ts1 (.cons (RShp.bumpI 2 _ (RShp.join _ se sb1)) ε))
                          fun ⟨sb3, wb3, _⟩ =>
                          bIf_eq_ite (aLeStepF_eq _ sb3 _)
                            (optB_eq_bind (fWorkMulTag_eq tg wb3) fun _ => by simp only [aCollapseI_eq, fWorkAdd_eq])
                            rfl)
                      rfl))
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (ihp _ (.cons sl ε)) fun ⟨_, wp, _⟩ =>
            optB_eq_bind (fWorkMulTag_eq tg wp) fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          optB_eq_bind (ihp ts1 (.cons sl ε)) fun ⟨_, wp, ts2⟩ =>
            optB_eq_bind (evalAtExprFast_eq litNat mk ts2 (.cons sl ε)) fun ⟨sm, wm, _⟩ =>
              bIf_eq_ite (aLeF_eq _ sm sl)
                (optB_eq_bind (fWorkMulTag_eq tg (wp.add wm)) fun _ => rfl)
                (by
                  rw [aJoinF_eq]
                  refine optB_eq_bind (ihp ts1 (.cons (RShp.join _ sl sm) ε)) fun ⟨_, wp2, _⟩ =>
                    optB_eq_bind (evalAtExprFast_eq litNat mk ts2 (.cons (RShp.join _ sl sm) ε)) fun ⟨sm2, wm2, _⟩ =>
                      bIf_eq_ite (aLeF_eq _ sm2 _)
                        (optB_eq_bind (fWorkMulTag_eq tg (wp2.add wm2)) fun _ => rfl)
                        rfl)
  | foldM _ l z _ ihf =>
      cases ts with | nil => rfl | cons tg ts0 =>
        exact optB_eq_bind (evalAtExprFast_eq litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, _⟩ =>
          optB_eq_bind (evalAtExprFast_eq litNat z _ ε) fun ⟨sz, _, ts2⟩ =>
            optB_eq_bind (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, wf1, _⟩ =>
              bIf_eq_ite (aLeF_eq _ sf1 sz)
                (optB_eq_bind (fWorkMulTag_eq tg wf1) fun _ => rfl)
                (by
                  rw [aJoinF_eq]
                  refine optB_eq_bind (ihf ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε))) fun ⟨sf2, wf2, _⟩ =>
                    bIf_eq_ite (aLeF_eq _ sf2 _)
                      (optB_eq_bind (fWorkMulTag_eq tg wf2) fun _ => rfl)
                      (bIf_eq_ite (fAtEnvNoI_ofREnv (.cons sl ε))
                        (by
                          rw [aBumpI_eq]
                          refine optB_eq_bind (ihf ts2 (.cons sl (.cons (RShp.bumpI 2 _ (RShp.join _ sz sf1)) ε)))
                            fun ⟨sf3, wf3, _⟩ =>
                            bIf_eq_ite (aLeStepF_eq _ sf3 _)
                              (optB_eq_bind (fWorkMulTag_eq tg wf3) fun _ => by simp only [aCollapseI_eq, fWorkAdd_eq])
                              rfl)
                        rfl))


private noncomputable def checkWp1A {t : AtT} (outS : RShp t) (c0 cOn cRo cCap : ℕ) :
    Option (RShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => bAnd (aLeF t s outS) (fWpOkG c0 0 cOn 0 cRo cCap wp)
  | _ => false

private noncomputable def checkWp2A {t1 t2 : AtT} (out1 : RShp t1) (out2 : RShp t2)
    (c0 cOn cRo cCap : ℕ) : Option ((RShp t1 × RShp t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), wp, []) =>
      bAnd (aLeF t1 s1 out1) (bAnd (aLeF t2 s2 out2) (fWpOkG c0 0 cOn 0 cRo cCap wp))
  | _ => false

private noncomputable def checkHon2A {t1 t2 : AtT} (out1 : RShp t1) (out2 : RShp t2) :
    Option ((RShp t1 × RShp t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), _, []) => bAnd (aLeF t1 s1 out1) (aLeF t2 s2 out2)
  | _ => false

private theorem checkWp1_at {Γ : List AtT} {t : AtT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (ts : List FuelTag) (ε : REnv Γ) (outS : RShp t) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1A outS c0 c1 c2 c3 (evalPrimCompAtFast H.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkWp1 outS c0 c1 c2 c3 (evalCompR pqAuthPrimIface H true ts ε c) = true := by
  rw [← evalPrimCompAtFast_eq H hSmp H.qryEval (fun _ _ => rfl) true c ts ε]
  cases hr : evalPrimCompAtFast H.qryEval true c ts (fAtEnvOfREnv ε) with
  | none => rw [hr] at h; cases h
  | some r =>
      rcases r with ⟨sr, wp, ts'⟩
      cases ts' with
      | cons _ _ => rw [hr] at h; cases h
      | nil =>
          rw [hr] at h
          dsimp only [checkWp1A] at h
          dsimp only [checkWp1, PqAuthRegimeArms.wpOk]
          rw [← aLeF_eq, ← fWpOkG_eq]
          exact (bAnd_eq _ _).symm.trans h

private theorem checkWp2_at {Γ : List AtT} {t1 t2 : AtT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqAtomicOps pqAuthPrimIface Γ (.prod t1 t2))
    (ts : List FuelTag) (ε : REnv Γ) (out1 : RShp t1) (out2 : RShp t2) (c0 c1 c2 c3 : ℕ)
    (h : checkWp2A out1 out2 c0 c1 c2 c3 (evalPrimCompAtFast H.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkWp2 out1 out2 c0 c1 c2 c3 (evalCompR pqAuthPrimIface H true ts ε c) = true := by
  rw [← evalPrimCompAtFast_eq H hSmp H.qryEval (fun _ _ => rfl) true c ts ε]
  cases hr : evalPrimCompAtFast H.qryEval true c ts (fAtEnvOfREnv ε) with
  | none => rw [hr] at h; cases h
  | some r =>
      rcases r with ⟨⟨s1, s2⟩, wp, ts'⟩
      cases ts' with
      | cons _ _ => rw [hr] at h; cases h
      | nil =>
          rw [hr] at h
          dsimp only [checkWp2A] at h
          dsimp only [checkWp2, PqAuthRegimeArms.wpOk]
          rw [← aLeF_eq, ← aLeF_eq, ← fWpOkG_eq, Bool.and_assoc]
          exact (bAnd_eq _ _).symm.trans ((congrArg (bAnd _) (bAnd_eq _ _).symm).trans h)

private theorem checkHon2_at {Γ : List AtT} {t1 t2 : AtT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqAtomicOps pqAuthPrimIface Γ (.prod t1 t2))
    (ts : List FuelTag) (ε : REnv Γ) (out1 : RShp t1) (out2 : RShp t2)
    (h : checkHon2A out1 out2 (evalPrimCompAtFast H.qryEval true c ts (fAtEnvOfREnv ε)) = true) :
    checkHon2 out1 out2 (evalCompR pqAuthPrimIface H true ts ε c) = true := by
  rw [← evalPrimCompAtFast_eq H hSmp H.qryEval (fun _ _ => rfl) true c ts ε]
  cases hr : evalPrimCompAtFast H.qryEval true c ts (fAtEnvOfREnv ε) with
  | none => rw [hr] at h; cases h
  | some r =>
      rcases r with ⟨⟨s1, s2⟩, wp, ts'⟩
      cases ts' with
      | cons _ _ => rw [hr] at h; cases h
      | nil =>
          rw [hr] at h
          dsimp only [checkHon2A] at h
          dsimp only [checkHon2]
          rw [← aLeF_eq, ← aLeF_eq]
          exact (bAnd_eq _ _).symm.trans h

/-! ### Fast `compQPred` (`shcr_inRange_*` & `compQFit_clampPhase3_resume`) -/

private noncomputable def compQPredFast {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (P : I.Tag → Bool) {Γ : List AtT} {t : AtT} (c : Comp pqAtomicOps I Γ t) : Bool :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps I (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ fc fk => bAnd fc fk)
    (fun _ _ _ fc fd => bAnd fc fd)
    (fun _ _ _ fn fs => bAnd fn fs)
    (fun _ _ _ fl fr => bAnd fl fr)
    (fun _ _ => true)
    (fun g _ => P g)
    (fun _ _ _ fb => fb)
    (fun _ _ _ fb => fb)
    (fun _ _ _ fb => fb)
    (fun _ _ _ fb => fb)
    (fun _ _ _ _ fp => fp)
    (fun _ _ _ _ ff => ff)
    Γ t c

private theorem compQPred_eq_fast {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {P PF : I.Tag → Bool} (hP : ∀ g, P g = PF g) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), compQPred P c = compQPredFast I PF c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g _ => hP g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      change (compQPred P c && compQPred P k) = bAnd (compQPredFast I PF c) (compQPredFast I PF k)
      rw [bAnd_eq, ← compQPred_eq_fast I hP c, ← compQPred_eq_fast I hP k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQPred_eq_fast I hP b

private noncomputable def legCompQPredFast (PL : pqPrimIface.Tag → Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) : Bool :=
  @Comp.rec pqSig _ _ pqxdhOps pqPrimIface (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ fc fk => bAnd fc fk)
    (fun _ _ _ fc fd => bAnd fc fd)
    (fun _ _ _ fn fs => bAnd fn fs)
    (fun _ _ _ fl fr => bAnd fl fr)
    (fun _ _ => true)
    (fun g _ => PL g)
    (fun _ _ _ fb => fb)
    (fun _ _ _ fb => fb)
    (fun _ _ _ fb => fb)
    (fun _ _ _ fb => fb)
    (fun _ _ _ _ fp => fp)
    (fun _ _ _ _ ff => ff)
    Γ t c

private theorem compQPred_compRename' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (P : I.Tag → Bool) {Γ Δ : List AtT} {t : AtT} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (c : Comp pqAtomicOps I Γ t) :
    compQPred P (compRename ξ c) = compQPred P c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, compQPred, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compRename, compQPred, ih]

private theorem compQPred_mapSamp_prim (P : pqAuthPrimIface.Tag → Bool) {Γ : List AtT} (s : PSamp) :
    compQPred P (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp aiAuthPrim s (Γ := Γ)) = true := by
  cases s <;> rfl

private def legPrimInRangeFast (W : CanonComp.CanonWidths) : _root_.SignalPqxdh.LegacyCosted.PTag → Bool
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen | .kemKeyGen | .kemEncaps | .kemDecaps
  | .rootCreateChain | .chainKdfSeed | .chainKdfNext => true
  | .sigSign m | .sigVerify m => Nat.ble m.val W.sig.val
  | .hkdfDerive96 m => Nat.ble m.val W.hkdf.val
  | .spqrInitSend p c => bAnd (Nat.ble W.spqrP.val p.val) (Nat.ble W.spqrC.val c.val)
  | .spqrInitRecv p c => bAnd (Nat.ble W.spqrP.val p.val) (Nat.ble c.val W.spqrRecvC.val)
  | .deriveMsgKeys s => Nat.ble s.val W.dmk.val
  | .aeadEnc a m c => bAnd (Nat.ble a.val W.encA.val) (bAnd (Nat.ble m.val W.encM.val) (Nat.ble W.encC.val c.val))
  | .aeadDec a c m => bAnd (Nat.ble a.val W.decA.val) (bAnd (Nat.ble c.val W.decC.val) (Nat.ble W.decM.val m.val))

private theorem compQPred_mapPrim_inRange (W : CanonComp.CanonWidths) :
    ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      compQPred (authPTagInRangeB W) (mapComp tlAuthPrim c) = legCompQPredFast (legPrimInRangeFast W) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => compQPred_mapSamp_prim (authPTagInRangeB W) s
  | _, _, .query g _ => by
      cases g with
      | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps
      | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
      | sigSign _ | sigVerify _ | hkdfDerive96 _ | deriveMsgKeys _ =>
          exact Bool.eq_iff_iff.mpr (by simp only [mapComp, tlAuthPrim, compQPred, authPTagInRangeB, legCompQPredFast, legPrimInRangeFast,
            Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery, Nat.ble_eq, decide_eq_true_eq])
      | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
          exact Bool.eq_iff_iff.mpr (by simp only [mapComp, tlAuthPrim, compQPred, authPTagInRangeB, legCompQPredFast, legPrimInRangeFast,
            Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery, bAnd_eq, Bool.and_eq_true,
            Nat.ble_eq, decide_eq_true_eq])
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      change (compQPred (authPTagInRangeB W) (mapComp tlAuthPrim c) && compQPred (authPTagInRangeB W) (mapComp tlAuthPrim k)) =
        bAnd (legCompQPredFast (legPrimInRangeFast W) c) (legCompQPredFast (legPrimInRangeFast W) k)
      rw [bAnd_eq, compQPred_mapPrim_inRange W c, compQPred_mapPrim_inRange W k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQPred_mapPrim_inRange W b

private theorem compQPred_of_noQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (P : I.Tag → Bool) {Γ t} (c : Comp pqAtomicOps I Γ t)
    (h : compQPred (fun _ => false) c = true) : compQPred P c = true := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => simp [compQPred] at h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQPred, Bool.and_eq_true] at h ⊢
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih h

private theorem compQPred_syncShcr_noQ (cap : ℕ) {Γ : List AtT} (scsE roBothE) :
    compQPred (fun _ => false) (syncShcrShadowRespC cap (Γ := Γ) scsE roBothE) = true := by
  rw [compQPred_eq_fast pqAuthPrimIface (fun _ => rfl)]; krfl

private theorem compQPred_roBase_noQ (cap : ℕ) {Γ : List AtT} (stE xE) :
    compQPred (fun _ => false) (roBaseShadowArmC aiAuthPrim cap (Γ := Γ) stE xE) = true := by
  rw [compQPred_eq_fast pqAuthPrimIface (fun _ => rfl)]; krfl

private theorem compQPred_roRootBase_noQ (cap : ℕ) {Γ : List AtT} (stE xE) :
    compQPred (fun _ => false) (roRootBaseShadowArmC aiAuthPrim cap (Γ := Γ) stE xE) = true := by
  rw [compQPred_eq_fast pqAuthPrimIface (fun _ => rfl)]; krfl

private theorem compQPred_liftAuthPrim1 {a r : PT} {Γ : List AtT}
    (c : Comp pqxdhOps pqPrimIface [a] r) (e : Expr pqAtomicOps Γ (embedTy a))
    (h : legCompQPredFast (legPrimInRangeFast tightWidths) c = true) :
    compQPred (authPTagInRangeB tightWidths) (liftAuthPrim1 c e) = true := by
  dsimp only [liftAuthPrim1, compQPred]
  rw [Bool.true_and, compQPred_compRename', compQPred_mapPrim_inRange]
  exact h

private theorem compQPred_shcrBaseArmC (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS) {Γ : List AtT}
    (h : legCompQPredFast (legPrimInRangeFast tightWidths)
      (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x => step st x :
        Comp pqxdhOps pqPrimIface [.prod authStateTy arg] RS) = true) :
    compQPred (authPTagInRangeB tightWidths) (shcrBaseArmC S step (Γ := Γ)) = true := by
  dsimp only [shcrBaseArmC, compQPred]
  rw [Bool.and_true]
  exact compQPred_liftAuthPrim1 _ _ h

private theorem compQPred_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (P : I.Tag → Bool) {Γ : List AtT} {r : AtT} (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12}
    (h1 : compQPred P a1 = true) (h2 : compQPred P a2 = true) (h3 : compQPred P a3 = true)
    (h4 : compQPred P a4 = true) (h5 : compQPred P a5 = true) (h6 : compQPred P a6 = true)
    (h7 : compQPred P a7 = true) (h8 : compQPred P a8 = true) (h9 : compQPred P a9 = true)
    (h10 : compQPred P a10 = true) (h11 : compQPred P a11 = true) (h12 : compQPred P a12 = true) :
    compQPred P (dispatchAuthQ (I := I) (out := r) qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  simp only [dispatchAuthQ, compQPred, compQPred_compRename', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.and_self]

end FastShcrEval


private abbrev shcrResBody (F : AuthKindFuels) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy (.prod pauseTy (.prod (.base (.bytes 32)) (.base (.bytes 1568))))]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.authRespTy shcrStTy) :=
  letV (.fst (.var .zero)) fun s =>
  letV (.fst (.snd (.var (.succ .zero)))) fun d =>
  letV (.snd (.snd (.var (.succ (.succ .zero))))) fun sc => shcrResumeKC F.K_on1 F.K_ro sc d s

private def shcrResCoreC (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface
      [.prod (embedTy shcrStTy) (.prod ShcrPauseTy ShcrIn2Ty)]
      (.prod authRespAtomicTy (embedTy shcrStTy)) :=
  rawPrimLift1 (shcrResBody F)

section DirectShcrEvalCerts
attribute [local irreducible] checkWp1 checkWp2 checkShort checkHon1 checkHon2
  evalCompR evalCompRPrim

private theorem eval_shcrResCore_dom (F : AuthKindFuels) :
    checkWp2 respOnOutW (shcrStShpW nNext) 2605031200 95400 159100 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [r1, r1, o1p, o1p]
        (.cons (shcrStShpW n0N, (pauseW, (b32, b1568))) .nil) (shcrResCoreC F)) = true :=
  checkWp2_shcr_dom (shcrResBody F) [r1, r1, o1p, o1p]
    (shcrStShpW n0N, (pauseW, (b32, b1568))) respOnOutW (shcrStShpW nNext) 2605031200 95400 159100 0 (by krfl)

private theorem eval_shcrResCore_short (F : AuthKindFuels) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true [r1, r1, o1p, o1p]
      (.cons (shcrStShpW n0N, (pauseW, (b32, b1568))) .nil) (shcrResCoreC F)) = true :=
  checkShort_shcr_short (shcrResBody F) [r1, r1, o1p, o1p] (shcrStShpW n0N, (pauseW, (b32, b1568))) (by krfl)

private theorem eval_shcrResCore_hon (F : AuthKindFuels) (S : Setup) :
    checkHon2 (t1 := authRespAtomicTy) (respSendOutH S) (shcrStShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [r1, r1, o1p, o1p]
        (.cons (shcrStShpH n0N, (pauseH, (b32, b1568))) .nil) (shcrResCoreC F)) = true :=
  checkHon2_shcr_hon (shcrResBody F) [r1, r1, o1p, o1p]
    (shcrStShpH n0N, (pauseH, (b32, b1568))) (respSendOutH S) (shcrStShpH nNext) (by krfl)

end DirectShcrEvalCerts

private abbrev shcrGenSpkBody (S : Setup) (F : AuthKindFuels) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy (.prod .nat .nat)]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.authRespTy shcrStTy) :=
  letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x => shcrGenSpkB S F.K_on s x

private def shcrGenSpkCoreC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (embedTy shcrStTy) (.prod .nat .nat)]
      (.prod authRespAtomicTy (embedTy shcrStTy)) :=
  rawPrimLift1 (shcrGenSpkBody S F)

section DirectShcrGenSpkCerts
attribute [local irreducible] checkWp2 checkShort checkHon2 evalCompR evalCompRPrim

private theorem eval_shcrGenSpk_dom (S : Setup) (F : AuthKindFuels) :
    checkWp2 respOnOutW (shcrStShpW nNext) 78515000 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [o1, o1, o1, o1, o1, o1]
        (.cons (shcrStShpW n0N, (NatB.ofN, NatB.ofN)) .nil) (shcrGenSpkCoreC S F)) = true :=
  checkWp2_shcr_dom (shcrGenSpkBody S F) [o1, o1, o1, o1, o1, o1]
    (shcrStShpW n0N, (NatB.ofN, NatB.ofN)) respOnOutW (shcrStShpW nNext) 78515000 0 0 0 (by krfl)

private theorem eval_shcrGenSpk_short (S : Setup) (F : AuthKindFuels) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true [o1, o1, o1, o1, o1, o1]
      (.cons (shcrStShpW n0N, (NatB.ofN, NatB.ofN)) .nil) (shcrGenSpkCoreC S F)) = true :=
  checkShort_shcr_short (shcrGenSpkBody S F) [o1, o1, o1, o1, o1, o1] (shcrStShpW n0N, (NatB.ofN, NatB.ofN)) (by krfl)

private theorem eval_shcrGenSpk_hon (S : Setup) (F : AuthKindFuels) :
    checkHon2 (t1 := authRespAtomicTy) (respBaseOutH S) (shcrStShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [o1, o1, o1, o1, o1, o1]
        (.cons (shcrStShpH n0N, (NatB.ofN, NatB.ofN)) .nil) (shcrGenSpkCoreC S F)) = true :=
  checkHon2_shcr_hon (shcrGenSpkBody S F) [o1, o1, o1, o1, o1, o1]
    (shcrStShpH n0N, (NatB.ofN, NatB.ofN)) (respBaseOutH S) (shcrStShpH nNext) (by krfl)

end DirectShcrGenSpkCerts

private def tryPauseWrap (S : Setup) (K : ℕ) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy] (.opt (.prod (B 1568) pauseTy)) :=
  letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
  bindV (tryPauseC S K opk s x) fun p =>
  .ret (eCaseOpt (v p) .noneE fun d => .someE (.pair (buPqspkB (pdBu (v d))) (v d)))

private def tryPauseWrapC (S : Setup) (K : ℕ) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (embedTy shcrStTy) authSendQAtomicTy]
      (embedTy (.opt (.prod (B 1568) pauseTy))) :=
  rawPrimLift1 (tryPauseWrap S K opk)

section DirectShcrPauseCerts
attribute [local irreducible] checkWp1 checkShort checkHon1 evalCompR evalCompRPrim

private theorem eval_shcrTryPauseWrap_dom (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkWp1 (OptTag.any, (bMaxM, pauseW)) 498345000 378547000 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true (List.replicate 10 o1)
        (.cons (shcrStShpW n0N, sendShW) .nil) (tryPauseWrapC S F.K_on opk)) = true :=
  checkWp1_shcr_dom (tryPauseWrap S F.K_on opk) (List.replicate 10 o1)
    (shcrStShpW n0N, sendShW) (OptTag.any, (bMaxM, pauseW)) 498345000 378547000 0 0 (by cases opk <;> krfl)

private theorem eval_shcrTryPauseWrap_short (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true (List.replicate 10 o1)
      (.cons (shcrStShpW n0N, sendShW) .nil) (tryPauseWrapC S F.K_on opk)) = true :=
  checkShort_shcr_short (tryPauseWrap S F.K_on opk) (List.replicate 10 o1) (shcrStShpW n0N, sendShW) (by cases opk <;> krfl)

private theorem eval_shcrTryPauseWrap_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon1 (OptTag.any, (bMaxM, pauseH))
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (List.replicate 10 o1)
        (.cons (shcrStShpH n0N, sendShH) .nil) (tryPauseWrapC S F.K_on opk)) = true :=
  checkHon1_shcr_hon (tryPauseWrap S F.K_on opk) (List.replicate 10 o1)
    (shcrStShpH n0N, sendShH) (OptTag.any, (bMaxM, pauseH)) (by cases opk <;> krfl)

end DirectShcrPauseCerts

private abbrev shcrSendBody (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy sendQTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.authRespTy shcrStTy) :=
  letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x => shcrSendKC S F.K_on F.K_ro opk s x

private def shcrSendCoreC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (embedTy shcrStTy) authSendQAtomicTy]
      (.prod authRespAtomicTy (embedTy shcrStTy)) :=
  rawPrimLift1 (shcrSendBody S F opk)

section DirectShcrSendCerts
attribute [local irreducible] checkWp2 checkShort checkHon2 evalCompR evalCompRPrim

private theorem eval_shcrSend_dom (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkWp2 respOnOutW (shcrStShpW nNext) 3475163500 77102000 222200 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true (List.replicate 10 o1 ++ [r1, r1, o1, o1])
        (.cons (shcrStShpW n0N, sendShW) .nil) (shcrSendCoreC S F opk)) = true :=
  checkWp2_shcr_dom (shcrSendBody S F opk) (List.replicate 10 o1 ++ [r1, r1, o1, o1])
    (shcrStShpW n0N, sendShW) respOnOutW (shcrStShpW nNext) 3475163500 77102000 222200 0 (by cases opk <;> krfl)

private theorem eval_shcrSend_short (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true (List.replicate 10 o1 ++ [r1, r1, o1, o1])
      (.cons (shcrStShpW n0N, sendShW) .nil) (shcrSendCoreC S F opk)) = true :=
  checkShort_shcr_short (shcrSendBody S F opk) (List.replicate 10 o1 ++ [r1, r1, o1, o1]) (shcrStShpW n0N, sendShW) (by cases opk <;> krfl)

private theorem eval_shcrSend_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon2 (t1 := authRespAtomicTy) (respSendOutH S) (shcrStShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (List.replicate 10 o1 ++ [r1, r1, o1, o1])
        (.cons (shcrStShpH n0N, sendShH) .nil) (shcrSendCoreC S F opk)) = true :=
  checkHon2_shcr_hon (shcrSendBody S F opk) (List.replicate 10 o1 ++ [r1, r1, o1, o1])
    (shcrStShpH n0N, sendShH) (respSendOutH S) (shcrStShpH nNext) (by cases opk <;> krfl)

end DirectShcrSendCerts

private abbrev shcrRecvBody (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqxdhOps pqPrimIface [.prod shcrStTy recvQTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.authRespTy shcrStTy) :=
  letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x => shcrAcceptKB S F.K_on F.K_ro opk s x

private def shcrRecvCoreC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (embedTy shcrStTy) authRecvQAtomicTy]
      (.prod authRespAtomicTy (embedTy shcrStTy)) :=
  rawPrimLift1 (shcrRecvBody S F opk)

section DirectShcrRecvCerts
attribute [local irreducible] checkWp2 checkShort checkHon2 evalCompR evalCompRPrim

private theorem eval_shcrRecv_dom (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkWp2 respOnOutW (shcrStShpW nNext) 2591693500 151680000 190700 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true (tsRecv opk)
        (.cons (shcrStShpW n0N, recvShW) .nil) (shcrRecvCoreC S F opk)) = true :=
  checkWp2_shcr_dom (shcrRecvBody S F opk) (tsRecv opk)
    (shcrStShpW n0N, recvShW) respOnOutW (shcrStShpW nNext) 2591693500 151680000 190700 0 (by cases opk <;> krfl)

private theorem eval_shcrRecv_short (S : Setup) (F : AuthKindFuels) (opk : Bool) (fi : Fin 3) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true (tsRecv opk)
      (.cons (shcrStShpW n0N, recvSh3 fi) .nil) (shcrRecvCoreC S F opk)) = true :=
  checkShort_shcr_short (shcrRecvBody S F opk) (tsRecv opk) (shcrStShpW n0N, recvSh3 fi) (by cases opk <;> fin_cases fi <;> krfl)

private theorem eval_shcrRecv_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon2 (t1 := authRespAtomicTy) (respRecvOutH S) (shcrStShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsRecv opk)
        (.cons (shcrStShpH n0N, recvShH) .nil) (shcrRecvCoreC S F opk)) = true :=
  checkHon2_shcr_hon (shcrRecvBody S F opk) (tsRecv opk)
    (shcrStShpH n0N, recvShH) (respRecvOutH S) (shcrStShpH nNext) (by cases opk <;> krfl)

private theorem eval_shcrRecv_shortKemH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon2 (t1 := authRespAtomicTy) (respRecvShortKemOutH S) (shcrStShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsRecv opk)
        (.cons (shcrStShpH n0N, recvShShortH) .nil) (shcrRecvCoreC S F opk)) = true :=
  checkHon2_shcr_hon (shcrRecvBody S F opk) (tsRecv opk)
    (shcrStShpH n0N, recvShShortH) (respRecvShortKemOutH S) (shcrStShpH nNext) (by cases opk <;> krfl)

end DirectShcrRecvCerts

private def roBodyC (cap : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [.prod authBaseShadowStTy (PB 192)]
      (.prod authRespAtomicTy authBaseShadowStTy) :=
  .bind (roShadowStepC aiAuthPrim cap (baseRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0))
    (.ret (.pair (aDrKeyAtomicE (.fst .v0))
      (.pair (baseSetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
        (.pair (.snd (.snd .v0)) (.snd (.snd (.fst .v1)))))))

private def roRootBodyC (cap : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [.prod authBaseShadowStTy (.prod (PB 32) (PB 32))]
      (.prod authRespAtomicTy authBaseShadowStTy) :=
  .bind (roRootShadowStepC aiAuthPrim cap (baseRootRoCacheE (.fst (.fst .v0)))
      (.snd (.snd (.fst .v0))) (.snd .v0))
    (.ret (.pair (aRootKdfAtomicE (.fst .v0))
      (.pair (baseSetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
        (.pair (.fst (.snd (.fst .v1))) (.snd (.snd .v0))))))

private theorem eval_syncBody_dom (cap : ℕ) :
    checkWp1 (roBothAvlShpW nNext) 759800 0 0 22274000
      (evalCompR pqAuthPrimIface pqPrimHooksDom true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqAuthPrimIface) cap)) = true :=
  checkWp1_at pqPrimHooksDom rfl (syncBodyC (I := pqAuthPrimIface) cap) tsSync
    (.cons ((nNext, (bMaxM, (b32, (b32, b32)))), ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
    (roBothAvlShpW nNext) 759800 0 0 22274000 (by krfl)

private theorem eval_syncBody_hon (cap : ℕ) :
    checkWp1 (roBothAvlShpW nNext) 759800 0 0 22274000
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqAuthPrimIface) cap)) = true :=
  checkWp1_at pqPrimHooksHonest rfl (syncBodyC (I := pqAuthPrimIface) cap) tsSync
    (.cons ((nNext, (bMaxM, (b32, (b32, b32)))), ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
    (roBothAvlShpW nNext) 759800 0 0 22274000 (by krfl)

private theorem eval_roBody_dom (cap : ℕ) :
    checkWp2 respOffOutW baseShNextW 257600 0 0 7341000
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [cK, cK]
        (.cons (baseShW, bMaxM) .nil) (roBodyC cap)) = true :=
  checkWp2_at pqPrimHooksDom rfl (roBodyC cap) [cK, cK]
    (.cons (baseShW, bMaxM) .nil) respOffOutW baseShNextW 257600 0 0 7341000 (by krfl)

private theorem eval_roBody_hon (cap : ℕ) (S : Setup) :
    checkHon2 (t1 := authRespAtomicTy) (respBaseOutH S) baseShNextH
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [cK, cK]
        (.cons (baseShH, bMaxM) .nil) (roBodyC cap)) = true :=
  checkHon2_at pqPrimHooksHonest rfl (roBodyC cap) [cK, cK]
    (.cons (baseShH, bMaxM) .nil) (respBaseOutH S) baseShNextH (by krfl)

private theorem eval_roRootBody_dom (cap : ℕ) :
    checkWp2 respOffOutW baseShNextW 509500 0 0 14934000
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [cK, cK]
        (.cons (baseShW, (bMaxM, bMaxM)) .nil) (roRootBodyC cap)) = true :=
  checkWp2_at pqPrimHooksDom rfl (roRootBodyC cap) [cK, cK]
    (.cons (baseShW, (bMaxM, bMaxM)) .nil) respOffOutW baseShNextW 509500 0 0 14934000 (by krfl)

private theorem eval_roRootBody_hon (cap : ℕ) (S : Setup) :
    checkHon2 (t1 := authRespAtomicTy) (respBaseOutH S) baseShNextH
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [cK, cK]
        (.cons (baseShH, (bMaxM, bMaxM)) .nil) (roRootBodyC cap)) = true :=
  checkHon2_at pqPrimHooksHonest rfl (roRootBodyC cap) [cK, cK]
    (.cons (baseShH, (bMaxM, bMaxM)) .nil) (respBaseOutH S) baseShNextH (by krfl)

private theorem shcr_inRange_init (S : Setup) (b : QueryBudget) :
    compQPred (authPTagInRangeB tightWidths) (clampPhase1 (shcrKindInitC S b)) = true := by
  by_cases h0 : S.N_spk_tot * min b.q_total S.N_send_tot = 0 <;>
    simp only [clampPhase1, shcrKindInitC, shcrInit1KeyC, h0, ↓reduceIte] <;> krfl

private theorem shcr_inRange_cd (S : Setup) (F : AuthKindFuels) :
    compQPred (authPTagInRangeB tightWidths) (shcrKindChDoneC S F) = true := by krfl
private theorem shcr_inRange_fin (S : Setup) (F : AuthKindFuels) :
    compQPred (authPTagInRangeB tightWidths) (clampPhase3 (shcrKindFinishC S F)) = true := by krfl
private theorem shcr_inRange_res (S : Setup) (F : AuthKindFuels) :
    compQPred (authPTagInRangeB tightWidths) (clampPhase3 (shcrKindResumeC S F)) = true := by
  dsimp only [clampPhase3, shcrKindResumeC]
  simp only [show PqCanonClampIn.needsClamp ((PB 32).prod (PB 1568)) = true from rfl, ↓reduceIte,
    compQPred, compQPred_compRename', Bool.true_and]
  rw [compQPred_liftAuthPrim1 _ _ (by krfl)]
  exact (Bool.true_and _).trans (compQPred_of_noQ _ _ (compQPred_syncShcr_noQ _ _ _))

private theorem shcr_inRange_post (S : Setup) (F : AuthKindFuels) :
    compQPred (authPTagInRangeB tightWidths) (shcrKindHandlePostC S F) = true := by
  dsimp only [shcrKindHandlePostC]
  refine compQPred_dispatchAuthQ _ _
    (compQPred_shcrBaseArmC S _ (by krfl))
    (compQPred_shcrBaseArmC S _ (by krfl))
    (by dsimp only [compQPred]; rw [Bool.and_true]; exact compQPred_liftAuthPrim1 _ _ (by krfl))
    (compQPred_shcrBaseArmC S _ (by krfl))
    (by dsimp only [compQPred]; rw [compQPred_liftAuthPrim1 _ _ (by krfl)]; exact (Bool.true_and _).trans (compQPred_of_noQ _ _ (compQPred_syncShcr_noQ _ _ _)))
    (by dsimp only [compQPred]; rw [compQPred_liftAuthPrim1 _ _ (by krfl)]; exact (Bool.true_and _).trans (compQPred_of_noQ _ _ (compQPred_syncShcr_noQ _ _ _)))
    (by dsimp only [compQPred]; rw [compQPred_liftAuthPrim1 _ _ (by krfl)]; exact (Bool.true_and _).trans (compQPred_of_noQ _ _ (compQPred_syncShcr_noQ _ _ _)))
    (by dsimp only [compQPred]; rw [compQPred_liftAuthPrim1 _ _ (by krfl)]; exact (Bool.true_and _).trans (compQPred_of_noQ _ _ (compQPred_syncShcr_noQ _ _ _)))
    (by dsimp only [compQPred]; rw [Bool.and_true]; exact compQPred_of_noQ _ _ (compQPred_roBase_noQ _ _ _))
    (by dsimp only [compQPred]; rw [Bool.and_true]; exact compQPred_of_noQ _ _ (compQPred_roRootBase_noQ _ _ _))
    rfl
    (compQPred_shcrBaseArmC S _ (by krfl))

private theorem shcr_inRange_pre (S : Setup) (F : AuthKindFuels) :
    compQPred (authPTagInRangeB tightWidths) (shcrKindHandlePreC S F) = true := by
  dsimp only [shcrKindHandlePreC]
  refine compQPred_dispatchAuthQ _ _
    (by dsimp only [compQPred]; rw [Bool.and_true]; exact compQPred_shcrBaseArmC S _ (by krfl))
    (by dsimp only [compQPred]; rw [Bool.and_true]; exact compQPred_shcrBaseArmC S _ (by krfl))
    (by dsimp only [compQPred]; rw [Bool.and_true, Bool.and_true]; exact compQPred_liftAuthPrim1 _ _ (by krfl))
    (by dsimp only [compQPred]; rw [Bool.and_true]; exact compQPred_shcrBaseArmC S _ (by krfl))
    (by dsimp only [compQPred]; rw [compQPred_liftAuthPrim1 _ _ (by krfl), compQPred_liftAuthPrim1 _ _ (by krfl), Bool.true_and, Bool.and_true, Bool.true_and, Bool.and_true]
        exact compQPred_of_noQ _ _ (compQPred_syncShcr_noQ _ _ _))
    (by dsimp only [compQPred]; rw [compQPred_liftAuthPrim1 _ _ (by krfl), compQPred_liftAuthPrim1 _ _ (by krfl), Bool.true_and, Bool.and_true, Bool.true_and, Bool.and_true]
        exact compQPred_of_noQ _ _ (compQPred_syncShcr_noQ _ _ _))
    (by dsimp only [compQPred]; rw [Bool.and_true, compQPred_liftAuthPrim1 _ _ (by krfl)]
        exact (Bool.true_and _).trans (compQPred_of_noQ _ _ (compQPred_syncShcr_noQ _ _ _)))
    (by dsimp only [compQPred]; rw [Bool.and_true, compQPred_liftAuthPrim1 _ _ (by krfl)]
        exact (Bool.true_and _).trans (compQPred_of_noQ _ _ (compQPred_syncShcr_noQ _ _ _)))
    (by dsimp only [compQPred]; rw [Bool.and_true, Bool.and_true]; exact compQPred_of_noQ _ _ (compQPred_roBase_noQ _ _ _))
    (by dsimp only [compQPred]; rw [Bool.and_true, Bool.and_true]; exact compQPred_of_noQ _ _ (compQPred_roRootBase_noQ _ _ _))
    rfl
    (by dsimp only [compQPred]; rw [Bool.and_true]; exact compQPred_shcrBaseArmC S _ (by krfl))

private theorem shcr_lits_cd (S : Setup) (F : AuthKindFuels) :
    compLitsLeB (2 ^ 32) (shcrKindChDoneC S F) = true := by krfl
private theorem shcr_lits_fin (S : Setup) (F : AuthKindFuels) :
    compLitsLeB (2 ^ 32) (shcrKindFinishC S F) = true := by krfl
section DirectShcrStaticCerts
attribute [local irreducible] compLitsLeB compLoopCaps

private theorem shcr_lits_resCore (F : AuthKindFuels) :
    compLitsLeB (2 ^ 32) (shcrResCoreC F) = true := by
  unfold shcrResCoreC; exact (compLitsLeB_mapPrim (2 ^ 32) (shcrResBody F)).trans ((compLitsLeBPrim_eq_fast (2 ^ 32) _).trans (by krfl))
private theorem shcr_lits_genSpk (S : Setup) (F : AuthKindFuels) :
    compLitsLeB (2 ^ 32) (shcrGenSpkCoreC S F) = true := by
  unfold shcrGenSpkCoreC; exact (compLitsLeB_mapPrim (2 ^ 32) (shcrGenSpkBody S F)).trans ((compLitsLeBPrim_eq_fast (2 ^ 32) _).trans (by krfl))
private theorem shcr_lits_tryPause (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLitsLeB (2 ^ 32) (tryPauseWrapC S F.K_on opk) = true := by
  unfold tryPauseWrapC; exact (compLitsLeB_mapPrim (2 ^ 32) (tryPauseWrap S F.K_on opk)).trans ((compLitsLeBPrim_eq_fast (2 ^ 32) _).trans (by cases opk <;> krfl))
private theorem shcr_lits_send (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLitsLeB (2 ^ 32) (shcrSendCoreC S F opk) = true := by
  unfold shcrSendCoreC; exact (compLitsLeB_mapPrim (2 ^ 32) (shcrSendBody S F opk)).trans ((compLitsLeBPrim_eq_fast (2 ^ 32) _).trans (by cases opk <;> krfl))
private theorem shcr_lits_recv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLitsLeB (2 ^ 32) (shcrRecvCoreC S F opk) = true := by
  unfold shcrRecvCoreC; exact (compLitsLeB_mapPrim (2 ^ 32) (shcrRecvBody S F opk)).trans ((compLitsLeBPrim_eq_fast (2 ^ 32) _).trans (by cases opk <;> krfl))
private theorem shcr_lits_syncBody (cap : ℕ) :
    compLitsLeB (2 ^ 32) (syncBodyC (I := pqAuthPrimIface) cap) = true :=
  (compLitsLeB_prim_eq_fast (2 ^ 32) _).trans (by krfl)
private theorem shcr_lits_roBody (cap : ℕ) : compLitsLeB (2 ^ 32) (roBodyC cap) = true :=
  (compLitsLeB_prim_eq_fast (2 ^ 32) _).trans (by krfl)
private theorem shcr_lits_roRootBody (cap : ℕ) :
    compLitsLeB (2 ^ 32) (roRootBodyC cap) = true :=
  (compLitsLeB_prim_eq_fast (2 ^ 32) _).trans (by krfl)

private theorem shcr_caps_resCore (F : AuthKindFuels) (h1 : F.K_on1 ≤ F.K_on + 1) :
    CapsOk F (compLoopCaps pqAuthPrimIface (shcrResCoreC F)) [r1, r1, o1p, o1p] := by
  have h : compLoopCaps pqAuthPrimIface (shcrResCoreC F) = [F.K_ro, F.K_ro, F.K_on1, F.K_on1] := by
    unfold shcrResCoreC; exact (compLoopCaps_mapPrim (shcrResBody F)).trans ((compLoopCapsPq_eq_acc _).trans (by krfl))
  rw [h]
  exact ⟨by dsimp [r1, FuelTag.eval]; omega, by dsimp [r1, FuelTag.eval]; omega,
    by dsimp [o1p, FuelTag.eval]; omega, by dsimp [o1p, FuelTag.eval]; omega, trivial⟩

private theorem shcr_caps_tryPause (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqAuthPrimIface (tryPauseWrapC S F.K_on opk))
      (List.replicate 10 o1) := by
  have h : compLoopCaps pqAuthPrimIface (tryPauseWrapC S F.K_on opk) = patTryPause.map (CapPat.eval S F) := by
    unfold tryPauseWrapC; exact (compLoopCaps_mapPrim (tryPauseWrap S F.K_on opk)).trans ((compLoopCapsPq_eq_acc _).trans (by cases opk <;> krfl))
  exact capsOk_of_patEq (S := S) (ps := patTryPause) h (by krfl)

private theorem shcr_caps_send (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqAuthPrimIface (shcrSendCoreC S F opk))
      (List.replicate 10 o1 ++ [r1, r1, o1, o1]) := by
  have h : compLoopCaps pqAuthPrimIface (shcrSendCoreC S F opk) = patSend.map (CapPat.eval S F) := by
    unfold shcrSendCoreC; exact (compLoopCaps_mapPrim (shcrSendBody S F opk)).trans ((compLoopCapsPq_eq_acc _).trans (by cases opk <;> krfl))
  exact capsOk_of_patEq (S := S) (ps := patSend) h (by krfl)

private theorem shcr_caps_recv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqAuthPrimIface (shcrRecvCoreC S F opk)) (tsRecv opk) := by
  have h : compLoopCaps pqAuthPrimIface (shcrRecvCoreC S F opk) = (patRecv opk).map (CapPat.eval S F) := by
    unfold shcrRecvCoreC; exact (compLoopCaps_mapPrim (shcrRecvBody S F opk)).trans ((compLoopCapsPq_eq_acc _).trans (by cases opk <;> krfl))
  cases opk
  · exact capsOk_of_patEq (S := S) (ps := patRecv false) h (by krfl)
  · exact capsOk_of_patEq (S := S) (ps := patRecv true) h (by krfl)

private theorem shcr_caps_genSpk (S : Setup) (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqAuthPrimIface (shcrGenSpkCoreC S F)) [o1, o1, o1, o1, o1, o1] := by
  have h : compLoopCaps pqAuthPrimIface (shcrGenSpkCoreC S F) = [F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on] := by
    unfold shcrGenSpkCoreC; exact (compLoopCaps_mapPrim (shcrGenSpkBody S F)).trans ((compLoopCapsPq_eq_acc _).trans (by krfl))
  exact capsOk_of_rawEq (by rw [h]; krfl)

end DirectShcrStaticCerts

private theorem shcr_caps_roBodies (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqAuthPrimIface (roBodyC F.K_cap)) [cK, cK] ∧
    CapsOk F (compLoopCaps pqAuthPrimIface (roRootBodyC F.K_cap)) [cK, cK] :=
  ⟨capsOk_of_rawEq ((compLoopCaps_eq_acc pqAuthPrimIface _).trans (by krfl)),
   capsOk_of_rawEq ((compLoopCaps_eq_acc pqAuthPrimIface _).trans (by krfl))⟩

private theorem shcr_noQ_corrupt (S : Setup) (F : AuthKindFuels) :
    compQPred (fun _ => false) (shcrBaseArmC (S := S) (Γ := [authQueryAtomicTy])
      (fun st a => corruptKB F st a)) = true := by
  unfold shcrBaseArmC; krfl

private theorem shcr_noQ_roArm (cap : ℕ) :
    compQPred (fun _ => false) (Comp.bind
      (roBaseShadowArmC aiAuthPrim cap (Γ := PB 192 :: ShcrStTy :: [authQueryAtomicTy])
        (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))) = true := by
  krfl

private theorem shcr_noQ_roRootArm (cap : ℕ) :
    compQPred (fun _ => false) (Comp.bind
      (roRootBaseShadowArmC aiAuthPrim cap (Γ := .prod (PB 32) (PB 32) :: ShcrStTy :: [authQueryAtomicTy])
        (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))) = true := by
  krfl

section FastAvlRenameShcr
open _root_.ReductionDsl (Iface)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface exprRename liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (avlTy avlPathItemTy avlShapeTy avlRebalanceStepE avlInsertAtPathC avlSearchB192C avlSearchPair32C)

private theorem exprRename_avlRebal_shcr {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) :
    exprRename (liftRen (liftRen ξ))
      (avlRebalanceStepE (Γ := avlPathItemTy :: .prod .nat (.tbl avlShapeTy) :: Γ) .v0 .v1) =
    avlRebalanceStepE (Γ := avlPathItemTy :: .prod .nat (.tbl avlShapeTy) :: Δ) .v0 .v1 := rfl

private theorem compRename_avlInsert_shcr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ Δ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u)
    (tblE : Expr pqAtomicOps Γ (avlTy K V)) (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) :
    compRename ξ (avlInsertAtPathC (I := I) cap tblE pathE keyE valE) =
      avlInsertAtPathC (I := I) cap (exprRename ξ tblE) (exprRename ξ pathE) (exprRename ξ keyE) (exprRename ξ valE) := by
  dsimp only [avlInsertAtPathC, compRename]
  exact congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg (Comp.bind · _)
    (congrArg (Comp.foldM _ _ _) (congrArg Comp.ret (exprRename_avlRebal_shcr (liftRen (liftRen ξ)))))))

attribute [local irreducible] avlInsertAtPathC

private theorem compRename_roShadowStepC_shcr {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (cap : ℕ) {Γ Δ : List (Ty pqAtomicSig)} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    (roE : Expr pqAtomicOps Γ _) (tblE : Expr pqAtomicOps Γ _) (secE : Expr pqAtomicOps Γ (PB 192)) :
    compRename ξ (roShadowStepC A cap roE tblE secE) =
      roShadowStepC A cap (exprRename ξ roE) (exprRename ξ tblE) (exprRename ξ secE) := by
  unfold roShadowStepC
  dsimp only [compRename]
  rw [compRename_avlInsert_shcr]
  rfl

private theorem compRename_roRootShadowStepC_shcr {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (cap : ℕ) {Γ Δ : List (Ty pqAtomicSig)} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    (rtE : Expr pqAtomicOps Γ _) (tblE : Expr pqAtomicOps Γ _)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    compRename ξ (roRootShadowStepC A cap rtE tblE inpE) =
      roRootShadowStepC A cap (exprRename ξ rtE) (exprRename ξ tblE) (exprRename ξ inpE) := by
  unfold roRootShadowStepC
  dsimp only [compRename]
  rw [compRename_avlInsert_shcr]
  rfl

attribute [local irreducible] roShadowStepC roRootShadowStepC

private theorem roBaseShadowArmC_eq (cap : ℕ) :
    roBaseShadowArmC aiAuthPrim cap (Γ := PB 192 :: ShcrStTy :: [authQueryAtomicTy])
      (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 =
    .bind (.ret (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
      (compRename (renHead (Γ := PB 192 :: ShcrStTy :: [authQueryAtomicTy])) (roBodyC cap)) := by
  unfold roBaseShadowArmC roBodyC
  dsimp only [compRename]
  rw [compRename_roShadowStepC_shcr]
  rfl

private theorem roRootBaseShadowArmC_eq (cap : ℕ) :
    roRootBaseShadowArmC aiAuthPrim cap (Γ := .prod (PB 32) (PB 32) :: ShcrStTy :: [authQueryAtomicTy])
      (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 =
    .bind (.ret (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
      (compRename (renHead (Γ := .prod (PB 32) (PB 32) :: ShcrStTy :: [authQueryAtomicTy])) (roRootBodyC cap)) := by
  unfold roRootBaseShadowArmC roRootBodyC
  dsimp only [compRename]
  rw [compRename_roRootShadowStepC_shcr]
  rfl

end FastAvlRenameShcr

attribute [local irreducible] shcrResCoreC shcrGenSpkCoreC shcrSendCoreC shcrRecvCoreC tryPauseWrapC roBodyC roRootBodyC

private theorem shcr_lits_init {S : Setup} {b : QueryBudget} {N0 : ℕ}
    (h1 : S.N_id ≤ N0) (h2 : S.N_recv ≤ N0) (h3 : min b.q_total S.N_send_tot ≤ N0)
    (h4 : 2 ^ 32 ≤ N0) :
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (shcrKindInitC S b) := by
  by_cases h0 : S.N_spk_tot * min b.q_total S.N_send_tot = 0
  · simp only [shcrKindInitC, shcrInit1KeyC, h0, ↓reduceIte]
    exact compNatLitsOk_of_leB h4 _ (by krfl)
  · simp only [shcrKindInitC, shcrInit1KeyC, h0, ↓reduceIte, bindV, mapComp, CompNatLitsOk]
    exact ⟨⟨⟨h1, trivial⟩, ⟨h2, trivial⟩, ⟨h3, trivial⟩, ⟨trivial, trivial⟩,
      exprNatLitsOk_of_leB h4 _ (by krfl)⟩, exprNatLitsOk_of_leB h4 _ (by krfl)⟩

/-! ## §2. Shared Compositional Arm Builders & Single-Phase Closers -/

private theorem shcr_ops_all (S : Setup) (b : QueryBudget) :
    RedOps2 (fun o => pqAuthMFOpB o = true)
      (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) :=
  redOps2_of_redOps2B (O := pqAtomicOps) pqAuthMFOpB _
    (by rw [redOps2B_canonAuthPrimR2_pqAuthMFOpB, redOps2B_pqAuthMFOpB_clampIn2]; exact shcrAH_pqAuthMFOpB S b)

private theorem compOkAt_syncShcr {w M N0 : ℕ} {F : AuthKindFuels}
    {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {cap : ℕ}
    (hBody : ∀ z : SyncInTy.denote, ValFitsW w sEnc SyncInTy z →
      SatW w M N0 ((nNext, (bMaxM, (b32, (b32, b32)))),
        ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) z →
      CompOkAt pqAuthPrimIface w A Q W (syncBodyC (I := pqAuthPrimIface) F.K_cap) (.cons z .nil)
        (fun rb => SatW w M N0 (roBothAvlShpW nNext) rb) cap)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roE : Expr pqAtomicOps Γ roBothAvlTy)
    (hscsF : exprFitsW w sEnc scsE ρ) (hroF : exprFitsW w sEnc roE ρ)
    (hscsW : exprWork W.f scsE ρ = 0) (hroW : exprWork W.f roE ρ = 0)
    (hBaseSt : SatW w M N0 (authStShpW nNext) (scsE.eval ρ).2.1)
    (hroS : SatW w M N0 (roBothAvlShpW n0N) (roE.eval ρ)) :
    CompOkAt pqAuthPrimIface w A Q W (syncShcrShadowRespC F.K_cap scsE roE) ρ
      (fun p => p.1 = (scsE.eval ρ).1 ∧ p.2.1 = (scsE.eval ρ).2 ∧
        SatW w M N0 (roBothAvlShpW nNext) p.2.2) cap := by
  have hPairV : ValFitsW w sEnc (.prod (.prod authRespAtomicTy (embedTy shcrStTy)) roBothAvlTy)
      (scsE.eval ρ, roE.eval ρ) :=
    ⟨exprFitsW_val w sEnc scsE ρ hF hscsF, exprFitsW_val w sEnc roE ρ hF hroF⟩
  have hPairW : exprWork W.f (.pair scsE roE) ρ = 0 := by dsimp only [exprWork]; rw [hscsW, hroW]
  unfold syncShcrShadowRespC
  refine compOkAt_mono (cap := 0 + (cap + 0)) ?_ (fun _ h => h) (by omega)
  refine compOkAt_bind hF
    (compOkAt_ret (P := fun v => v = (scsE.eval ρ, roE.eval ρ)) ⟨hscsF, hroF⟩ rfl hPairW.le)
    fun _ _ heq => by
      subst heq
      refine compOkAt_bind ⟨hPairV, hF⟩ ?_ fun _ _ hrb =>
        compOkAt_ret ⟨trivial, trivial, trivial⟩ ⟨rfl, rfl, hrb⟩ (by rfl)
      refine compOkAt_syncRoBoth hBody
        (.cons (t := .prod (.prod authRespAtomicTy (embedTy shcrStTy)) roBothAvlTy)
          (scsE.eval ρ, roE.eval ρ) ρ) ⟨hPairV, hF⟩ _ _ _ ?_ ?_ trivial rfl rfl rfl
        hBaseSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hBaseSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hroS <;>
        (repeat first | exact trivial | constructor)

private theorem compOkAt_syncShcr_dom {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 2 ^ 32 ≤ N0) (hM : M ≤ 116508)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roE : Expr pqAtomicOps Γ roBothAvlTy)
    (hscsF : exprFitsW w sEnc scsE ρ) (hroF : exprFitsW w sEnc roE ρ)
    (hscsW : exprWork (pqPrimRawSiteDPlus w).f scsE ρ = 0)
    (hroW : exprWork (pqPrimRawSiteDPlus w).f roE ρ = 0)
    (hscsS : SatW w M N0 (shcrStShpW nNext) (scsE.eval ρ).2)
    (hroS : SatW w M N0 (roBothAvlShpW n0N) (roE.eval ρ)) :
    DomOk w (syncShcrShadowRespC F.K_cap scsE roE) ρ
      (fun p => p.1 = (scsE.eval ρ).1 ∧ p.2.1 = (scsE.eval ρ).2 ∧
        SatW w M N0 (roBothAvlShpW nNext) p.2.2) (45307800 + 44548000 * bits F.K_cap) :=
  compOkAt_syncShcr
    (fun z hz hzs => cert_prim_dom1 hCtx hM (eval_syncBody_dom F.K_cap)
      (capsOk_of_rawEq (by krfl)) (tagsSmall_of_smallB (by omega) tsSync (by decide))
      (compNatLitsOk_of_leB hN _ (shcr_lits_syncBody F.K_cap))
      (.cons z .nil) ⟨hz, trivial⟩ ⟨hzs, trivial⟩ (fun _ h => h) (by clear * -; omega))
    ρ hF scsE roE hscsF hroF hscsW hroW hscsS.1 hroS

private theorem compOkAt_syncShcr_hon {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 2 ^ 32 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roE : Expr pqAtomicOps Γ roBothAvlTy)
    (hscsF : exprFitsW w sEnc scsE ρ) (hroF : exprFitsW w sEnc roE ρ)
    (hscsW : exprWork (pqPrimHonestSiteD w).f scsE ρ = 0)
    (hroW : exprWork (pqPrimHonestSiteD w).f roE ρ = 0)
    (hscsS : SatW w M N0 (shcrStShpH nNext) (scsE.eval ρ).2)
    (hroS : SatW w M N0 (roBothAvlShpW n0N) (roE.eval ρ)) :
    CompOkAt pqAuthPrimIface w HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w)
      (syncShcrShadowRespC F.K_cap scsE roE) ρ
      (fun p => p.1 = (scsE.eval ρ).1 ∧ p.2.1 = (scsE.eval ρ).2 ∧
        SatW w M N0 (roBothAvlShpW nNext) p.2.2) (45307800 + 44548000 * bits F.K_cap) :=
  compOkAt_syncShcr
    (fun z hz hzs => compOkAt_of_checkWp1 pqAuthPrimIface rfl hCtx pqPrimHooksHonest_sound
      (eval_syncBody_hon F.K_cap) (capsOk_of_rawEq (by krfl))
      (tagsSmall_of_smallB (by omega) tsSync (by decide))
      (compNatLitsOk_of_leB hN _ (shcr_lits_syncBody F.K_cap))
      (.cons z .nil) ⟨hz, trivial⟩ ⟨hzs, trivial⟩ (fun _ h => h) (by clear * -; omega))
    ρ hF scsE roE hscsF hroF hscsW hroW
    (sat_rshp_le (by krfl : RShp.le _ (authStShpH nNext) (authStShpW nNext) = true) hscsS.1) hroS

private theorem shcr_pbPair_fits {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (k₁ k₂ : ℕ+) {x : Bytes × Bytes}
    (hx : (BitCodec.encode (α := Bytes × Bytes) x).length ≤ authNIO n) :
    ValFitsW w sEnc (.prod (PBT k₁) (PBT k₂)) x ∧ x.1.length ≤ 2 ^ 21 ∧ x.2.length ≤ 2 ^ 21 ∧
      9 * (x.1.length + x.2.length) + 2 ≤ 2 ^ 20 + 2 ^ 18 := by
  have hLen := encode_pbPair_len_le hx
  have hnIO : authNIO n ≤ 2 ^ 20 + 2 ^ 18 := by have hn : n ≤ 2 ^ 20 := hs.2.2.1; unfold authNIO; omega
  exact ⟨⟨pbValFitsW_of_len hs.1.1 k₁ (by omega), pbValFitsW_of_len hs.1.1 k₂ (by omega)⟩,
    by omega, by omega, by omega⟩

private theorem shcr_init_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (x₁ : Bytes × Bytes)
    (hx₁ : ((shcrWire (authGame S)).cIn₁.encode x₁).length ≤ authNIO n) :
    let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
    let c := (canonAuShcrR2 S b w hw0).init; let Ans := pqPrimReSampAns w hw0
    compFitsW w sEnc Ans c (.cons x₁ .nil) ∧
    (∀ v ∈ gsupp J Ans (wireEval c (.cons x₁ .nil)), SatW w 0 (authN0 b 0) stW v.2) ∧
    compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) c (.cons x₁ .nil) ∧
    compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ c (.cons x₁ .nil) ∧
    exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) c (.cons x₁ .nil) ≤
      (canonAuthHeadlineFuels S b n).shcrXI ∧
    (ShcrIn₁Honest x₁ → ∀ v ∈ gsupp J HonestPrimAnsR (wireEval c (.cons x₁ .nil)),
      SatW w 0 (authN0 b 0) stH v.2) := by
  have hw0 := hw0OfSide hs; have hw64 := hs.1.1; have hw192 := hs.1.2
  obtain ⟨hF1, hx1L, hx2L, hSum⟩ := shcr_pbPair_fits hs 1568 3168 hx₁
  have hCtx := auth_ctx hs (M := 0) (k := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hsOk := shcr_sOk_of_side (b := b) (k := 0) hs.2.2.2.1
  have hTakeS : SatW w 0 (authN0 b 0) (t := ShcrIn1Ty) (b1568, b3168) (x₁.1.take 1568, x₁.2.take 3168) :=
    ⟨sat_pbDom (L := 1568) (List.length_take_le 1568 x₁.1),
     sat_pbDom (L := 3168) (List.length_take_le 3168 x₁.2)⟩
  have hTakeF : EnvFitsW w sEnc (.cons (t := ShcrIn1Ty) (x₁.1.take 1568, x₁.2.take 3168) .nil) :=
    ⟨valFitsW_of_sat_rshp hCtx (by krfl) hTakeS, trivial⟩
  have hCaps : CapsOk (FK S b) (compLoopCaps pqAuthPrimIface (shcrKindInitC S b)) [] := by
    by_cases h0 : S.N_spk_tot * min b.q_total S.N_send_tot = 0 <;>
      (simp only [shcrKindInitC, shcrInit1KeyC, h0, ↓reduceIte]; exact capsOk_of_rawEq (by krfl))
  have hLits := shcr_lits_init hsOk.1 hsOk.2.1 hsOk.2.2.1 hsOk.2.2.2
  have hRawDom := cert_prim_domSnd hCtx (Nat.zero_le _) (eval_shcrInit_dom S b)
    hCaps trivial hLits _ hTakeF ⟨hTakeS, trivial⟩ (cap := 606100) (by clear * -; omega)
  have hF : EnvFitsW w sEnc (.cons (t := ShcrIn1Ty) x₁ .nil) := ⟨hF1, trivial⟩
  have hAll := prim_reSamp_dom_short hs _ (.cons (t := ShcrIn1Ty) x₁ .nil) (shcr_inRange_init S b)
    (shcr_ops_all S b).init hF
    (compOkAt_clampPhase1_pbPair rfl hw64 hw192 _ x₁ hF1 hx1L hx2L (by decide) (by decide) hRawDom)
    (compQFit_of_noQueriesB (clampPhase1 (shcrKindInitC S b)) (by
      by_cases h0 : S.N_spk_tot * min b.q_total S.N_send_tot = 0 <;>
        simp only [clampPhase1, shcrKindInitC, shcrInit1KeyC, h0, ↓reduceIte] <;> krfl) _)
  refine ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1,
    hAll.2.2.2.2.trans (by dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]; clear * - hSum; omega),
    fun _ => ?_⟩
  obtain ⟨_, hRawHon⟩ := cert_prim_honSnd hCtx (eval_shcrInit_hon S b)
    hCaps trivial hLits _ hTakeF ⟨hTakeS, trivial⟩
  exact gsupp_canonAuthPrimC_reSamp_honest hw0 _ (shcr_inRange_init S b)
    (compOkAt_clampPhase1_pbPair rfl hw64 hw192 _ x₁ hF1 hx1L hx2L (by decide) (by decide) hRawHon).2.1

private theorem shcr_cd_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {k : ℕ} (hk : k ≤ 2 * b.q_total + 1)
    (s : ShcrStTy.denote) (c₀ : Bool) (hS : SatW w 0 (authN0 b k) stW s) :
    let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
    let c := (canonAuShcrR2 S b w hw0).chDone; let Ans := pqPrimReSampAns w hw0
    compFitsW w sEnc Ans c (.cons s (.cons c₀ .nil)) ∧
    (∀ ch ∈ gsupp J Ans (wireEval c (.cons s (.cons c₀ .nil))), ch.length ≤ 1568) ∧
    compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) c (.cons s (.cons c₀ .nil)) ∧
    compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ c (.cons s (.cons c₀ .nil)) ∧
    exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) c (.cons s (.cons c₀ .nil)) ≤
      (canonAuthHeadlineFuels S b n).shcrXC := by
  let Fk := FK S b
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := .bool) c₀ .nil)) :=
    ⟨valFitsW_of_sat_rshp hCtx stW_fitsOk hS, trivial, trivial⟩
  have hRaw := cert_prim_dom1 hCtx (Nat.zero_le _) (eval_shcrChDone_dom S Fk)
    (capsOk_of_rawEq (by krfl)) trivial
    (compNatLitsOk_of_leB (authN0_ge32 b k) _ (shcr_lits_cd S Fk))
    _ hF ⟨hS, trivial, trivial⟩ (P := fun ch => ch.length ≤ 1568) (cap := 0) (fun _ hy => hy.1)
    (by simp)
  have hAll := prim_reSamp_dom_short hs _ _ (shcr_inRange_cd S Fk) (shcr_ops_all S b).chDone hF
    hRaw (compQFit_of_noQueriesB (shcrKindChDoneC S Fk) (by krfl) _)
  exact ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2.trans (Nat.zero_le _)⟩

private theorem canonAuShcrR2_finish_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).finish =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (clampPhase3 (shcrKindFinishC S (FK S b)))) := rfl

private theorem canonAuShcrR2_resume_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).resume =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (clampPhase3 (shcrKindResumeC S (FK S b)))) := rfl

private theorem shcrKindResumeC_eq (S : Setup) (Fk : AuthKindFuels) :
    shcrKindResumeC S Fk = .bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s =>
      letV (.fst (.snd (.var (.succ .zero)))) fun d => letV (.snd (.snd (.var (.succ (.succ .zero))))) fun sc =>
        shcrResumeKC Fk.K_on1 Fk.K_ro sc d s) (.pair (.fst .v0) (.pair .v1 .v2)))
      (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v1)) := rfl

private theorem compQFit_clampPhase3_resume {S : Setup} {Fk : AuthKindFuels}
    {s : ShcrStTy.denote} {pv : ShcrPauseTy.denote} {y : Bytes × Bytes}
    (hCS : compQFit pqPrimShortRawAns AuthPTagDomQ
      (rawPrimLift1 (letV (.fst (.var .zero)) fun s => letV (.fst (.snd (.var (.succ .zero)))) fun d =>
        letV (.snd (.snd (.var (.succ (.succ .zero))))) fun sc => shcrResumeKC Fk.K_on1 Fk.K_ro sc d s))
      (.cons (s.1, (pv, (y.1.take 32, y.2.take 1568))) .nil)) :
    compQFit pqPrimShortRawAns AuthPTagDomQ (clampPhase3 (shcrKindResumeC S Fk))
      (.cons s (.cons pv (.cons y .nil))) :=
  ⟨trivial, fun _ hz => by
    cases mem_gsupp_pure hz
    exact compQFit_compRename_eq renClamp3 rfl
      ⟨⟨trivial, fun _ hz' => by cases mem_gsupp_pure hz'; exact compQFit_compRename_eq dropShadow0 rfl hCS⟩,
       fun _ _ => compQFit_of_noQueriesB _ (compQPred_syncShcr_noQ _ _ _) _⟩⟩

section IrredFinRes
attribute [local irreducible] wireEval gsupp exactX compFitsW shcrKindFinishC shcrKindResumeC
  shcrResumeKC syncShcrShadowRespC

private theorem shcr_fin_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {k : ℕ} (hk : k ≤ 2 * b.q_total + 1)
    (s : ShcrStTy.denote) (c₀ : Bool) (y : Bytes × Bytes)
    (hS : SatW w 0 (authN0 b k) stW s)
    (hy : ((shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
    let c := (canonAuShcrR2 S b w hw0).finish; let Ans := pqPrimReSampAns w hw0
    compFitsW w sEnc Ans c (.cons s (.cons c₀ (.cons y .nil))) ∧
    (∀ o ∈ gsupp J Ans (wireEval c (.cons s (.cons c₀ (.cons y .nil)))), o.length ≤ 116508) ∧
    compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) c
      (.cons s (.cons c₀ (.cons y .nil))) ∧
    compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ c
      (.cons s (.cons c₀ (.cons y .nil))) ∧
    exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) c
      (.cons s (.cons c₀ (.cons y .nil))) ≤ (canonAuthHeadlineFuels S b n).shcrXF := by
  intro hw0 J c Ans; dsimp only [c]; rw [canonAuShcrR2_finish_eq]
  have hw64 := hs.1.1; have hw192 := hs.1.2
  obtain ⟨hFy, hy1L, hy2L, hSum⟩ := shcr_pbPair_fits hs 32 1568 hy
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hF : EnvFitsW w sEnc
      (.cons (t := ShcrStTy) s (.cons (t := .bool) c₀ (.cons (t := ShcrIn2Ty) y .nil))) :=
    ⟨valFitsW_of_sat_rshp hCtx stW_fitsOk hS, trivial, hFy, trivial⟩
  have hTakeS : SatW w 0 (authN0 b k) (t := ShcrIn2Ty) (b32, b1568) (y.1.take 32, y.2.take 1568) :=
    ⟨sat_pbDom (L := 32) (List.length_take_le 32 y.1),
     sat_pbDom (L := 1568) (List.length_take_le 1568 y.2)⟩
  have hTakeF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := .bool) c₀
      (.cons (t := ShcrIn2Ty) (y.1.take 32, y.2.take 1568) .nil))) :=
    ⟨hF.1, trivial, valFitsW_of_sat_rshp hCtx (by krfl) hTakeS, trivial⟩
  let Fk := FK S b
  have hCaps : CapsOk Fk (compLoopCaps pqAuthPrimIface (shcrKindFinishC S Fk)) [o1] :=
    capsOk_of_rawEq (by krfl)
  have hSm := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1] (by decide)
  have hLits := compNatLitsOk_of_leB hN _ (shcr_lits_fin S Fk)
  have hRawDom := cert_prim_dom1 hCtx (Nat.zero_le _) (eval_shcrFin_dom S Fk) hCaps hSm hLits _
    hTakeF ⟨hS, trivial, hTakeS, trivial⟩ (P := fun o => o.length ≤ 116508)
    (cap := 200 + 61712800 * Fk.K_on) (fun _ ho => ho.1) (by dsimp only [Fk, FK]; clear * -; omega)
  obtain ⟨_, hRawShort⟩ := compOkAt_of_checkShort pqAuthPrimIface rfl hCtx
    (pqPrimHooksShort_sound (Nat.zero_le _)) (eval_shcrFin_short S Fk) hCaps hSm hLits _ hTakeF
    ⟨hS, trivial, hTakeS, trivial⟩
  have hAll := prim_reSamp_dom_short hs _ _ (shcr_inRange_fin S Fk) (shcr_ops_all S b).finish hF
    (compOkAt_clampPhase3_pbPair rfl hw64 hw192 (shcrKindFinishC S Fk) s c₀ y hF hy1L hy2L
      (by decide) (by decide) hRawDom)
    (compOkAt_clampPhase3_pbPair rfl hw64 hw192 (shcrKindFinishC S Fk) s c₀ y hF hy1L hy2L
      (by decide) (by decide) hRawShort).2.2.1
  refine ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2.trans ?_⟩
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, Fk]
  have hKon : (FK S b).K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  have hSq : authKindCounts b 0 ≤ authKindCounts b 0 * (authKindCounts b 0 + 1) := by nlinarith
  clear * - hSum hKon hSq; omega

private theorem shcr_res_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {k : ℕ} (hk : k ≤ 2 * b.q_total + 1)
    (hmOn : 1 ≤ authKindCounts b 0) (pv : ShcrPauseTy.denote) (s : ShcrStTy.denote)
    (y : Bytes × Bytes)
    (hS : SatW w 0 (authN0 b k) stW s) (hPv : SatW w 0 (authN0 b k) pauseW pv)
    (hy : ((shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
    let c := (canonAuShcrR2 S b w hw0).resume; let Ans := pqPrimReSampAns w hw0
    compFitsW w sEnc Ans c (.cons s (.cons pv (.cons y .nil))) ∧
    (∀ v ∈ gsupp J Ans (wireEval c (.cons s (.cons pv (.cons y .nil)))),
      SatW w 0 (authN0 b k) respOnOutW v.1 ∧ SatW w 0 (authN0 b (k + 1)) stW v.2) ∧
    compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) c
      (.cons s (.cons pv (.cons y .nil))) ∧
    compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ c
      (.cons s (.cons pv (.cons y .nil))) ∧
    exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) c
      (.cons s (.cons pv (.cons y .nil))) ≤ (canonAuthHeadlineFuels S b n).shcrXR ∧
    (∀ {M : ℕ} {t : AuthQuery S}, M ≤ 2 ^ 17 →
      ((∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
       (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M)) →
      SatW w 0 (authN0 b k) stH s → SatW w M (authN0 b k) pauseH pv →
      ∀ v ∈ gsupp J HonestPrimAnsR (wireEval c (.cons s (.cons pv (.cons y .nil)))),
        RespFitR t (authRdec (projVal authRT v.1)) ∧ SatW w 0 (authN0 b (k + 1)) stH v.2) := by
  intro hw0 J c Ans; dsimp only [c]; rw [canonAuShcrR2_resume_eq]
  have hw64 := hs.1.1; have hw192 := hs.1.2
  obtain ⟨hFy, hy1L, hy2L, hSum⟩ := shcr_pbPair_fits hs 32 1568 hy
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k; let Fk := FK S b
  have hF : EnvFitsW w sEnc
      (.cons (t := ShcrStTy) s (.cons (t := ShcrPauseTy) pv (.cons (t := ShcrIn2Ty) y .nil))) :=
    ⟨valFitsW_of_sat_rshp hCtx stW_fitsOk hS, valFitsW_of_sat_rshp hCtx pauseW_fitsOk hPv,
     hFy, trivial⟩
  have hTakeS : ∀ M, SatW w M (authN0 b k) (t := ShcrIn2Ty) (b32, b1568) (y.1.take 32, y.2.take 1568) := fun M => by
    dsimp only [SatW, RShp.toAbsVal, BaseShp.toAbsVal, b32, b1568, bC, LinB.eval, LinB.const]
    simp only [Nat.zero_mul, Nat.add_zero]
    exact ⟨sat_pbDom (L := 32) (List.length_take_le 32 y.1),
      sat_pbDom (L := 1568) (List.length_take_le 1568 y.2)⟩
  have hTakeF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := ShcrPauseTy) pv
      (.cons (t := ShcrIn2Ty) (y.1.take 32, y.2.take 1568) .nil))) :=
    ⟨hF.1, hF.2.1, valFitsW_of_sat_rshp hCtx (by krfl) (hTakeS 0), trivial⟩
  have hCaps := shcr_caps_resCore Fk (by dsimp only [Fk, FK, AuthKindFuels.ofBudget]; omega)
  have hSm := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [r1, r1, o1p, o1p] (by decide)
  have hLits := compNatLitsOk_of_leB hN _ (shcr_lits_resCore Fk)
  have hCoreDom := cert_prim_dom2 hCtx (Nat.zero_le _) (eval_shcrResCore_dom Fk) hCaps hSm hLits
    (.cons (s.1, (pv, (y.1.take 32, y.2.take 1568))) .nil)
    ⟨⟨hF.1.1, hF.2.1, hTakeF.2.2.1⟩, trivial⟩ ⟨⟨hS.1, hPv, hTakeS 0⟩, trivial⟩
    (cap := 2605031200 + 95400 * Fk.K_on + 159100 * Fk.K_ro) (by dsimp only [Fk, FK]; clear * -; omega)
  have hRawDom : DomOk w (shcrKindResumeC S Fk)
      (.cons s (.cons pv (.cons (y.1.take 32, y.2.take 1568) .nil)))
      (fun v => SatW w 0 (authN0 b k) respOnOutW v.1 ∧ SatW w 0 (authN0 b (k + 1)) stW v.2)
      ((2605031200 + 95400 * Fk.K_on + 159100 * Fk.K_ro) +
        (45307800 + 44548000 * bits Fk.K_cap)) := by
    rw [shcrKindResumeC_eq]; unfold shcrResCoreC at hCoreDom
    refine compOkAt_bind hTakeF
      (liftP1_ok hCoreDom (.pair (.fst .v0) (.pair .v1 .v2)) _ rfl hTakeF
        ⟨trivial, trivial, trivial⟩ rfl)
      fun p hpF hpS => compOkAt_post_mono
        (compOkAt_syncShcr_dom hCtx hN (Nat.zero_le _)
          (.cons (t := .prod authRespAtomicTy (embedTy shcrStTy)) p
            (.cons (t := ShcrStTy) s (.cons (t := ShcrPauseTy) pv
              (.cons (t := ShcrIn2Ty) (y.1.take 32, y.2.take 1568) .nil))))
          ⟨hpF, hTakeF⟩ .v0 (.snd .v1) trivial trivial rfl rfl hpS.2 hS.2)
        fun _ ⟨h1, h2, h3⟩ =>
          ⟨h1 ▸ hpS.1, sat_rshp_step stWNext_leShift stW_noM (authN0_succ b k).le ⟨h2 ▸ hpS.2, h3⟩⟩
  have hCS := cert_prim_short hCtx (Nat.zero_le _) (eval_shcrResCore_short Fk) hCaps hSm hLits
    (.cons (s.1, (pv, (y.1.take 32, y.2.take 1568))) .nil)
    ⟨⟨hF.1.1, hF.2.1, hTakeF.2.2.1⟩, trivial⟩ ⟨⟨hS.1, hPv, hTakeS 0⟩, trivial⟩
  unfold shcrResCoreC at hCS
  have hAll := prim_reSamp_dom_short hs _ _ (shcr_inRange_res S Fk) (shcr_ops_all S b).resume hF
    (compOkAt_clampPhase3_pbPair rfl hw64 hw192 (shcrKindResumeC S Fk) s pv y hF hy1L hy2L
      (by decide) (by decide) hRawDom)
    (compQFit_clampPhase3_resume hCS)
  refine ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2.trans ?_,
    fun {M t} hM ht hSH hPvH => ?_⟩
  · dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, Fk]
    have hKon : (FK S b).K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
    have hKr : (FK S b).K_ro ≤ authKindCounts b 1 + authKindCounts b 0 := AuthKindFuels.K_ro_le_sum S b
    have hB := bits_le_div16_add_7 (FK S b).K_cap
    have hKcap : (FK S b).K_cap = authKindCounts b 1 + 2 * authKindCounts b 0 + 1 := rfl
    have hMin1 : min (authKindCounts b 0) 1 = 1 := Nat.min_eq_right hmOn
    clear * - hSum hKon hKr hB hKcap hMin1; omega
  · have hCtxH : RegimeCtx w M (authN0 b k) Fk := auth_ctx hs hM (hk.trans (Nat.le_succ _))
    have hSHM := sat_rshp_mono_noM (M2 := M) stH_noM le_rfl hSH
    obtain ⟨w0, hCoreH⟩ := cert_prim_hon2 hCtxH (eval_shcrResCore_hon Fk S) hCaps hSm hLits
      (.cons (s.1, (pv, (y.1.take 32, y.2.take 1568))) .nil)
      ⟨⟨hF.1.1, hF.2.1, hTakeF.2.2.1⟩, trivial⟩ ⟨⟨hSHM.1, hPvH, hTakeS M⟩, trivial⟩
    have hRawHon : CompOkAt pqAuthPrimIface w HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w)
        (shcrKindResumeC S Fk) (.cons s (.cons pv (.cons (y.1.take 32, y.2.take 1568) .nil)))
        (fun v => RespFitR t (authRdec (projVal authRT v.1)) ∧ SatW w 0 (authN0 b (k + 1)) stH v.2)
        (w0 + (45307800 + 44548000 * bits Fk.K_cap)) := by
      rw [shcrKindResumeC_eq]; unfold shcrResCoreC at hCoreH
      refine compOkAt_bind hTakeF
        (liftP1_ok hCoreH (.pair (.fst .v0) (.pair .v1 .v2)) _ rfl hTakeF
          ⟨trivial, trivial, trivial⟩ rfl)
        fun p hpF hpS => compOkAt_post_mono
          (compOkAt_syncShcr_hon hCtxH hN
            (.cons (t := .prod authRespAtomicTy (embedTy shcrStTy)) p
              (.cons (t := ShcrStTy) s (.cons (t := ShcrPauseTy) pv
                (.cons (t := ShcrIn2Ty) (y.1.take 32, y.2.take 1568) .nil))))
            ⟨hpF, hTakeF⟩ .v0 (.snd .v1) trivial trivial rfl rfl hpS.2 hSHM.2)
          fun _ ⟨h1, h2, h3⟩ =>
            ⟨respSendOutH_to_respFitR ht (h1 ▸ hpS.1),
             sat_rshp_step stHNext_leShift stH_noM (authN0_succ b k).le ⟨h2 ▸ hpS.2, h3⟩⟩
    exact gsupp_canonAuthPrimC_reSamp_honest hw0 _ (shcr_inRange_res S Fk)
      (compOkAt_clampPhase3_pbPair rfl hw64 hw192 (shcrKindResumeC S Fk) s pv y hF hy1L hy2L
        (by decide) (by decide) hRawHon).2.1

end IrredFinRes

/-! ### `m0.length ≠ m1.length` Short-Circuit & Unified `handlePre`/`handlePost` Arms -/

private theorem wireEval_mapComp_letV {Γ a b} (e : Expr pqxdhOps Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) (val : (embedTy a).denote) (he : (mapExpr e).eval ρ = val) :
    wireEval (mapComp tlAuthPrim (letV e k)) ρ =
    wireEval (mapComp tlAuthPrim (k .vz)) (.cons val ρ) := by
  change (pure ((mapExpr e).eval ρ) >>= fun x => wireEval (mapComp tlAuthPrim (k .vz)) (.cons x ρ)) = _
  rw [he, pure_bind]

private theorem mem_gsupp_mapComp_bindV {Γ a b} {A : AnsPred pqAuthPrimIface}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {v : (embedTy b).denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (bindV c k)) ρ)) :
    ∃ x ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) ρ),
      v ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (k .vz)) (.cons x ρ)) :=
  mem_gsupp_bind hv

private theorem wireEval_mapComp_iteC {Γ a} (e : Expr pqxdhOps Γ .bool)
    (c d : Comp pqxdhOps pqPrimIface Γ a) (ρ : Env (embedCtx Γ)) :
    wireEval (mapComp tlAuthPrim (.iteC e c d)) ρ =
    (if (mapExpr e).eval ρ then wireEval (mapComp tlAuthPrim c) ρ else wireEval (mapComp tlAuthPrim d) ρ) := rfl

private theorem wireEval_mapComp_caseOptV_none {Γ a b} (e : Expr pqxdhOps Γ (.opt a))
    (cn : Comp pqxdhOps pqPrimIface Γ b) (cs : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) (he : (mapExpr e).eval ρ = none) :
    wireEval (mapComp tlAuthPrim (caseOptV e cn cs)) ρ = wireEval (mapComp tlAuthPrim cn) ρ := by
  dsimp only [caseOptV, _root_.ReductionDsl.Comp.caseOptC, mapComp, wireEval]; rw [he]

private theorem gsupp_wireEval_bind_elim {Γ a b} {A : AnsPred pqAuthPrimIface}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a} {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop}
    (h : ∀ x ∈ gsupp pqAuthPrimIface A (wireEval c ρ),
      ∀ v ∈ gsupp pqAuthPrimIface A (wireEval k (.cons x ρ)), P v) :
    ∀ v ∈ gsupp pqAuthPrimIface A (wireEval (.bind c k) ρ), P v :=
  fun v hv => let ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; h x hx v hv'

private theorem wireEval_caseOpt_v0_none {Γ a b}
    (cn : Comp pqAtomicOps pqAuthPrimIface (.opt a :: Γ) b)
    (cs : Comp pqAtomicOps pqAuthPrimIface (a :: .opt a :: Γ) b) (ρ : Env Γ) :
    wireEval (.caseOpt .v0 cn cs) (.cons (t := .opt a) none ρ) =
    wireEval cn (.cons (t := .opt a) none ρ) := rfl

private theorem wireEval_caseOpt_v0_some {Γ a b}
    (cn : Comp pqAtomicOps pqAuthPrimIface (.opt a :: Γ) b)
    (cs : Comp pqAtomicOps pqAuthPrimIface (a :: .opt a :: Γ) b)
    (x : a.denote) (ρ : Env Γ) :
    wireEval (.caseOpt .v0 cn cs) (.cons (t := .opt a) (some x) ρ) =
    wireEval cs (.cons x (.cons (t := .opt a) (some x) ρ)) := rfl

private theorem wireEval_mapComp_iteC_pos {Γ a} (e : Expr pqxdhOps Γ .bool)
    (c d : Comp pqxdhOps pqPrimIface Γ a) (ρ : Env (embedCtx Γ))
    (he : (mapExpr e).eval ρ = true) :
    wireEval (mapComp tlAuthPrim (.iteC e c d)) ρ = wireEval (mapComp tlAuthPrim c) ρ := by
  simp [wireEval_mapComp_iteC, he]

private theorem mem_gsupp_wireEval_mapComp_ret {Γ a} {A : AnsPred pqAuthPrimIface}
    {e : Expr pqxdhOps Γ a} {ρ : Env (embedCtx Γ)} {v : (embedTy a).denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim (.ret e)) ρ)) :
    v = (mapExpr e).eval ρ :=
  mem_gsupp_pure hv

private theorem mem_gsupp_liftAuthPrim1 {Γ : List (Ty pqAtomicSig)} {a b : Ty pqSig}
    {A : AnsPred pqAuthPrimIface} {c : Comp pqxdhOps pqPrimIface [a] b}
    {e : Expr pqAtomicOps Γ (embedTy a)} {ρ : Env Γ} {v : (embedTy b).denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (liftAuthPrim1 c e) ρ)) :
    v ∈ gsupp pqAuthPrimIface A (wireEval (rawPrimLift1 c) (.cons (e.eval ρ) .nil)) := by
  dsimp only [liftAuthPrim1] at hv
  obtain ⟨z, hz, hv⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hz
  rw [compRename_eq_renameM, wireEval_renameM _ _ (.cons (e.eval ρ) .nil) _
    (fun _ u => by cases u with | zero => rfl | succ u' => nomatch u')] at hv
  exact hv

private theorem mem_gsupp_wireEval_ret {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {A : AnsPred pqAuthPrimIface} {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (.ret e) ρ)) : v = e.eval ρ :=
  mem_gsupp_pure hv

private theorem gsupp_wireEval_ret_imp {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {A : AnsPred pqAuthPrimIface} {e : Expr pqAtomicOps Γ t} {ρ : Env Γ}
    {P : t.denote → Prop} (h : P (e.eval ρ)) :
    ∀ v ∈ gsupp pqAuthPrimIface A (wireEval (.ret e) ρ), P v :=
  fun _ hv => (mem_gsupp_pure hv).symm ▸ h

section IrredNeq
attribute [local irreducible] wireEval gsupp

private theorem tryPauseWrap_neq_none {S : Setup} {K : ℕ} {opk : Bool} {A : AnsPred pqAuthPrimIface}
    (s : (embedTy shcrStTy).denote) (x : authSendQAtomicTy.denote)
    (hne : x.2.2.2.1.length ≠ x.2.2.2.2.length)
    (v : (embedTy (.opt (.prod (B 1568) pauseTy))).denote)
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (rawPrimLift1 (tryPauseWrap S K opk)) (.cons (s, x) .nil))) :
    v = none := by
  unfold rawPrimLift1 tryPauseWrap at hv
  rw [wireEval_mapComp_letV _ _ _ s rfl, wireEval_mapComp_letV _ _ _ x rfl] at hv
  obtain ⟨p, hp, hv⟩ := mem_gsupp_mapComp_bindV hv
  have hpeq : p = none := by
    unfold tryPauseC at hp; rw [wireEval_mapComp_iteC] at hp; split_ifs at hp
    · exact mem_gsupp_wireEval_mapComp_ret hp
    · rw [wireEval_mapComp_letV _ _ _ s.1 rfl] at hp
      obtain ⟨pc, hpc, h3⟩ := mem_gsupp_mapComp_bindV hp
      have hpc0 : pc = none := by
        unfold preCheckC at hpc
        rw [wireEval_mapComp_letV _ _ _ x.2.2.1 rfl, wireEval_mapComp_letV _ _ _ x.2.2.2.1 rfl,
          wireEval_mapComp_letV _ _ _ x.2.2.2.2 rfl, wireEval_mapComp_letV _ _ _ _ rfl] at hpc
        rw [wireEval_mapComp_iteC_pos _ _ _ _ ?_] at hpc
        · exact mem_gsupp_wireEval_mapComp_ret hpc
        · exact show (!decide (x.2.2.2.1.length = x.2.2.2.2.length)) = true by simp [decide_eq_false hne]
      subst hpc0; rw [wireEval_mapComp_caseOptV_none _ _ _ _ rfl] at h3
      exact mem_gsupp_wireEval_mapComp_ret h3
  subst hpeq; exact mem_gsupp_wireEval_mapComp_ret hv

private theorem shcrSendCore_neq_aNone {S : Setup} {F : AuthKindFuels} {opk : Bool}
    {A : AnsPred pqAuthPrimIface} (s : (embedTy shcrStTy).denote) (x : authSendQAtomicTy.denote)
    (hne : x.2.2.2.1.length ≠ x.2.2.2.2.length)
    (v : (Ty.prod authRespAtomicTy (embedTy shcrStTy)).denote)
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (shcrSendCoreC S F opk) (.cons (s, x) .nil))) :
    v = (.inl (), s) := by
  unfold shcrSendCoreC rawPrimLift1 at hv
  rw [wireEval_mapComp_letV _ _ _ s rfl, wireEval_mapComp_letV _ _ _ x rfl] at hv
  unfold shcrSendKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH.shcrSendKC at hv
  rw [wireEval_mapComp_iteC] at hv; split_ifs at hv
  · exact mem_gsupp_wireEval_mapComp_ret hv
  · rw [wireEval_mapComp_letV _ _ _ s.1 rfl] at hv
    obtain ⟨pc, hpc, h3⟩ := mem_gsupp_mapComp_bindV hv
    have hpc0 : pc = none := by
      unfold preCheckHC at hpc
      rw [wireEval_mapComp_letV _ _ _ x.2.2.1 rfl, wireEval_mapComp_letV _ _ _ x.2.2.2.1 rfl,
        wireEval_mapComp_letV _ _ _ x.2.2.2.2 rfl, wireEval_mapComp_letV _ _ _ _ rfl] at hpc
      rw [wireEval_mapComp_iteC_pos _ _ _ _ ?_] at hpc
      · exact mem_gsupp_wireEval_mapComp_ret hpc
      · exact show (!decide (x.2.2.2.1.length = x.2.2.2.2.length)) = true by simp [decide_eq_false hne]
    subst hpc0; rw [wireEval_mapComp_caseOptV_none _ _ _ _ rfl] at h3
    exact mem_gsupp_wireEval_mapComp_ret h3

end IrredNeq

private theorem shcr_baseArm_ok {S : Setup} {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS)
    {Γ : List (Ty pqAtomicSig)} (x : (embedTy arg).denote) (s : ShcrStTy.denote) (ρ : Env Γ)
    (hF : EnvFitsW w sEnc (.cons x (.cons s ρ)))
    {P : (Ty.prod (authCodec S).R ShcrStTy).denote → Prop} {cap : ℕ}
    (hCore : CompOkAt pqAuthPrimIface w A Q W (shcrBaseC step)
      (.cons (s.1.1, x) .nil) (fun p => P (p.1, ((p.2, s.1.2), s.2))) cap) :
    CompOkAt pqAuthPrimIface w A Q W (shcrBaseArmC (S := S) step (Γ := Γ)) (.cons x (.cons s ρ)) P cap := by
  unfold shcrBaseArmC; rw [← Nat.add_zero cap]
  exact compOkAt_bind (w1 := cap) (w2 := 0) hF
    (liftP1_ok hCore (.pair (.fst (.fst .v1)) .v0) (.cons x (.cons s ρ)) rfl hF ⟨trivial, trivial⟩ rfl)
    fun _ _ hp => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩, trivial⟩ hp (by rfl)

private theorem shcr_roAny_ok {w M N0 : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {argTy : Ty pqAtomicSig}
    {armC : Expr pqAtomicOps (argTy :: ShcrStTy :: [authQueryAtomicTy]) authBaseShadowStTy →
      Expr pqAtomicOps (argTy :: ShcrStTy :: [authQueryAtomicTy]) argTy →
      Comp pqAtomicOps pqAuthPrimIface (argTy :: ShcrStTy :: [authQueryAtomicTy]) (.prod authRespAtomicTy authBaseShadowStTy)}
    {bodyC : Comp pqAtomicOps pqAuthPrimIface [.prod authBaseShadowStTy argTy] (.prod authRespAtomicTy authBaseShadowStTy)}
    (hArmEq : armC (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 =
      .bind (.ret (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
        (compRename (renHead (Γ := argTy :: ShcrStTy :: [authQueryAtomicTy])) bodyC))
    {rShp : RShp authRespAtomicTy} {bShpOut : RShp authBaseShadowStTy}
    {stShpIn stShpOut : RShp ShcrStTy} {cap : ℕ}
    (hStSub : RShp.le ShcrStTy stShpIn stShpOut = true)
    (arg : argTy.denote) (s : ShcrStTy.denote) (q : authQueryAtomicTy.denote)
    (hBody : CompOkAt pqAuthPrimIface w A Q W bodyC (.cons ((s.1.1, s.2), arg) .nil)
      (fun p => SatW w M N0 rShp p.1 ∧ SatW w M N0 bShpOut p.2) cap)
    (hF : EnvFitsW w sEnc (.cons arg (.cons s (.cons q .nil))))
    (hSt : SatW w M N0 stShpIn s)
    (hBaseOut : ∀ (s : ShcrStTy.denote) (b' : authBaseShadowStTy.denote),
      SatW w M N0 stShpOut s → SatW w M N0 bShpOut b' → SatW w M N0 stShpOut ((b'.1, s.1.2), b'.2)) :
    CompOkAt pqAuthPrimIface w A Q W
      (.bind (armC (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
      (.cons arg (.cons s (.cons q .nil)))
      (fun v => SatW w M N0 rShp v.1 ∧ SatW w M N0 stShpOut v.2) cap := by
  have hArm : CompOkAt pqAuthPrimIface w A Q W (armC (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.cons arg (.cons s (.cons q .nil)))
      (fun p => SatW w M N0 rShp p.1 ∧ SatW w M N0 bShpOut p.2) cap := by
    rw [hArmEq, ← Nat.zero_add cap]
    exact compOkAt_bind (w1 := 0) (w2 := cap) hF
      (compOkAt_ret (P := fun z => z = ((s.1.1, s.2), arg)) ⟨⟨trivial, trivial⟩, trivial⟩ rfl (by rfl))
      fun _ _ hzeq => by subst hzeq; exact compOkAt_compRename_eq (renHead (Γ := _)) (by krfl) hBody
  rw [← Nat.add_zero cap]
  exact compOkAt_bind (w1 := cap) (w2 := 0) hF hArm fun p _ hp =>
    compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
      ⟨hp.1, hBaseOut s p.2 (sat_rshp_le hStSub hSt) hp.2⟩ (by rfl)

private def shcrOnWorkCap (F : AuthKindFuels) : ℕ :=
  4018816300 + 455649000 * F.K_on + 222200 * F.K_ro + 44548000 * bits F.K_cap

private def shcrOffWorkCap (F : AuthKindFuels) : ℕ :=
  30377500 + 29868000 * bits F.K_cap

private theorem shcr_sendArm_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (s : ShcrStTy.denote) (x : authSendQAtomicTy.denote)
    (sE : Expr pqAtomicOps Γ (embedTy shcrStTy)) (xE : Expr pqAtomicOps Γ authSendQAtomicTy)
    (roE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy)
    (hsE : sE.eval ρ = s.1) (hxE : xE.eval ρ = x) (hroE : ∀ p, roE.eval (.cons p ρ) = s.2)
    (hsF : exprFitsW w sEnc sE ρ) (hxF : exprFitsW w sEnc xE ρ)
    (hroF : ∀ p, exprFitsW w sEnc roE (.cons p ρ))
    (hsW : exprWork (pqPrimRawSiteDPlus w).f sE ρ = 0)
    (hxW : exprWork (pqPrimRawSiteDPlus w).f xE ρ = 0)
    (hroW : ∀ p, exprWork (pqPrimRawSiteDPlus w).f roE (.cons p ρ) = 0)
    (hS : SatW w 0 (authN0 b k) stW s) (hX : SatW w 0 (authN0 b k) sendShW x) :
    let Fk := FK S b
    DomOk w (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
        shcrSendKC S Fk.K_on Fk.K_ro opk st a) (.pair sE xE))
      (syncShcrShadowRespC Fk.K_cap .v0 roE)) ρ
      (fun v => SatW w 0 (authN0 b k) respOnOutW v.1 ∧ SatW w 0 (authN0 b (k + 1)) stW v.2)
      (3520471300 + 77102000 * Fk.K_on + 222200 * Fk.K_ro + 44548000 * bits Fk.K_cap) := by
  intro Fk
  have hCtx : RegimeCtx w 0 (authN0 b k) Fk :=
    auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hCore := cert_prim_dom2 hCtx (Nat.zero_le _) (eval_shcrSend_dom S Fk opk)
    (shcr_caps_send S Fk opk) (tagsSmall_of_smallB (by omega) _ (by decide))
    (compNatLitsOk_of_leB hN _ (shcr_lits_send S Fk opk)) (.cons (s.1, x) .nil)
    ⟨⟨(valFitsW_of_sat_rshp hCtx stW_fitsOk hS).1, valFitsW_of_sat_rshp hCtx sendShW_fitsOk hX⟩, trivial⟩
    ⟨⟨hS.1, hX⟩, trivial⟩ (cap := 3475163500 + 77102000 * Fk.K_on + 222200 * Fk.K_ro)
    (by clear * -; omega)
  have hW0 : exprWork (pqPrimRawSiteDPlus w).f (.pair sE xE) ρ = 0 := by dsimp only [exprWork]; rw [hsW, hxW]
  unfold shcrSendCoreC at hCore
  refine compOkAt_mono
    (compOkAt_bind hF (liftP1_ok hCore (.pair sE xE) ρ (Prod.ext hsE hxE) hF ⟨hsF, hxF⟩ hW0)
      fun p hpF hpS => compOkAt_post_mono
        (compOkAt_syncShcr_dom hCtx hN (Nat.zero_le _) (.cons p ρ) ⟨hpF, hF⟩ .v0 roE trivial (hroF p) rfl (hroW p)
          hpS.2 ((hroE p).symm ▸ hS.2))
        fun _ ⟨h1, h2, h3⟩ => ⟨h1 ▸ hpS.1, sat_rshp_step stWNext_leShift stW_noM (authN0_succ b k).le ⟨h2 ▸ hpS.2, h3⟩⟩)
    (fun _ h => h) (by clear * -; omega)

private theorem shcr_sendArm_hon {S : Setup} {b : QueryBudget} {w n k M : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (hM : M ≤ 2 ^ 17) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (s : ShcrStTy.denote) (x : authSendQAtomicTy.denote) (t : AuthQuery S)
    (ht : (∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
      (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M))
    (sE : Expr pqAtomicOps Γ (embedTy shcrStTy)) (xE : Expr pqAtomicOps Γ authSendQAtomicTy)
    (roE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy)
    (hsE : sE.eval ρ = s.1) (hxE : xE.eval ρ = x) (hroE : ∀ p, roE.eval (.cons p ρ) = s.2)
    (hsF : exprFitsW w sEnc sE ρ) (hxF : exprFitsW w sEnc xE ρ)
    (hroF : ∀ p, exprFitsW w sEnc roE (.cons p ρ))
    (hsW : exprWork (pqPrimHonestSiteD w).f sE ρ = 0)
    (hxW : exprWork (pqPrimHonestSiteD w).f xE ρ = 0)
    (hroW : ∀ p, exprWork (pqPrimHonestSiteD w).f roE (.cons p ρ) = 0)
    (hS : SatW w 0 (authN0 b k) stH s) (hX : SatW w M (authN0 b k) sendShH x) :
    let Fk := FK S b
    ∃ cap, CompOkAt pqAuthPrimIface w HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w)
      (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
          shcrSendKC S Fk.K_on Fk.K_ro opk st a) (.pair sE xE))
        (syncShcrShadowRespC Fk.K_cap .v0 roE)) ρ
      (fun v => RespFitR t (authRdec (projVal authRT v.1)) ∧ SatW w 0 (authN0 b (k + 1)) stH v.2) cap := by
  intro Fk
  have hCtx : RegimeCtx w M (authN0 b k) Fk := auth_ctx hs hM (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hSM := sat_rshp_mono_noM (M2 := M) stH_noM le_rfl hS
  obtain ⟨w0, hCore⟩ := cert_prim_hon2 hCtx (eval_shcrSend_hon S Fk opk)
    (shcr_caps_send S Fk opk) (tagsSmall_of_smallB (by omega) _ (by decide))
    (compNatLitsOk_of_leB hN _ (shcr_lits_send S Fk opk)) (.cons (s.1, x) .nil)
    ⟨⟨(valFitsW_of_sat_rshp hCtx stH_fitsOk hSM).1, valFitsW_of_sat_rshp hCtx sendShH_fitsOk hX⟩, trivial⟩
    ⟨⟨hSM.1, hX⟩, trivial⟩
  have hW0 : exprWork (pqPrimHonestSiteD w).f (.pair sE xE) ρ = 0 := by dsimp only [exprWork]; rw [hsW, hxW]
  unfold shcrSendCoreC at hCore
  refine ⟨w0 + (45307800 + 44548000 * bits Fk.K_cap), compOkAt_bind hF
    (liftP1_ok hCore (.pair sE xE) ρ (Prod.ext hsE hxE) hF ⟨hsF, hxF⟩ hW0) fun p hpF hpS =>
    compOkAt_post_mono
      (compOkAt_syncShcr_hon hCtx hN (.cons p ρ) ⟨hpF, hF⟩ .v0 roE trivial (hroF p) rfl (hroW p)
        hpS.2 ((hroE p).symm ▸ hSM.2))
      fun _ ⟨h1, h2, h3⟩ =>
        ⟨respSendOutH_to_respFitR ht (h1 ▸ hpS.1),
         sat_rshp_step stHNext_leShift stH_noM (authN0_succ b k).le ⟨h2 ▸ hpS.2, h3⟩⟩⟩

section IrredSendNeq
attribute [local irreducible] wireEval gsupp shcrSendKC syncShcrShadowRespC

private theorem shcr_sendArm_neq_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (s : ShcrStTy.denote) (x : authSendQAtomicTy.denote) (t : AuthQuery S)
    (hne : x.2.2.2.1.length ≠ x.2.2.2.2.length)
    (sE : Expr pqAtomicOps Γ (embedTy shcrStTy)) (xE : Expr pqAtomicOps Γ authSendQAtomicTy)
    (roE : Expr pqAtomicOps (.prod authRespAtomicTy (embedTy shcrStTy) :: Γ) roBothAvlTy)
    (hsE : sE.eval ρ = s.1) (hxE : xE.eval ρ = x) (hroE : ∀ p, roE.eval (.cons p ρ) = s.2)
    (hroF : ∀ p, exprFitsW w sEnc roE (.cons p ρ))
    (hroW : ∀ p, exprWork (pqPrimHonestSiteD w).f roE (.cons p ρ) = 0)
    (hS : SatW w 0 (authN0 b k) stH s) :
    let Fk := FK S b
    ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
          shcrSendKC S Fk.K_on Fk.K_ro opk st a) (.pair sE xE))
        (syncShcrShadowRespC Fk.K_cap .v0 roE)) ρ),
      RespFitR t (authRdec (projVal authRT v.1)) ∧ SatW w 0 (authN0 b (k + 1)) stH v.2 := by
  intro Fk
  refine gsupp_wireEval_bind_elim fun p hp => ?_
  have hp0 : p ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (shcrSendCoreC S Fk opk) (.cons (s.1, x) .nil)) := by
    have h1 := mem_gsupp_liftAuthPrim1 hp
    have hpx : (Expr.pair sE xE).eval ρ = (s.1, x) := Prod.ext hsE hxE
    rw [hpx] at h1; unfold shcrSendCoreC; exact h1
  rw [shcrSendCore_neq_aNone (F := Fk) s.1 x hne p hp0]
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hsF := valFitsW_of_sat_rshp hCtx stH_fitsOk hS
  have hsM := sat_rshp_le stH_mono_step hS
  have hSy := compOkAt_syncShcr_hon hCtx (authN0_ge32 b k)
    (.cons (t := .prod authRespAtomicTy (embedTy shcrStTy)) (.inl (), s.1) ρ)
    ⟨⟨trivial, hsF.1⟩, hF⟩ .v0 roE trivial (hroF _) rfl (hroW _) hsM.1 ((hroE _).symm ▸ hS.2)
  exact fun v => imp_comp (fun ⟨h1, h2, h3⟩ =>
    ⟨by rw [h1]; cases t <;> trivial,
     sat_rshp_step stHNext_leShift stH_noM (authN0_succ b k).le ⟨h2 ▸ hsM.1, h3⟩⟩) (hSy.2.1 v)

end IrredSendNeq

private theorem shcr_recvArm_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (opk : Bool)
    (s : ShcrStTy.denote) (q : (authCodec S).Q.denote) (x : authRecvQAtomicTy.denote)
    (hF : EnvFitsW w sEnc (.cons x (.cons s (.cons q .nil))))
    (hS : SatW w 0 (authN0 b k) stW s) (hX : SatW w 0 (authN0 b k) recvShW x) :
    let Fk := FK S b
    DomOk w (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
        shcrAcceptKB S Fk.K_on Fk.K_ro opk st a) (.pair (.fst .v1) .v0))
      (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2))) (.cons x (.cons s (.cons q .nil)))
      (fun v => SatW w 0 (authN0 b k) respOnOutW v.1 ∧ SatW w 0 (authN0 b (k + 1)) stW v.2)
      (shcrOnWorkCap Fk) := by
  intro Fk
  have hCtx : RegimeCtx w 0 (authN0 b k) Fk :=
    auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hSm : TagsSmall (authN0 b k) (tsRecv opk) := by
    cases opk <;> exact tagsSmall_of_smallB (by omega) _ (by decide)
  have hCore := cert_prim_dom2 hCtx (Nat.zero_le _) (eval_shcrRecv_dom S Fk opk)
    (shcr_caps_recv S Fk opk) hSm (compNatLitsOk_of_leB hN _ (shcr_lits_recv S Fk opk))
    (.cons (s.1, x) .nil) ⟨⟨hF.2.1.1, hF.1⟩, trivial⟩ ⟨⟨hS.1, hX⟩, trivial⟩
    (cap := 2591693500 + 151680000 * Fk.K_on + 190700 * Fk.K_ro) (by clear * -; omega)
  let ρ0 : Env [authRecvQAtomicTy, ShcrStTy, (authCodec S).Q] := .cons x (.cons s (.cons q .nil))
  unfold shcrRecvCoreC at hCore
  refine compOkAt_mono
    (compOkAt_bind hF (liftP1_ok hCore (.pair (.fst .v1) .v0) ρ0 rfl hF ⟨trivial, trivial⟩ rfl)
      fun p hpF hpS => compOkAt_post_mono
        (compOkAt_syncShcr_dom hCtx hN (Nat.zero_le _) (.cons p ρ0)
          ⟨hpF, hF⟩ .v0 (.snd .v2) trivial trivial rfl rfl hpS.2 hS.2)
        fun _ ⟨h1, h2, h3⟩ => ⟨h1 ▸ hpS.1, sat_rshp_step stWNext_leShift stW_noM (authN0_succ b k).le ⟨h2 ▸ hpS.2, h3⟩⟩)
    (fun _ h => h) (by unfold shcrOnWorkCap; clear * -; omega)

section IrredRecvHon
attribute [local irreducible] wireEval gsupp shcrAcceptKB syncShcrShadowRespC

private theorem shcr_recvArm_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (opk : Bool)
    (s : ShcrStTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil)))
    (hS : SatW w 0 (authN0 b k) stH s)
    (ki : Fin S.N_id) (j : Fin S.N_recv) (x : authRecvQAtomicTy.denote) (msg : PreKeyMsg)
    (hEq : (∃ o, t = .recvOPK ki j o msg ∧ x = (ki.val, j.val, o.val, preKeyMsgV msg)) ∨
      (∃ l, t = .recvNoOPK ki j l msg ∧ x = (ki.val, j.val, l.val, preKeyMsgV msg)))
    (hxF : ValFitsW w sEnc authRecvQAtomicTy x) :
    let Fk := FK S b
    ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
          shcrAcceptKB S Fk.K_on Fk.K_ro opk st a) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2)))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      RespFitR t (authRdec (projVal authRT v.1)) ∧ SatW w 0 (authN0 b (k + 1)) stH v.2 := by
  have hn20 : n ≤ 2 ^ 20 := hs.2.2.1; have hN := authN0_ge32 b k; let Fk := FK S b
  have hCaps := shcr_caps_recv S Fk opk
  have hSm : TagsSmall (authN0 b k) (tsRecv opk) := by
    cases opk <;> exact tagsSmall_of_smallB (by omega) _ (by decide)
  have hLits := compNatLitsOk_of_leB hN _ (shcr_lits_recv S Fk opk)
  let ρ0 : Env [authRecvQAtomicTy, ShcrStTy, (authCodec S).Q] :=
    .cons x (.cons s (.cons ((authCodec S).qenc t) .nil))
  have hF0 : EnvFitsW w sEnc ρ0 := ⟨hxF, hF⟩
  have hFin : ∀ {M cap} (hCtx : RegimeCtx w M (authN0 b k) Fk) (rShp : RShp authRespAtomicTy),
      (∀ r, SatW w M (authN0 b k) rShp r → RespFitR t (authRdec (projVal authRT r))) →
      CompOkAt pqAuthPrimIface w HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w)
        (shcrRecvCoreC S Fk opk) (.cons (s.1, x) .nil)
        (fun p => SatW w M (authN0 b k) rShp p.1 ∧ SatW w M (authN0 b k) (shcrStShpH nNext) p.2) cap →
      SatW w M (authN0 b k) (roBothAvlShpW n0N) s.2 →
      ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
        (wireEval (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
            shcrAcceptKB S Fk.K_on Fk.K_ro opk st a) (.pair (.fst .v1) .v0))
          (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2))) ρ0),
        RespFitR t (authRdec (projVal authRT v.1)) ∧ SatW w 0 (authN0 b (k + 1)) stH v.2 :=
    fun hCtx _ hR hCore hRo => by
      unfold shcrRecvCoreC at hCore
      exact (compOkAt_bind hF0 (liftP1_ok hCore (.pair (.fst .v1) .v0) ρ0 rfl hF0 ⟨trivial, trivial⟩ rfl)
        fun p hpF hpS => compOkAt_post_mono
          (compOkAt_syncShcr_hon hCtx hN (.cons p ρ0) ⟨hpF, hxF, hF⟩ .v0 (.snd .v2)
            trivial trivial rfl rfl hpS.2 hRo)
          fun _ ⟨h1, h2, h3⟩ =>
            ⟨hR _ (h1 ▸ hpS.1),
             sat_rshp_step stHNext_leShift stH_noM (authN0_succ b k).le ⟨h2 ▸ hpS.2, h3⟩⟩).2.1
  by_cases hkem : 165 ≤ msg.hdr.kemCt.length
  · have hM : msg.aeadCt.length ≤ 2 ^ 17 := by
      obtain ⟨fi, hq3⟩ := authQueryOnShp3_sat (w := w) (M := 0) (idx := 0) hs.2.2.2.1 hN hn20 t
        (by rcases hEq with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl) hq
      rcases hEq with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
        (fin_cases fi <;>
          (have hct := hq3.2.2.2.2.2.2.1; dsimp only [RShp.toAbsVal, BaseShp.toAbsVal, LinB.eval,
            LinB.const, pbDom, pqLevPred, bMaxM, bC, recvSh3, preKeyMsgShp3, preKeyMsgV] at hct;
           clear * - hct; omega))
    have hCtxM : RegimeCtx w msg.aeadCt.length (authN0 b k) Fk := auth_ctx hs hM (hk.trans (Nat.le_succ _))
    have hSM := sat_rshp_mono_noM (M2 := msg.aeadCt.length) stH_noM le_rfl hS
    have hxS : SatW w msg.aeadCt.length (authN0 b k) recvShH x := by
      rcases hEq with ⟨o, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
      · exact authQueryRecvShpH_sat (w := w) (idx := 0) (M := msg.aeadCt.length) hs.2.2.2.1 hN hn20 _
          (Or.inl ⟨ki, j, o, msg, rfl, le_rfl⟩) hq
      · exact authQueryRecvShpH_sat (w := w) (idx := 0) (M := msg.aeadCt.length) hs.2.2.2.1 hN hn20 _
          (Or.inr ⟨ki, j, l, msg, rfl, le_rfl⟩) hq
    obtain ⟨_, hCore⟩ := cert_prim_hon2 hCtxM (eval_shcrRecv_hon S Fk opk) hCaps hSm hLits
      (.cons (s.1, x) .nil) ⟨⟨hF.1.1, hxF⟩, trivial⟩ ⟨⟨hSM.1, hxS⟩, trivial⟩
    have hRecTag : (∃ ki' j' o' m', t = .recvOPK ki' j' o' m' ∧ 165 ≤ m'.hdr.kemCt.length ∧ msg.aeadCt.length ≤ m'.aeadCt.length) ∨
        (∃ ki' j' l' m', t = .recvNoOPK ki' j' l' m' ∧ 165 ≤ m'.hdr.kemCt.length ∧ msg.aeadCt.length ≤ m'.aeadCt.length) := by
      rcases hEq with ⟨o, rfl, _⟩ | ⟨l, rfl, _⟩
      · exact Or.inl ⟨ki, j, o, msg, rfl, hkem, le_rfl⟩
      · exact Or.inr ⟨ki, j, l, msg, rfl, hkem, le_rfl⟩
    exact hFin hCtxM (respRecvOutH S) (fun _ => respRecvOutH_to_respFitR hRecTag) hCore hSM.2
  · have hCtx0 : RegimeCtx w 0 (authN0 b k) Fk :=
      auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
    have hxS : SatW w 0 (authN0 b k) recvShShortH x := by
      rcases hEq with ⟨o, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
      · exact authQueryRecvShortKemShpH_sat (w := w) (idx := 0) (M := 0) hs.2.2.2.1 hN hn20 _
          (Or.inl ⟨ki, j, o, msg, rfl, by omega⟩) hq
      · exact authQueryRecvShortKemShpH_sat (w := w) (idx := 0) (M := 0) hs.2.2.2.1 hN hn20 _
          (Or.inr ⟨ki, j, l, msg, rfl, by omega⟩) hq
    obtain ⟨_, hCore⟩ := cert_prim_hon2 hCtx0 (eval_shcrRecv_shortKemH S Fk opk) hCaps hSm hLits
      (.cons (s.1, x) .nil) ⟨⟨hF.1.1, hxF⟩, trivial⟩ ⟨⟨hS.1, hxS⟩, trivial⟩
    exact hFin hCtx0 (respRecvShortKemOutH S) (fun _ => respRecvShortKemOutH_to_respFitR) hCore hS.2

end IrredRecvHon

/-! ## §3. Unified Pre+Post `handle` Closers (`dom`, `short`, & `hon`) -/

private theorem shcr_sendBoth_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (opk : Bool)
    (s : ShcrStTy.denote) (t : AuthQuery S) (x : authSendQAtomicTy.denote)
    (hk0 : (authGame S).kind t = 0)
    (hF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil)))
    (hxF : ValFitsW w sEnc authSendQAtomicTy x)
    (hS : SatW w 0 (authN0 b k) stW s) (hxS : SatW w 0 (authN0 b k) sendShW x) :
    let Fk := FK S b
    let Ppost : (Ty.prod (authCodec S).R ShcrStTy).denote → Prop := fun v =>
      (if (authGame S).kind t = 0 then SatW w 0 (authN0 b k) respOnOutW v.1
      else SatW w 0 (authN0 b k) respOffOutW v.1) ∧ SatW w 0 (authN0 b (k + 1)) stW v.2
    let Ppause : (Ty.prod (PB 1568) (.prod ShcrPauseTy ShcrStTy)).denote → Prop := fun u =>
      (authGame S).kind t = 0 ∧ u.1.length ≤ 116508 ∧
      SatW w 0 (authN0 b (k + 1)) pauseW u.2.1 ∧ SatW w 0 (authN0 b (k + 1)) stW u.2.2
    let cap := if (authGame S).kind t = 0 then shcrOnWorkCap Fk else shcrOffWorkCap Fk
    (DomOk w (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
          shcrSendKC S Fk.K_on Fk.K_ro opk st a) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2)))
      (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) Ppost cap ∧
     compQFit pqPrimShortRawAns AuthPTagDomQ
      (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
          shcrSendKC S Fk.K_on Fk.K_ro opk st a) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2)))
      (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
    (DomOk w (.bind (liftAuthPrim1 (tryPauseWrap S Fk.K_on opk) (.pair (.fst .v1) .v0))
        (.caseOpt .v0
          (.bind (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
              shcrSendKC S Fk.K_on Fk.K_ro opk st a) (.pair (.fst .v2) .v1))
            (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
      (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) (Sum.elim Ppost Ppause) cap ∧
     compQFit pqPrimShortRawAns AuthPTagDomQ
      (.bind (liftAuthPrim1 (tryPauseWrap S Fk.K_on opk) (.pair (.fst .v1) .v0))
        (.caseOpt .v0
          (.bind (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
              shcrSendKC S Fk.K_on Fk.K_ro opk st a) (.pair (.fst .v2) .v1))
            (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
      (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))) := by
  intro Fk Ppost Ppause cap
  have hN := authN0_ge32 b k
  have hCtx : RegimeCtx w 0 (authN0 b k) Fk :=
    auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  dsimp only [Ppost, Ppause, cap]; simp only [hk0, ↓reduceIte]
  have hSendS := cert_prim_short hCtx (Nat.zero_le _) (eval_shcrSend_short S Fk opk)
    (shcr_caps_send S Fk opk) (tagsSmall_of_smallB (by omega) _ (by decide))
    (compNatLitsOk_of_leB hN _ (shcr_lits_send S Fk opk)) (.cons (s.1, x) .nil)
    ⟨⟨hF.1.1, hxF⟩, trivial⟩ ⟨⟨hS.1, hxS⟩, trivial⟩
  unfold shcrSendCoreC at hSendS
  have hPauseDom := cert_prim_dom1 hCtx (Nat.zero_le _) (eval_shcrTryPauseWrap_dom S Fk opk)
    (shcr_caps_tryPause S Fk opk) (tagsSmall_of_smallB (by omega) _ (by decide))
    (compNatLitsOk_of_leB hN _ (shcr_lits_tryPause S Fk opk)) (.cons (s.1, x) .nil)
    ⟨⟨hF.1.1, hxF⟩, trivial⟩ ⟨⟨hS.1, hxS⟩, trivial⟩
    (P := fun o => SatW w 0 (authN0 b k) (OptTag.any, (bMaxM, pauseW)) o)
    (cap := 498345000 + 378547000 * Fk.K_on) (fun _ h => h) (by dsimp only [Fk]; clear * -; omega)
  have hPauseS := cert_prim_short hCtx (Nat.zero_le _) (eval_shcrTryPauseWrap_short S Fk opk)
    (shcr_caps_tryPause S Fk opk) (tagsSmall_of_smallB (by omega) _ (by decide))
    (compNatLitsOk_of_leB hN _ (shcr_lits_tryPause S Fk opk)) (.cons (s.1, x) .nil)
    ⟨⟨hF.1.1, hxF⟩, trivial⟩ ⟨⟨hS.1, hxS⟩, trivial⟩
  unfold tryPauseWrapC at hPauseDom hPauseS
  let ρ0 : Env [authSendQAtomicTy, ShcrStTy, (authCodec S).Q] :=
    .cons x (.cons s (.cons ((authCodec S).qenc t) .nil))
  have hSndPost := shcr_sendArm_dom hs hk opk ρ0
    ⟨hxF, hF⟩ s x (.fst .v1) .v0 (.snd .v2) rfl rfl (fun _ => rfl) trivial trivial (fun _ => trivial)
    rfl rfl (fun _ => rfl) hS hxS
  refine ⟨⟨⟨hSndPost.1, hSndPost.2.1, hSndPost.2.2.1,
      hSndPost.2.2.2.trans (by unfold shcrOnWorkCap; dsimp only [Fk]; clear * -; omega)⟩,
    ⟨⟨trivial, fun _ hz => by cases mem_gsupp_pure hz; exact compQFit_compRename_eq dropShadow0 rfl hSendS⟩,
     fun _ _ => compQFit_of_noQueriesB _ (by unfold syncShcrShadowRespC; krfl) _⟩⟩,
    ?_, ?_⟩
  · let wbSend := 3520471300 + 77102000 * Fk.K_on + 222200 * Fk.K_ro + 44548000 * bits Fk.K_cap
    refine compOkAt_mono
      (compOkAt_bind ⟨hxF, hF⟩
        (liftP1_ok hPauseDom (.pair (.fst .v1) .v0) ρ0 rfl ⟨hxF, hF⟩ ⟨trivial, trivial⟩ rfl)
        fun p hpF hpS => compOkAt_caseOpt (w := w) (e := .v0) (we := 0) (wb := wbSend)
          (ρ := .cons p ρ0) ⟨hpF, hxF, hF⟩ trivial le_rfl
          (fun _ => compOkAt_wrapInl
            (shcr_sendArm_dom hs hk opk (.cons p ρ0) ⟨hpF, hxF, hF⟩ s x (.fst .v2) .v1 (.snd .v3)
              rfl rfl (fun _ => rfl) trivial trivial (fun _ => trivial) rfl rfl (fun _ => rfl) hS hxS)
            ⟨hpF, hxF, hF⟩)
          (fun dp hdp _ => by
            change p = some dp at hdp; rw [hdp] at hpS
            exact compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩⟩
              ⟨trivial, hpS.1.1, sat_rshp_mono_noM pauseW_noM (authN0_mono_succ b k) hpS.2,
               sat_rshp_mono_noM stW_noM (authN0_mono_succ b k) hS⟩ (Nat.zero_le _)))
      (fun _ h => h) (by unfold shcrOnWorkCap; dsimp only [wbSend]; clear * -; omega)
  · refine ⟨⟨trivial, fun _ hz => by cases mem_gsupp_pure hz; exact compQFit_compRename_eq dropShadow0 rfl hPauseS⟩,
      fun p _ => by
        cases p with
        | none =>
            exact ⟨⟨⟨trivial, fun _ hz => by cases mem_gsupp_pure hz; exact compQFit_compRename_eq dropShadow0 rfl hSendS⟩,
              fun _ _ => compQFit_of_noQueriesB _ (by unfold syncShcrShadowRespC; krfl) _⟩, fun _ _ => trivial⟩
        | some _ => trivial⟩

private theorem shcr_recvBoth_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (opk : Bool)
    (s : ShcrStTy.denote) (t : AuthQuery S) (x : authRecvQAtomicTy.denote) (fi : Fin 3)
    (hk0 : (authGame S).kind t = 0)
    (hF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil)))
    (hxF : ValFitsW w sEnc authRecvQAtomicTy x)
    (hS : SatW w 0 (authN0 b k) stW s) (hx3 : SatW w 0 (authN0 b k) (recvSh3 fi) x) :
    let Fk := FK S b
    let Ppost : (Ty.prod (authCodec S).R ShcrStTy).denote → Prop := fun v =>
      (if (authGame S).kind t = 0 then SatW w 0 (authN0 b k) respOnOutW v.1
      else SatW w 0 (authN0 b k) respOffOutW v.1) ∧ SatW w 0 (authN0 b (k + 1)) stW v.2
    let cap := if (authGame S).kind t = 0 then shcrOnWorkCap Fk else shcrOffWorkCap Fk
    DomOk w (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
        shcrAcceptKB S Fk.K_on Fk.K_ro opk st a) (.pair (.fst .v1) .v0))
      (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2)))
      (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) Ppost cap ∧
    compQFit pqPrimShortRawAns AuthPTagDomQ
      (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
          shcrAcceptKB S Fk.K_on Fk.K_ro opk st a) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2)))
      (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  intro Fk Ppost cap
  have hN := authN0_ge32 b k
  have hCtx : RegimeCtx w 0 (authN0 b k) Fk :=
    auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  dsimp only [Ppost, cap]; simp only [hk0, ↓reduceIte]
  have hSmR : TagsSmall (authN0 b k) (tsRecv opk) := by
    cases opk <;> exact tagsSmall_of_smallB (by omega) _ (by decide)
  have hRS := cert_prim_short hCtx (Nat.zero_le _) (eval_shcrRecv_short S Fk opk fi)
    (shcr_caps_recv S Fk opk) hSmR (compNatLitsOk_of_leB hN _ (shcr_lits_recv S Fk opk))
    (.cons (s.1, x) .nil) ⟨⟨hF.1.1, hxF⟩, trivial⟩ ⟨⟨hS.1, hx3⟩, trivial⟩
  unfold shcrRecvCoreC at hRS
  exact ⟨shcr_recvArm_dom hs hk opk s _ x ⟨hxF, hF⟩ hS (sat_rshp_le (by fin_cases fi <;> krfl) hx3),
    ⟨⟨trivial, fun _ hz => by cases mem_gsupp_pure hz; exact compQFit_compRename_eq dropShadow0 rfl hRS⟩,
     fun _ _ => compQFit_of_noQueriesB _ (by unfold syncShcrShadowRespC; krfl) _⟩⟩

private theorem shcr_baseDomShort {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : ShcrStTy.denote) (t : AuthQuery S)
    (hF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil)))
    (hS : SatW w 0 (authN0 b k) stW s)
    (arg : Ty pqSig) (x : (embedTy arg).denote) (argShp : RShp (embedTy arg))
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS)
    (ts : List FuelTag) (c0 : ℕ) (hc0 : c0 ≤ 4018816300) (hxF : ValFitsW w sEnc (embedTy arg) x)
    (hxS : SatW w 0 (authN0 b k) argShp x)
    (hCert : checkWp2 respOnOutW (authStShpW nNext) c0 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true ts (.cons (authStShpW n0N, argShp) .nil)
        (shcrBaseC step)) = true)
    (hShort : checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true ts
        (.cons (authStShpW n0N, argShp) .nil) (shcrBaseC step)) = true ∨
      compQPred (fun _ => false) (shcrBaseArmC (S := S) (Γ := [authQueryAtomicTy]) step) = true)
    (hCaps : CapsOk (FK S b) (compLoopCaps pqAuthPrimIface (shcrBaseC step)) ts)
    (hSm : TagsSmall (authN0 b k) ts)
    (hLits : CompNatLitsOk pqAuthPrimIface (authN0 b k) (AuthAtomicSmpOk (authN0 b k)) (shcrBaseC step)) :
    DomOk w (shcrBaseArmC (S := S) step) (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (fun v => SatW w 0 (authN0 b k) respOnOutW v.1 ∧ SatW w 0 (authN0 b (k + 1)) stW v.2)
      (shcrOnWorkCap (FK S b)) ∧
    compQFit pqPrimShortRawAns AuthPTagDomQ (shcrBaseArmC (S := S) step)
      (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hsM := sat_rshp_le stW_mono_step hS
  refine ⟨shcr_baseArm_ok step x s (.cons ((authCodec S).qenc t) .nil) ⟨hxF, hF⟩
    (compOkAt_post_mono
      (cert_prim_dom2 hCtx (Nat.zero_le _) hCert hCaps hSm hLits (.cons (s.1.1, x) .nil)
        ⟨⟨hF.1.1.1, hxF⟩, trivial⟩ ⟨⟨hS.1.1, hxS⟩, trivial⟩
        (cap := shcrOnWorkCap (FK S b)) (by unfold shcrOnWorkCap; clear * - hc0; omega))
      fun _ ⟨h1, h2⟩ =>
        ⟨h1, sat_rshp_step stWNext_leShift stW_noM (authN0_succ b k).le ⟨⟨h2, hsM.1.2⟩, hsM.2⟩⟩), ?_⟩
  rcases hShort with hSrt | hNoQ
  · exact ⟨⟨trivial, fun _ hz => by
      cases mem_gsupp_pure hz
      exact compQFit_compRename_eq dropShadow0 rfl
        (cert_prim_short hCtx (Nat.zero_le _) hSrt hCaps hSm hLits (.cons (s.1.1, x) .nil)
          ⟨⟨hF.1.1.1, hxF⟩, trivial⟩ ⟨⟨hS.1.1, hxS⟩, trivial⟩)⟩, fun _ _ => trivial⟩
  · exact compQFit_of_noQueriesB _ hNoQ _

private theorem shcr_genSpk_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : ShcrStTy.denote) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc (.genSPK u j)) .nil)))
    (hQFit : ValFitsW w sEnc (.prod .nat .nat : Ty pqAtomicSig) (u.val, j.val))
    (hS : SatW w 0 (authN0 b k) stW s)
    (hqS : SatW w 0 (authN0 b k) (t := .prod .nat .nat) (NatB.ofN, NatB.ofN) (u.val, j.val)) :
    let Fk := FK S b
    DomOk w (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x =>
          shcrGenSpkB S Fk.K_on st x) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))
      (.cons (u.val, j.val) (.cons s (.cons ((authCodec S).qenc (.genSPK u j)) .nil)))
      (fun v => SatW w 0 (authN0 b k) respOnOutW v.1 ∧ SatW w 0 (authN0 b (k + 1)) stW v.2)
      (shcrOnWorkCap Fk) ∧
    compQFit pqPrimShortRawAns AuthPTagDomQ
      (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x =>
          shcrGenSpkB S Fk.K_on st x) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))
      (.cons (u.val, j.val) (.cons s (.cons ((authCodec S).qenc (.genSPK u j)) .nil))) := by
  intro Fk
  have hN := authN0_ge32 b k
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hCap := shcr_caps_genSpk S Fk
  have hSm6 := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1, o1, o1, o1, o1, o1] (by decide)
  have hL := compNatLitsOk_of_leB hN _ (shcr_lits_genSpk S Fk)
  have hsM := sat_rshp_le stW_mono_step hS
  have hC := cert_prim_dom2 hCtx (Nat.zero_le _) (eval_shcrGenSpk_dom S Fk) hCap hSm6 hL
    (.cons (s.1, (u.val, j.val)) .nil) ⟨⟨hF.1.1, hQFit⟩, trivial⟩ ⟨⟨hS.1, hqS⟩, trivial⟩
    (cap := shcrOnWorkCap Fk) (by unfold shcrOnWorkCap; clear * -; omega)
  have hCS := cert_prim_short hCtx (Nat.zero_le _) (eval_shcrGenSpk_short S Fk) hCap hSm6 hL
    (.cons (s.1, (u.val, j.val)) .nil) ⟨⟨hF.1.1, hQFit⟩, trivial⟩ ⟨⟨hS.1, hqS⟩, trivial⟩
  unfold shcrGenSpkCoreC at hC hCS
  refine ⟨?_, ⟨⟨trivial, fun _ hz => by cases mem_gsupp_pure hz; exact compQFit_compRename_eq dropShadow0 rfl hCS⟩,
    fun _ _ => trivial⟩⟩
  rw [← Nat.add_zero (shcrOnWorkCap Fk)]
  exact compOkAt_bind (w1 := shcrOnWorkCap Fk) (w2 := 0) ⟨hQFit, hF⟩
    (liftP1_ok hC (.pair (.fst .v1) .v0) _ rfl ⟨hQFit, hF⟩ ⟨trivial, trivial⟩ rfl)
    fun _ _ ⟨h1, h2⟩ => compOkAt_ret ⟨trivial, trivial, trivial⟩
      ⟨h1, sat_rshp_step stWNext_leShift stW_noM (authN0_succ b k).le ⟨h2, hsM.2⟩⟩ (by rfl)

local macro "shcr_eval " t:term : tactic =>
  `(tactic| (have h := $t; dsimp only [shcrBaseC]; generalize evalCompR _ _ _ _ _ _ = r at h ⊢; rcases r with _ | ⟨_, _, _ | _⟩ <;> exact h))

section StepDispatchWrap
attribute [local irreducible] shcrBaseArmC shcrSendKC shcrAcceptKB shcrGenSpkB tryPauseC
  syncShcrShadowRespC roBaseShadowArmC roRootBaseShadowArmC

private theorem shcr_step_raw_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : ShcrStTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) stW s) :
    let Fk := FK S b
    let Ppost : (Ty.prod (authCodec S).R ShcrStTy).denote → Prop := fun v =>
      (if (authGame S).kind t = 0 then SatW w 0 (authN0 b k) respOnOutW v.1
      else SatW w 0 (authN0 b k) respOffOutW v.1) ∧ SatW w 0 (authN0 b (k + 1)) stW v.2
    let Ppause : (Ty.prod (PB 1568) (.prod ShcrPauseTy ShcrStTy)).denote → Prop := fun u =>
      (authGame S).kind t = 0 ∧ u.1.length ≤ 116508 ∧
      SatW w 0 (authN0 b (k + 1)) pauseW u.2.1 ∧ SatW w 0 (authN0 b (k + 1)) stW u.2.2
    let cap := if (authGame S).kind t = 0 then shcrOnWorkCap Fk else shcrOffWorkCap Fk
    (DomOk w (shcrKindHandlePostC S Fk) (.cons s (.cons ((authCodec S).qenc t) .nil)) Ppost cap ∧
     compQFit pqPrimShortRawAns AuthPTagDomQ (shcrKindHandlePostC S Fk)
      (.cons s (.cons ((authCodec S).qenc t) .nil))) ∧
    (DomOk w (shcrKindHandlePreC S Fk) (.cons s (.cons ((authCodec S).qenc t) .nil))
      (Sum.elim Ppost Ppause) cap ∧
     compQFit pqPrimShortRawAns AuthPTagDomQ (shcrKindHandlePreC S Fk)
      (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  intro Fk Ppost Ppause cap
  have hn20 : n ≤ 2 ^ 20 := hs.2.2.1; have hN := authN0_ge32 b k
  have hCtx : RegimeCtx w 0 (authN0 b k) Fk :=
    auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hQFit := auth_q_fit hs hq
  have hF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil)) :=
    ⟨valFitsW_of_sat_rshp hCtx stW_fitsOk hS, hQFit, trivial⟩
  have hOn3 : (authGame S).kind t = 0 → ∃ i : Fin 3, SatW w 0 (authN0 b k) (authQueryOnShp3 S i) ((authCodec S).qenc t) :=
    fun hk0 => authQueryOnShp3_sat hs.2.2.2.1 hN hn20 t hk0 hq
  have hOffC : (authGame S).kind t = 1 → SatW w 0 (authN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) :=
    fun hk1 => authQueryOffShpC_sat hn20 t hk1 hq
  have hSm1 := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1] (by decide)
  have hSm2 := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1, o1] (by decide)
  have hSmK := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [cK, cK] (by decide)
  have hRo : ∀ {argTy : Ty pqAtomicSig}
      {armC : Expr pqAtomicOps (argTy :: ShcrStTy :: [authQueryAtomicTy]) authBaseShadowStTy →
        Expr pqAtomicOps (argTy :: ShcrStTy :: [authQueryAtomicTy]) argTy →
        Comp pqAtomicOps pqAuthPrimIface (argTy :: ShcrStTy :: [authQueryAtomicTy])
          (.prod authRespAtomicTy authBaseShadowStTy)}
      {bodyC : Comp pqAtomicOps pqAuthPrimIface [.prod authBaseShadowStTy argTy]
        (.prod authRespAtomicTy authBaseShadowStTy)}
      (hEq : armC (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 =
        .bind (.ret (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
          (compRename (renHead (Γ := argTy :: ShcrStTy :: [authQueryAtomicTy])) bodyC))
      (arg : argTy.denote) (q : authQueryAtomicTy.denote) (aShp : RShp argTy) (c0 c3 : ℕ),
      ValFitsW w sEnc argTy arg → ValFitsW w sEnc authQueryAtomicTy q → SatW w 0 (authN0 b k) aShp arg →
      checkWp2 respOffOutW baseShNextW c0 0 0 c3
        (evalCompR pqAuthPrimIface pqPrimHooksDom true [cK, cK] (.cons (baseShW, aShp) .nil) bodyC) = true →
      CapsOk Fk (compLoopCaps pqAuthPrimIface bodyC) [cK, cK] →
      compLitsLeB (2 ^ 32) bodyC = true →
      c0 + c3 * (2 * bits Fk.K_cap + 2) ≤ shcrOffWorkCap Fk →
      compQPred (fun _ => false) (.bind (armC (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))) = true →
      DomOk w (.bind (armC (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
        (.cons arg (.cons s (.cons q .nil)))
        (fun v => SatW w 0 (authN0 b k) respOffOutW v.1 ∧ SatW w 0 (authN0 b (k + 1)) stW v.2)
        (shcrOffWorkCap Fk) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ
        (.bind (armC (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
        (.cons arg (.cons s (.cons q .nil))) :=
    fun hEq arg q _ _ _ haF hqF haS hEv hCp hLt hCap hNoQ =>
      have hBody := cert_prim_dom2 hCtx (Nat.zero_le _) hEv hCp hSmK (compNatLitsOk_of_leB hN _ hLt)
        (.cons ((s.1.1, s.2), arg) .nil) ⟨⟨⟨hF.1.1.1, hF.1.2⟩, haF⟩, trivial⟩
        ⟨⟨⟨hS.1.1, hS.2⟩, haS⟩, trivial⟩ (cap := shcrOffWorkCap Fk) (by clear * - hCap; omega)
      ⟨compOkAt_post_mono
        (shcr_roAny_ok hEq stW_mono_step arg s q hBody ⟨haF, hF.1, hqF, trivial⟩ hS
          (fun _ _ hs hb => ⟨⟨hb.1, hs.1.2⟩, hb.2⟩))
        fun _ ⟨h1, h2⟩ => ⟨h1, sat_rshp_step stWNext_leShift stW_noM (authN0_succ b k).le h2⟩,
       compQFit_of_noQueriesB _ hNoQ _⟩
  dsimp only [shcrKindHandlePostC, shcrKindHandlePreC]
  refine dispatchAuthQ_prePost_domShort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t hF Ppost Ppause cap
    (fun u heq => by
      subst heq; obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_baseDomShort hs hk s _ hF hS .nat u.val NatB.ofN
        (fun st a => initPrin1KeyKB Fk st a) [o1] 8943625 (by decide) hQFit
        (by fin_cases fi <;> exact hq3) (by shcr_eval eval_initPrin_dom Fk)
        (Or.inl (by shcr_eval eval_initPrin_short Fk)) (capsOk_of_rawEq (by krfl)) hSm1
        (compNatLitsOk_of_leB hN _ (auth_lits_initPrin Fk)))
    (fun u heq => by
      subst heq; obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_baseDomShort hs hk s _ hF hS .nat u.val NatB.ofN
        (fun st a => corruptKB Fk st a) [o1, o1] 0 (by decide) hQFit
        (by fin_cases fi <;> exact hq3) (by shcr_eval eval_corrupt_dom Fk)
        (Or.inr (shcr_noQ_corrupt S Fk)) (capsOk_of_rawEq (by krfl)) hSm2
        (compNatLitsOk_of_leB hN _ (auth_lits_corrupt Fk)))
    (fun u j heq => by
      subst heq; obtain ⟨fi, hq3⟩ := hOn3 rfl
      dsimp only [Ppost, cap]; simp only [show (authGame S).kind (.genSPK u j) = 0 from rfl, ↓reduceIte]
      exact shcr_genSpk_dom_short hs hk s u j hF hQFit hS (by fin_cases fi <;> exact hq3))
    (fun u j o heq => by
      subst heq; obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_baseDomShort hs hk s _ hF hS (.prod .nat (.prod .nat .nat)) _
        (NatB.ofN, (NatB.ofN, NatB.ofN)) (fun st a => genOpkKB Fk st a) [o1] 8943625 (by decide)
        hQFit (by fin_cases fi <;> exact hq3) (by shcr_eval eval_genOpk_dom Fk)
        (Or.inl (by shcr_eval eval_genOpk_short Fk)) (capsOk_of_rawEq (by krfl)) hSm1
        (compNatLitsOk_of_leB hN _ (auth_lits_genOpk Fk)))
    (fun u i bu m0 m1 heq => by
      subst heq; obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_sendBoth_dom_short hs hk true s _ _ rfl hF hQFit hS (by fin_cases fi <;> exact sat_rshp_le (by krfl) hq3))
    (fun u i bu m0 m1 heq => by
      subst heq; obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_sendBoth_dom_short hs hk false s _ _ rfl hF hQFit hS (by fin_cases fi <;> exact sat_rshp_le (by krfl) hq3))
    (fun ki j o msg heq => by
      subst heq; obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_recvBoth_dom_short hs hk true s _ _ fi rfl hF hQFit hS (by fin_cases fi <;> exact hq3))
    (fun ki j l msg heq => by
      subst heq; obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_recvBoth_dom_short hs hk false s _ _ fi rfl hF hQFit hS (by fin_cases fi <;> exact hq3))
    (fun x heq => by
      subst heq; dsimp only [Ppost, cap]
      simp only [show (authGame S).kind (.roQuery x) = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
      exact hRo (roBaseShadowArmC_eq Fk.K_cap) x _ bMaxM 257600 7341000 hQFit hQFit (hOffC rfl)
        (eval_roBody_dom Fk.K_cap) (shcr_caps_roBodies Fk).1 (shcr_lits_roBody Fk.K_cap)
        (by unfold shcrOffWorkCap; clear * -; omega) (shcr_noQ_roArm Fk.K_cap))
    (fun rk dh heq => by
      subst heq; dsimp only [Ppost, cap]
      simp only [show (authGame S).kind (.roRootQuery rk dh) = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
      exact hRo (roRootBaseShadowArmC_eq Fk.K_cap) (rk, dh) _ (bMaxM, bMaxM) 509500 14934000 hQFit
        hQFit (hOffC rfl) (eval_roRootBody_dom Fk.K_cap) (shcr_caps_roBodies Fk).2
        (shcr_lits_roRootBody Fk.K_cap) (by unfold shcrOffWorkCap; clear * -; omega)
        (shcr_noQ_roRootArm Fk.K_cap))
    (fun heq => by
      subst heq; dsimp only [Ppost, cap]
      simp only [show (authGame S).kind .revealDhSecrets = 0 from rfl, ↓reduceIte]
      have hR : SatW w 0 (authN0 b k) respOnOutW (Sum.inl ()) ∧
          SatW w 0 (authN0 b (k + 1)) stW s :=
        ⟨trivial, sat_rshp_mono_noM stW_noM (authN0_mono_succ b k) hS⟩
      exact ⟨⟨compOkAt_ret (e := .pair (.inl .unit) .v1)
          (ρ := .cons (t := (.unit : Ty pqAtomicSig)) () (.cons s (.cons ((authCodec S).qenc .revealDhSecrets) .nil)))
          ⟨trivial, trivial⟩ hR (Nat.zero_le _), trivial⟩,
        ⟨compOkAt_ret (e := .inl (.pair (.inl .unit) .v1))
          (ρ := .cons (t := (.unit : Ty pqAtomicSig)) () (.cons s (.cons ((authCodec S).qenc .revealDhSecrets) .nil)))
          ⟨trivial, trivial⟩ hR (Nat.zero_le _), trivial⟩⟩)
    (fun sk heq => by
      subst heq; obtain ⟨fi, hq3⟩ := hOn3 rfl
      exact shcr_baseDomShort hs hk s _ hF hS (B 32) sk bMaxM
        (fun st a => registerKB st a) [] 75658426 (by decide) hQFit (by fin_cases fi <;> exact hq3)
        (by shcr_eval eval_register_dom) (Or.inl (by shcr_eval eval_register_short))
        (capsOk_of_rawEq (by krfl)) trivial (compNatLitsOk_of_leB hN _ auth_lits_register))

private theorem shcr_step_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : ShcrStTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) stW s) :
    let hw0 := hw0OfSide hs; let J := kiPrJ w hw0; let Rd := canonAuShcrR2 S b w hw0
    let Ans := pqPrimReSampAns w hw0; let ρ := Env.cons s (.cons ((authCodec S).qenc t) .nil)
    let Ppost : (Ty.prod (authCodec S).R ShcrStTy).denote → Prop := fun v =>
      (if (authGame S).kind t = 0 then SatW w 0 (authN0 b k) respOnOutW v.1
        else SatW w 0 (authN0 b k) respOffOutW v.1) ∧ SatW w 0 (authN0 b (k + 1)) stW v.2
    let Ppause : (Ty.prod (PB 1568) (.prod ShcrPauseTy ShcrStTy)).denote → Prop := fun u =>
      (authGame S).kind t = 0 ∧ u.1.length ≤ 116508 ∧
      SatW w 0 (authN0 b (k + 1)) pauseW u.2.1 ∧ SatW w 0 (authN0 b (k + 1)) stW u.2.2
    let cap := if (authGame S).kind t = 0 then shcrOnWorkCap (FK S b) else shcrOffWorkCap (FK S b)
    (compFitsW w sEnc Ans Rd.handlePost ρ ∧
      (∀ v ∈ gsupp J Ans (wireEval Rd.handlePost ρ), Ppost v) ∧
      compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd.handlePost ρ ∧
      compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd.handlePost ρ ∧
      exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd.handlePost ρ ≤ cap) ∧
    (compFitsW w sEnc Ans Rd.handlePre ρ ∧
      (∀ v ∈ gsupp J Ans (wireEval Rd.handlePre ρ), Sum.elim Ppost Ppause v) ∧
      compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd.handlePre ρ ∧
      compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd.handlePre ρ ∧
      exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd.handlePre ρ ≤ cap) := by
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil)) :=
    ⟨valFitsW_of_sat_rshp hCtx stW_fitsOk hS, auth_q_fit hs hq, trivial⟩
  obtain ⟨hPost, hPre⟩ := shcr_step_raw_dom_short hs hk s t hq hS
  exact ⟨prim_reSamp_dom_short hs _ _ (shcr_inRange_post S _) (shcr_ops_all S b).handlePost hF hPost.1 hPost.2,
    prim_reSamp_dom_short hs _ _ (shcr_inRange_pre S _) (shcr_ops_all S b).handlePre hF hPre.1 hPre.2⟩

private theorem canonAuShcrR2_handlePost_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).handlePost =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (shcrKindHandlePostC S (FK S b))) := rfl

private theorem canonAuShcrR2_handlePre_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).handlePre =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (shcrKindHandlePreC S (FK S b))) := rfl

section IrredStepHon
attribute [local irreducible] wireEval gsupp

private theorem shcr_step_honest {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : ShcrStTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) stH s) :
    let hw0 := hw0OfSide hs
    let Ppost : (Ty.prod (authCodec S).R ShcrStTy).denote → Prop := fun u =>
      RespFitR t (authRdec (projVal authRT u.1)) ∧ SatW w 0 (authN0 b (k + 1)) stH u.2
    let Ppause : (Ty.prod (PB 1568) (.prod ShcrPauseTy ShcrStTy)).denote → Prop := fun u =>
      ∃ M ≤ 116508,
        ((∃ u₀ i bu m0 m1, t = .sendOPK u₀ i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
         (∃ u₀ i bu m0 m1, t = .sendNoOPK u₀ i bu m0 m1 ∧ m0.length = M ∧ m1.length = M)) ∧
        SatW w M (authN0 b (k + 1)) pauseH u.2.1 ∧ SatW w 0 (authN0 b (k + 1)) stH u.2.2
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
      (wireEval (canonAuShcrR2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))), Ppost v) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
      (wireEval (canonAuShcrR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
      Sum.elim Ppost Ppause v) := by
  intro hw0 Ppost Ppause
  rw [canonAuShcrR2_handlePost_eq, canonAuShcrR2_handlePre_eq]
  have hn20 : n ≤ 2 ^ 20 := hs.2.2.1; have hN := authN0_ge32 b k; let Fk := FK S b
  have hCtx0 : RegimeCtx w 0 (authN0 b k) Fk :=
    auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hQFit := auth_q_fit hs hq
  have hF : EnvFitsW w sEnc (.cons (t := ShcrStTy) s (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil)) :=
    ⟨valFitsW_of_sat_rshp hCtx0 stH_fitsOk hS, hQFit, trivial⟩
  have hBase : (match t with | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => False | _ => True) →
      SatW w 0 (authN0 b k) (authQueryBaseShpH S) ((authCodec S).qenc t) := fun h =>
    authQueryBaseShpH_sat hs.2.2.2.1 hN hn20 t
      ⟨by rintro _ _ _ _ _ rfl; exact h, by rintro _ _ _ _ _ rfl; exact h⟩
      ⟨by rintro _ _ _ _ rfl; exact h, by rintro _ _ _ _ rfl; exact h⟩ hq
  have hBaseArm : ∀ (arg : Ty pqSig) (x : (embedTy arg).denote) (argShp : RShp (embedTy arg))
      (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS) (ts : List FuelTag),
      ValFitsW w sEnc (embedTy arg) x → SatW w 0 (authN0 b k) argShp x →
      checkHon2 (t1 := authRespAtomicTy) (respBaseOutH S) (authStShpH nNext)
        (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts (.cons (authStShpH n0N, argShp) .nil)
          (shcrBaseC step)) = true →
      CapsOk Fk (compLoopCaps pqAuthPrimIface (shcrBaseC step)) ts →
      TagsSmall (authN0 b k) ts →
      CompNatLitsOk pqAuthPrimIface (authN0 b k) (AuthAtomicSmpOk (authN0 b k)) (shcrBaseC step) →
      ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
        (wireEval (shcrBaseArmC (S := S) step) (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))),
        Ppost v := fun arg x argShp step ts hxF hxS hCert hCaps hSm hLits => by
    have hsM := sat_rshp_le stH_mono_step hS
    obtain ⟨_, hC⟩ := cert_prim_hon2 hCtx0 hCert hCaps hSm hLits (.cons (s.1.1, x) .nil)
      ⟨⟨hF.1.1.1, hxF⟩, trivial⟩ ⟨⟨hS.1.1, hxS⟩, trivial⟩
    exact (shcr_baseArm_ok step x s (.cons ((authCodec S).qenc t) .nil) ⟨hxF, hF⟩
      (compOkAt_post_mono hC fun _ ⟨h1, h2⟩ =>
        ⟨respBaseOutH_to_respFitR h1, sat_rshp_step stHNext_leShift stH_noM (authN0_succ b k).le ⟨⟨h2, hsM.1.2⟩, hsM.2⟩⟩)).2.1
  have hSendBoth : ∀ (opk : Bool) (u₀ : Fin S.N_id) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
      (x : authSendQAtomicTy.denote),
      ((∃ i, t = .sendOPK u₀ i bu m0 m1 ∧ x = (u₀.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))) ∨
       (∃ i, t = .sendNoOPK u₀ i bu m0 m1 ∧ x = (u₀.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))))) →
      ValFitsW w sEnc authSendQAtomicTy x →
      (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
        (wireEval (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
            shcrSendKC S Fk.K_on Fk.K_ro opk st a) (.pair (.fst .v1) .v0))
          (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2)))
          (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), Ppost v) ∧
      (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
        (wireEval (.bind (liftAuthPrim1 (tryPauseWrap S Fk.K_on opk) (.pair (.fst .v1) .v0))
          (.caseOpt .v0
            (.bind (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun a =>
                shcrSendKC S Fk.K_on Fk.K_ro opk st a) (.pair (.fst .v2) .v1))
              (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
            (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
          (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))), Sum.elim Ppost Ppause v) := fun opk u₀ bu m0 m1 x hEq hxF => by
    let ρ0 : Env [authSendQAtomicTy, ShcrStTy, (authCodec S).Q] :=
      .cons x (.cons s (.cons ((authCodec S).qenc t) .nil))
    by_cases hml : m0.length = m1.length
    · have hM116 : m0.length ≤ 116508 := by
        obtain ⟨fi, hq3⟩ := authQueryOnShp3_sat (w := w) (M := 0) (idx := 0) hs.2.2.2.1 hN hn20 t
          (by rcases hEq with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl) hq
        rcases hEq with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
          (fin_cases fi <;>
            (have h0 := hq3.2.2.2.1.1; dsimp only [RShp.toAbsVal, BaseShp.toAbsVal,
              LinB.eval, LinB.const, pbDom, pqLevPred, bMaxM, bC] at h0; clear * - h0; omega))
      have hM : m0.length ≤ 2 ^ 17 := by omega
      have hCtxM : RegimeCtx w m0.length (authN0 b k) Fk := auth_ctx hs hM (hk.trans (Nat.le_succ _))
      have hSM := sat_rshp_mono_noM (M2 := m0.length) stH_noM le_rfl hS
      have hTag : (∃ u₁ i bu' m0' m1', t = .sendOPK u₁ i bu' m0' m1' ∧ m0'.length = m0.length ∧ m1'.length = m0.length) ∨
          (∃ u₁ i bu' m0' m1', t = .sendNoOPK u₁ i bu' m0' m1' ∧ m0'.length = m0.length ∧ m1'.length = m0.length) := by
        rcases hEq with ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩
        · exact Or.inl ⟨u₀, i, bu, m0, m1, rfl, rfl, hml.symm⟩
        · exact Or.inr ⟨u₀, i, bu, m0, m1, rfl, rfl, hml.symm⟩
      have hxS : SatW w m0.length (authN0 b k) sendShH x := by
        have h1 := authQuerySendShpH_sat (w := w) (idx := 0) (M := m0.length) hs.2.2.2.1 hN hn20 t
          (by rcases hTag with ⟨a, b', c, d, e, rfl, h1, h2⟩ | ⟨a, b', c, d, e, rfl, h1, h2⟩
              · exact Or.inl ⟨a, b', c, d, e, rfl, h1.le, h2.le⟩
              · exact Or.inr ⟨a, b', c, d, e, rfl, h1.le, h2.le⟩) hq
        rcases hEq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact h1
      obtain ⟨_, hPostArm⟩ := shcr_sendArm_hon hs hk hM opk ρ0 ⟨hxF, hF⟩ s x t hTag (.fst .v1) .v0 (.snd .v2)
        rfl rfl (fun _ => rfl) trivial trivial (fun _ => trivial) rfl rfl (fun _ => rfl) hS hxS
      obtain ⟨_, hPauseH⟩ := cert_prim_hon1 hCtxM (eval_shcrTryPauseWrap_hon S Fk opk)
        (shcr_caps_tryPause S Fk opk) (tagsSmall_of_smallB (by omega) _ (by decide))
        (compNatLitsOk_of_leB hN _ (shcr_lits_tryPause S Fk opk)) (.cons (s.1, x) .nil)
        ⟨⟨hF.1.1, hxF⟩, trivial⟩ ⟨⟨hSM.1, hxS⟩, trivial⟩
      unfold tryPauseWrapC at hPauseH
      refine ⟨hPostArm.2.1, gsupp_wireEval_bind_elim fun p hp => ?_⟩
      have hpS := (liftP1_ok hPauseH (.pair (.fst .v1) .v0) ρ0 rfl ⟨hxF, hF⟩ ⟨trivial, trivial⟩ rfl).2.1 p hp
      cases p with
      | none =>
          rw [wireEval_caseOpt_v0_none]
          obtain ⟨_, hSnd⟩ := shcr_sendArm_hon hs hk hM opk
            (.cons (t := embedTy (.opt (.prod (B 1568) pauseTy))) none ρ0) ⟨trivial, hxF, hF⟩ s x t hTag
            (.fst .v2) .v1 (.snd .v3) rfl rfl (fun _ => rfl) trivial trivial (fun _ => trivial)
            rfl rfl (fun _ => rfl) hS hxS
          exact gsupp_bind_ret_inl hSnd.2.1
      | some dp =>
          rw [wireEval_caseOpt_v0_some]; intro v hv; cases mem_gsupp_wireEval_ret hv
          exact ⟨m0.length, hM116, hTag,
            AbsVal.sat_mono pqBaseAbs w _ _ _ dp.2 (RShp.toAbsVal_mono_N0 (authN0_mono_succ b k) _ pauseH) hpS.2,
            sat_rshp_mono_noM stH_noM (authN0_mono_succ b k) hS⟩
    · have hne : x.2.2.2.1.length ≠ x.2.2.2.2.length := by
        rcases hEq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hml
      refine ⟨shcr_sendArm_neq_hon hs hk opk ρ0 ⟨hxF, hF⟩ s x t hne (.fst .v1) .v0 (.snd .v2)
        rfl rfl (fun _ => rfl) (fun _ => trivial) (fun _ => rfl) hS, gsupp_wireEval_bind_elim fun p hp => ?_⟩
      have hp0 : p ∈ gsupp pqAuthPrimIface HonestPrimAnsR
          (wireEval (rawPrimLift1 (tryPauseWrap S Fk.K_on opk)) (.cons (s.1, x) .nil)) :=
        mem_gsupp_liftAuthPrim1 hp
      rw [tryPauseWrap_neq_none s.1 x hne p hp0, wireEval_caseOpt_v0_none]
      exact gsupp_bind_ret_inl (shcr_sendArm_neq_hon hs hk opk
        (.cons (t := embedTy (.opt (.prod (B 1568) pauseTy))) none ρ0)
        ⟨trivial, hxF, hF⟩ s x t hne (.fst .v2) .v1 (.snd .v3)
        rfl rfl (fun _ => rfl) (fun _ => trivial) (fun _ => rfl) hS)
  have hSm1 := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1] (by decide)
  have hSm2 := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1, o1] (by decide)
  have hSm6 := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [o1, o1, o1, o1, o1, o1] (by decide)
  have hSmK := tagsSmall_of_smallB (by omega : 4 ≤ authN0 b k) [cK, cK] (by decide)
  have hRoH : ∀ {argTy : Ty pqAtomicSig}
      {armC : Expr pqAtomicOps (argTy :: ShcrStTy :: [authQueryAtomicTy]) authBaseShadowStTy →
        Expr pqAtomicOps (argTy :: ShcrStTy :: [authQueryAtomicTy]) argTy →
        Comp pqAtomicOps pqAuthPrimIface (argTy :: ShcrStTy :: [authQueryAtomicTy])
          (.prod authRespAtomicTy authBaseShadowStTy)}
      {bodyC : Comp pqAtomicOps pqAuthPrimIface [.prod authBaseShadowStTy argTy]
        (.prod authRespAtomicTy authBaseShadowStTy)}
      (hEq : armC (.pair (.fst (.fst .v1)) (.snd .v1)) .v0 =
        .bind (.ret (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
          (compRename (renHead (Γ := argTy :: ShcrStTy :: [authQueryAtomicTy])) bodyC))
      (arg : argTy.denote) (t' : AuthQuery S) (aShp : RShp argTy),
      ValFitsW w sEnc argTy arg → ValFitsW w sEnc authQueryAtomicTy ((authCodec S).qenc t') →
      SatW w 0 (authN0 b k) aShp arg →
      checkHon2 (t1 := authRespAtomicTy) (respBaseOutH S) baseShNextH
        (evalCompR pqAuthPrimIface pqPrimHooksHonest true [cK, cK] (.cons (baseShH, aShp) .nil) bodyC) = true →
      CapsOk Fk (compLoopCaps pqAuthPrimIface bodyC) [cK, cK] →
      compLitsLeB (2 ^ 32) bodyC = true →
      ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
        (wireEval (.bind (armC (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
          (.cons arg (.cons s (.cons ((authCodec S).qenc t') .nil)))),
        RespFitR t' (authRdec (projVal authRT v.1)) ∧ SatW w 0 (authN0 b (k + 1)) stH v.2 :=
    fun hEq arg t' _ haF hqF haS hEv hCp hLt => by
      obtain ⟨_, hBody⟩ := cert_prim_hon2 hCtx0 hEv hCp hSmK (compNatLitsOk_of_leB hN _ hLt)
        (.cons ((s.1.1, s.2), arg) .nil) ⟨⟨⟨hF.1.1.1, hF.1.2⟩, haF⟩, trivial⟩
        ⟨⟨⟨hS.1.1, hS.2⟩, haS⟩, trivial⟩
      exact (compOkAt_post_mono
        (shcr_roAny_ok hEq stH_mono_step arg s ((authCodec S).qenc t') hBody
          ⟨haF, hF.1, hqF, trivial⟩ hS (fun _ _ hs hb => ⟨⟨hb.1, hs.1.2⟩, hb.2⟩))
        fun _ ⟨h1, h2⟩ =>
          ⟨respBaseOutH_to_respFitR h1, sat_rshp_step stHNext_leShift stH_noM (authN0_succ b k).le h2⟩).2.1
  have hRaw : (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (shcrKindHandlePostC S Fk) (.cons s (.cons ((authCodec S).qenc t) .nil))), Ppost v) ∧
      (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (shcrKindHandlePreC S Fk) (.cons s (.cons ((authCodec S).qenc t) .nil))), Sum.elim Ppost Ppause v) := by
    dsimp only [shcrKindHandlePostC, shcrKindHandlePreC]
    refine gsupp_dispatchAuthQ_prePost _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t Ppost Ppause
      (fun u heq => by
        subst heq
        exact hBaseArm .nat u.val NatB.ofN (fun st a => initPrin1KeyKB Fk st a) [o1] hQFit
          (hBase trivial) (by shcr_eval eval_initPrin_hon Fk S) (capsOk_of_rawEq (by krfl))
          hSm1 (compNatLitsOk_of_leB hN _ (auth_lits_initPrin Fk)))
      (fun u heq => by
        subst heq
        exact hBaseArm .nat u.val NatB.ofN (fun st a => corruptKB Fk st a) [o1, o1] hQFit
          (hBase trivial) (by shcr_eval eval_corrupt_hon Fk S) (capsOk_of_rawEq (by krfl))
          hSm2 (compNatLitsOk_of_leB hN _ (auth_lits_corrupt Fk)))
      (fun u j heq => by
        subst heq
        have hsM := sat_rshp_le stH_mono_step hS
        obtain ⟨_, hC⟩ := cert_prim_hon2 hCtx0 (eval_shcrGenSpk_hon S Fk)
          (shcr_caps_genSpk S Fk) hSm6 (compNatLitsOk_of_leB hN _ (shcr_lits_genSpk S Fk))
          (.cons (s.1, (u.val, j.val)) .nil) ⟨⟨hF.1.1, hQFit⟩, trivial⟩ ⟨⟨hS.1, hBase trivial⟩, trivial⟩
        unfold shcrGenSpkCoreC at hC
        let ρg : Env [.prod .nat .nat, ShcrStTy, (authCodec S).Q] :=
          .cons (u.val, j.val) (.cons s (.cons ((authCodec S).qenc (.genSPK u j)) .nil))
        suffices ∃ cap, CompOkAt pqAuthPrimIface w HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w)
            (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x =>
                shcrGenSpkB S Fk.K_on st x) (.pair (.fst .v1) .v0))
              (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))) ρg Ppost cap from this.choose_spec.2.1
        exact ⟨_, compOkAt_bind (ρ := ρg) ⟨hQFit, hF⟩ (liftP1_ok hC (.pair (.fst .v1) .v0) ρg rfl ⟨hQFit, hF⟩
            ⟨trivial, trivial⟩ rfl)
          fun _ _ ⟨h1, h2⟩ => compOkAt_ret (e := .pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))
            ⟨trivial, trivial, trivial⟩
            ⟨respBaseOutH_to_respFitR h1,
             sat_rshp_step stHNext_leShift stH_noM (authN0_succ b k).le ⟨h2, hsM.2⟩⟩ (by rfl)⟩)
      (fun u j o heq => by
        subst heq
        exact hBaseArm (.prod .nat (.prod .nat .nat)) _ (NatB.ofN, (NatB.ofN, NatB.ofN))
          (fun st a => genOpkKB Fk st a) [o1] hQFit (hBase trivial)
          (by shcr_eval eval_genOpk_hon Fk S) (capsOk_of_rawEq (by krfl)) hSm1
          (compNatLitsOk_of_leB hN _ (auth_lits_genOpk Fk)))
      (fun u i bu m0 m1 heq => by subst heq; exact hSendBoth true u bu m0 m1 _ (Or.inl ⟨i, rfl, rfl⟩) hQFit)
      (fun u i bu m0 m1 heq => by subst heq; exact hSendBoth false u bu m0 m1 _ (Or.inr ⟨i, rfl, rfl⟩) hQFit)
      (fun ki j o msg heq => by subst heq; exact shcr_recvArm_hon hs hk true s _ hq hF hS ki j _ msg (Or.inl ⟨o, rfl, rfl⟩) hQFit)
      (fun ki j l msg heq => by subst heq; exact shcr_recvArm_hon hs hk false s _ hq hF hS ki j _ msg (Or.inr ⟨l, rfl, rfl⟩) hQFit)
      (fun x heq => by
        subst heq
        exact hRoH (roBaseShadowArmC_eq Fk.K_cap) x (.roQuery x) bMaxM hQFit hQFit (hBase trivial)
          (eval_roBody_hon Fk.K_cap S) (shcr_caps_roBodies Fk).1 (shcr_lits_roBody Fk.K_cap))
      (fun rk dh heq => by
        subst heq
        exact hRoH (roRootBaseShadowArmC_eq Fk.K_cap) (rk, dh) (.roRootQuery rk dh) (bMaxM, bMaxM)
          hQFit hQFit (hBase trivial) (eval_roRootBody_hon Fk.K_cap S) (shcr_caps_roBodies Fk).2
          (shcr_lits_roRootBody Fk.K_cap))
      (fun heq => by
        subst heq
        exact ⟨gsupp_wireEval_ret_imp ⟨trivial, sat_rshp_mono_noM stH_noM (authN0_mono_succ b k) hS⟩,
          gsupp_wireEval_ret_imp ⟨trivial, sat_rshp_mono_noM stH_noM (authN0_mono_succ b k) hS⟩⟩)
      (fun sk heq => by
        subst heq
        exact hBaseArm (B 32) sk bMaxM (fun st a => registerKB st a) [] hQFit (hBase trivial)
          (by shcr_eval eval_register_hon S) (capsOk_of_rawEq (by krfl)) trivial
          (compNatLitsOk_of_leB hN _ auth_lits_register))
  exact ⟨gsupp_canonAuthPrimC_reSamp_honest hw0 _ (shcr_inRange_post S Fk) hRaw.1,
    gsupp_canonAuthPrimC_reSamp_honest hw0 _ (shcr_inRange_pre S Fk) hRaw.2⟩

end IrredStepHon

end StepDispatchWrap

/-! ## §4. Query Counts, Per-Kind `costAtS`/`stepFuel`, & Heap Schedule -/

private theorem liftAuthPrim1_queries_le_unit {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftAuthPrim1 c e).queries (fun _ => 1) (fun _ => 0) ≤ c.queries (fun _ => 1) (fun _ => 0) := by
  have hm := mapComp_queries_le tlAuthPrim (fun _ => 1) (fun _ => 0) authPrimIfacePrimQueryWeight tlAuthPrim_primW c
  unfold liftAuthPrim1; simp only [Comp.queries, Nat.zero_add]; rw [compRename_queries]; exact hm

private theorem syncShcrShadowRespC_queries_zero (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncShcrShadowRespC cap scsE roBothE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  unfold syncShcrShadowRespC; simp only [Comp.queries, syncRoBothC_queries_zero, Nat.add_zero]

private theorem shcrBaseArmC_queries_le (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS) {Γ : List (Ty pqAtomicSig)} {Q : ℕ}
    (hq : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (st : Var Γ₁ authStateTy) (x : Var Γ₂ arg), (step (Δ := Δ) st x).queries (fun _ => 1) (fun _ => 0) ≤ Q) :
    (shcrBaseArmC S step (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) ≤ Q := by
  have hl := liftAuthPrim1_queries_le_unit
    (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x => step st x)
    (.pair (.fst (.fst .v1)) .v0 : Expr pqAtomicOps (embedTy arg :: ShcrStTy :: Γ) _)
  have h0 := hq (st := .vz) (x := .vz) (Γ₁ := [authStateTy, .prod authStateTy arg])
    (Γ₂ := [arg, authStateTy, .prod authStateTy arg]) (Δ := [arg, authStateTy, .prod authStateTy arg])
  unfold shcrBaseArmC; simp only [letV, _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.add_zero, Nat.zero_add] at hl ⊢
  exact hl.trans h0

private theorem shcr_handle_queries_unit_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    (shcrKindHandlePreC S F).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min (authKindCounts b 0) S.N_dh ∧
    (shcrKindHandlePostC S F).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min (authKindCounts b 0) S.N_dh := by
  intro F
  have hKon : F.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  rw [← hKon]
  have hLift : ∀ {a r : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
      (c : Comp pqxdhOps pqPrimIface [a] r) (e : Expr pqAtomicOps Γ (embedTy a)) {Q},
      c.queries (fun _ => 1) (fun _ => 0) ≤ Q →
      (liftAuthPrim1 c e).queries (fun _ => 1) (fun _ => 0) ≤ Q :=
    fun {_ _ _} c e {_} hq => (liftAuthPrim1_queries_le_unit c e).trans hq
  have hSndPost : ∀ opk : Bool,
      (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s =>
          letV (.snd (.var (.succ .zero))) fun x => shcrSendKC S F.K_on F.K_ro opk s x)
          (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2)) :
        Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, ShcrStTy, (authCodec S).Q] _).queries
        (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh := fun opk => by
    have hq := hLift (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
        shcrSendKC S F.K_on F.K_ro opk s x)
      (.pair (.fst .v1) .v0 : Expr pqAtomicOps [authSendQAtomicTy, ShcrStTy, (authCodec S).Q] _)
      (by simp only [letV, _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.zero_add]
          exact shcrSendKC_queries_prim_le S F.K_on F.K_ro opk
            (.vz : Var [shcrStTy, .prod shcrStTy sendQTy] _) (.vz : Var [sendQTy, shcrStTy, _] _))
    change _ + _ ≤ _; rw [syncShcrShadowRespC_queries_zero, Nat.add_zero]; exact hq.trans (by omega)
  have hSndPre : ∀ opk : Bool,
      (Comp.bind (liftAuthPrim1 (tryPauseWrap S F.K_on opk) (.pair (.fst .v1) .v0))
        (.caseOpt .v0 (.bind (.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s =>
            letV (.snd (.var (.succ .zero))) fun x => shcrSendKC S F.K_on F.K_ro opk s x)
            (.pair (.fst .v2) .v1))
          (syncShcrShadowRespC F.K_cap .v0 (.snd .v3))) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3))))) :
        Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, ShcrStTy, (authCodec S).Q] _).queries
        (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh := fun opk => by
    have h1 := hLift (tryPauseWrap S F.K_on opk)
      (.pair (.fst .v1) .v0 : Expr pqAtomicOps [authSendQAtomicTy, ShcrStTy, (authCodec S).Q] _)
      (by simp only [tryPauseWrap, Comp.queries, letV, bindV, _root_.ReductionDsl.Comp.letC,
            Nat.add_zero, Nat.zero_add]
          exact (tryPauseC_queries S F.K_on opk (.vz : Var [shcrStTy, _] _)
            (.vz : Var [sendQTy, shcrStTy, _] _)).le)
    have h2 := hLift (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
        shcrSendKC S F.K_on F.K_ro opk s x)
      (.pair (.fst .v2) .v1 :
        Expr pqAtomicOps [embedTy (.opt (.prod (B 1568) pauseTy)), authSendQAtomicTy, ShcrStTy, (authCodec S).Q] _)
      (by simp only [letV, _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.zero_add]
          exact shcrSendKC_queries_prim_le S F.K_on F.K_ro opk (.vz : Var [shcrStTy, _] _)
            (.vz : Var [sendQTy, shcrStTy, _] _))
    change _ + max ((_ + _) + 0) 0 ≤ _
    rw [syncShcrShadowRespC_queries_zero, Nat.add_zero, Nat.max_eq_left (Nat.zero_le _)]
    omega
  have hRecv : ∀ opk : Bool,
      (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s =>
          letV (.snd (.var (.succ .zero))) fun x => shcrAcceptKB S F.K_on F.K_ro opk s x)
          (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2)) :
        Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, ShcrStTy, (authCodec S).Q] _).queries
        (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh := fun opk => by
    have hq := hLift (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
        shcrAcceptKB S F.K_on F.K_ro opk s x)
      (.pair (.fst .v1) .v0 : Expr pqAtomicOps [authRecvQAtomicTy, ShcrStTy, (authCodec S).Q] _)
      (by simp only [letV, _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.zero_add]
          exact shcrAcceptKB_queries_prim_le S F.K_on F.K_ro opk
            (.vz : Var [shcrStTy, _] _) (.vz : Var [recvQTy, shcrStTy, _] _))
    change _ + _ ≤ _; rw [syncShcrShadowRespC_queries_zero, Nat.add_zero]; exact hq.trans (by omega)
  have hInit' : (shcrBaseArmC (S := S) (Γ := [(authCodec S).Q]) (fun st u => initPrin1KeyKB F st u)).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh :=
    (shcrBaseArmC_queries_le S (Γ := [(authCodec S).Q]) _ (initPrin1KeyKB_queries_prim_le F)).trans (by omega)
  have hCorr : (shcrBaseArmC (S := S) (Γ := [(authCodec S).Q]) (fun st u => corruptKB F st u)).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh :=
    (shcrBaseArmC_queries_le S _ (fun st u => (corruptKB_queries_prim_le F st u).le)).trans (Nat.zero_le _)
  have hGenSpk : (Comp.bind (liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
        shcrGenSpkB S F.K_on s x) (.pair (.fst .v1) .v0))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) :
      Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, ShcrStTy, (authCodec S).Q] _).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh := by
    have hq := hLift (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x => shcrGenSpkB S F.K_on s x)
      (.pair (.fst .v1) .v0 : Expr pqAtomicOps [.prod .nat .nat, ShcrStTy, (authCodec S).Q] _)
      (by simp only [letV, _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.zero_add]
          exact (shcrGenSpkB_queries S F.K_on (.vz : Var [shcrStTy, _] _) (.vz : Var [.prod .nat .nat, shcrStTy, _] _)).le)
    change _ + 0 ≤ _; rw [Nat.add_zero]; exact hq.trans (by omega)
  have hOpk : (shcrBaseArmC (S := S) (Γ := [(authCodec S).Q]) (fun st x => genOpkKB F st x)).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh :=
    (shcrBaseArmC_queries_le S _ (genOpkKB_queries_prim_le F)).trans (by omega)
  have hRo : (Comp.bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
      Comp pqAtomicOps pqAuthPrimIface [PB 192, ShcrStTy, (authCodec S).Q] _).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh := by
    change _ + 0 ≤ _; rw [Nat.add_zero]; exact (roBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _).trans_le (Nat.zero_le _)
  have hRoR : (Comp.bind (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))) :
      Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), ShcrStTy, (authCodec S).Q] _).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh := by
    change _ + 0 ≤ _; rw [Nat.add_zero]; exact (roRootBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap _ _).trans_le (Nat.zero_le _)
  have hReg : (shcrBaseArmC (S := S) (Γ := [(authCodec S).Q]) (fun st sk => registerKB st sk)).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh :=
    (shcrBaseArmC_queries_le S _ registerKB_queries_prim_le).trans (by omega)
  have hWrap : ∀ {Γ t u} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (e : Expr pqAtomicOps (t :: Γ) u),
      c.queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh →
      (Comp.bind c (.ret e)).queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min F.K_on S.N_dh :=
    fun c _ h => by change c.queries _ _ + 0 ≤ _; rw [Nat.add_zero]; exact h
  refine ⟨?_, ?_⟩
  · dsimp only [shcrKindHandlePreC]
    exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 1) (fun _ => 0)
      (hWrap _ _ hInit') (hWrap _ _ hCorr) (hWrap _ _ hGenSpk) (hWrap _ _ hOpk)
      (hSndPre true) (hSndPre false) (hWrap _ _ (hRecv true)) (hWrap _ _ (hRecv false))
      (hWrap _ _ hRo) (hWrap _ _ hRoR) (by change 0 + 0 ≤ _; exact Nat.zero_le _) (hWrap _ _ hReg)
  · dsimp only [shcrKindHandlePostC]
    exact dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 1) (fun _ => 0)
      hInit' hCorr hGenSpk hOpk (hSndPost true) (hSndPost false) (hRecv true) (hRecv false)
      hRo hRoR (Nat.zero_le _) hReg

private theorem queries_nonCanon_le_mul {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    c.queries nonCanonOverhead (fun _ => 0) ≤ 262144 * c.queries (fun _ => 1) (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ => simp [Comp.queries]
  | query g _ => dsimp only [Comp.queries, nonCanonOverhead]; split_ifs <;> omega
  | bind _ _ ih1 ih2 => simp only [Comp.queries, Nat.mul_add]; exact Nat.add_le_add ih1 ih2
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [Comp.queries]
      exact max_le (ih1.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
        (ih2.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
  | iter k _ _ ih | findM k _ _ ih | anyM k _ _ ih | mapM k _ _ ih
  | consumeFirstM k _ _ _ ih | foldM k _ _ _ ih =>
      simp only [Comp.queries]
      calc k * _ ≤ k * (262144 * _) := Nat.mul_le_mul_left k ih
        _ = 262144 * (k * _) := by ring

private def auShcrKind0TB (S : Setup) (b : QueryBudget) (n hCost : ℕ) : ℕ :=
  min (35 * hCost + (canonAuthHeadlineFuels S b n).shcrXP)
    (10850 * (canonAuthSplitNums S b).shcr.cOn + 4000000000 * (authKindCounts b 0 + 1))

private def auShcrKind1TB (S : Setup) (b : QueryBudget) (n hCost : ℕ) : ℕ :=
  min (35 * hCost + (canonAuthHeadlineFuels S b n).shcrXP)
    (10850 * (canonAuthSplitNums S b).shcr.cOff + 400000000)

private def auShcrKind1TS : ℕ := 100000

private theorem shcr_step_cost_work_le_gen {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {outTy : Ty pqAtomicSig}
    (raw : Comp pqAtomicOps pqAuthPrimIface [ShcrStTy, (authCodec S).Q] outTy)
    (s : ShcrStTy.denote) (t : AuthQuery S) (kk : Fin 2) (hk : (authGame S).kind t = kk.val)
    (h1 : kk = 0 → 1 ≤ authKindCounts b 0) (hMax : QueriesIn (CanonCompInst.AuthPTagMax 32768) raw)
    (hQ : raw.queries (fun _ => 1) (fun _ => 0) ≤ 40 + 20 * min (authKindCounts b 0) S.N_dh)
    (hOn : authQueryKind t = 0 →
      costAtS raw (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ (shcrAuth1KeyKindProgH_splitCert S b).cOn)
    (hOff : authQueryKind t = 1 →
      costAtS raw (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ (shcrAuth1KeyKindProgH_splitCert S b).cOff)
    (a0 a1 a2 a3 a4 a5 a6 a7 armRo armRoRoot a10 a11)
    (hDisp : raw = dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 armRo armRoRoot a10 a11)
    (h8 : canonAuthPrimC tightWidths armRo = armRo)
    (h9 : canonAuthPrimC tightWidths armRoRoot = armRoRoot) :
    let hw0 := hw0OfSide hs; let Fk := FK S b
    let cm := reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths raw)
    35 * costAtS cm (.cons s (.cons ((authCodec S).qenc t) .nil)) +
      (if kk = 0 then shcrOnWorkCap Fk else shcrOffWorkCap Fk) ≤
      (if kk = 0 then auShcrKind0TB S b n cm.cost else auShcrKind1TB S b n cm.cost) := by
  have hw0 := hw0OfSide hs
  have hKon : (AuthKindFuels.ofBudget S b).K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  have hKro : (AuthKindFuels.ofBudget S b).K_ro ≤ authKindCounts b 1 + authKindCounts b 0 := AuthKindFuels.K_ro_le_sum S b
  have hBits := bits_K_cap_le_three_q_succ S b
  have hm0 : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have hm1 : authKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  have hcost := costAtS_le_cost (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths raw))
    (.cons s (.cons ((authCodec S).qenc t) .nil))
  by_cases hkk : kk = 0
  · subst hkk; simp only [↓reduceIte, auShcrKind0TB]
    have h1on := h1 rfl
    refine le_min (by dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, shcrOnWorkCap, FK]; clear * - hcost h1on hKon hKro hBits hm0 hm1; omega) ?_
    let ρq : Env [ShcrStTy, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
    have h12 : costAtS (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths raw)) ρq ≤
        costAtS raw ρq + 262144 * (40 + 20 * min (authKindCounts b 0) S.N_dh) :=
      ((costAtS_reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths raw) ρq).trans_le
        (canonAuthPrimC_costAtS_le_add_queries raw hMax ρq)).trans
        (Nat.add_le_add_left ((queries_nonCanon_le_mul raw).trans (Nat.mul_le_mul_left _ hQ)) _)
    have hMin : min (authKindCounts b 0) S.N_dh ≤ authKindCounts b 0 := Nat.min_le_left _ _
    have hRaw := hOn (Fin.ext hk)
    have hcOn : (canonAuthSplitNums S b).shcr.cOn = (shcrAuth1KeyKindProgH_splitCert S b).cOn := rfl
    rw [shcrAuth1KeyKindProgH_splitCert_cOn] at hRaw; rw [hcOn, shcrAuth1KeyKindProgH_splitCert_cOn]
    dsimp only [shcrOnWorkCap, FK, ρq] at h12 ⊢; clear * - h12 hRaw h1on hKon hKro hBits hm0 hm1 hMin; omega
  · obtain rfl := fin2_eq_one_of_ne_zero hkk; simp only [hkk, ↓reduceIte, auShcrKind1TB]
    refine le_min (by dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, shcrOffWorkCap, FK]; clear * - hcost hBits; omega) ?_
    have hk1 : authQueryKind t = 1 := Fin.ext hk
    have hEq : costAtS (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths raw))
          (.cons s (.cons ((authCodec S).qenc t) .nil)) =
        costAtS raw (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
      rw [costAtS_reSampC, hDisp]
      exact (congrArg (fun c => costAtS c (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (canonAuthPrimC_dispatchAuthQ tightWidths (Γ := [ShcrStTy, authQueryAtomicTy])
          (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 armRo armRoRoot a10 a11)).trans
        (dispatchAuthQ_v1_costAtS_kind1_congr s t hk1 h8 h9)
    have hRaw := hOff hk1
    have hcOff : (canonAuthSplitNums S b).shcr.cOff = (shcrAuth1KeyKindProgH_splitCert S b).cOff := rfl
    rw [shcrAuth1KeyKindProgH_splitCert_cOff] at hRaw; rw [hEq, hcOff, shcrAuth1KeyKindProgH_splitCert_cOff]
    dsimp only [shcrOffWorkCap, FK]; clear * - hRaw hBits; omega

private def auShcrDelta (S : Setup) (b : QueryBudget) (n : ℕ) : Fin 2 → ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).shcr

private def auShcrHpInit (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ) : ℕ :=
  pqCanonHB w (authNIO n) + ((70 * (authNIO n + 1) + 30000) + (35 * (canonAuShcrR2 S b w hw0).init.cost + 1000000000))

private def auShcrHp₁ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auShcrHpInit S b hw0 n + c0 * auShcrDelta S b n 0 + c1 * auShcrDelta S b n 1

private def auShcrHpD (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ) : ℕ :=
  auShcrHp₁ S b hw0 n (authKindCounts b 0) (authKindCounts b 1) +
    (30000 + (35 * (canonAuShcrR2 S b w hw0).chDone.cost + 1000000000))

private def auShcrHp₂ (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auShcrHp₁ S b hw0 n c0 c1 +
    ((70 * (authNIO n + 1) + 30000) + (35 * (canonAuShcrR2 S b w hw0).resume.cost + (canonAuthHeadlineFuels S b n).shcrXR))

private def auShcrHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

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
  have hFull := canonAuShcr_hp_le_hm S b hw0 hq192 (n := n) (c0 := authKindCounts b 0) (c1 := authKindCounts b 1) le_rfl le_rfl
  have hAt := canonAuShcr_hp_le_hm S b hw0 hq192 (n := n) hc0 hc1
  dsimp only [auShcrHp₁, auShcrHpInit, auShcrHpD, auShcrHp₂, auShcrHm, auShcrDelta,
    pqCanon2HpRes, canonAuthHeadlineFuels] at hFull hAt ⊢; omega

private theorem lay_ndesSlopeTD_le {t : Ty pqAtomicSig} (L : Native.Layout.Lay t) {w nIO len : ℕ}
    (hs : laySlope L + 2 ≤ 70) (hc : layConst L ≤ 29000) (hw192 : w ≤ 192) (hlen : len ≤ nIO + 1) :
    ndesSlopeTD L w len ≤ 70 * (nIO + 1) + 30000 := by
  have hm := Nat.mul_le_mul hs hlen; unfold ndesSlopeTD; omega

private theorem bool_ndesSlopeTD_le {w : ℕ} (hw192 : w ≤ 192) : ndesSlopeTD boolLay w 1 ≤ 30000 := by
  have h1 : laySlope boolLay + 2 ≤ 20 := by decide
  have h2 : layConst boolLay ≤ 500 := by decide
  unfold ndesSlopeTD; omega

private theorem pbSer_time_pre_le (w : ℕ) (k : ℕ+) (x : Bytes) :
    (pbSer w k [true]).time x ≤ 48 * (BitCodec.encode x).length + 46 := by
  have h := flatSer_time_bits_le (S := pqAtomicSig) (w := w) regLen_ge13 (PB k) trivial [true] x
  have hb : (Native.PqQuerySer.flatSer regLen_ge13 (PB k) trivial [true]).bits x = BitCodec.encode x :=
    pbSer_bits w k [true] x
  rw [hb] at h; simpa only [pbSer, tyNodes, List.length_singleton] using h

private theorem auShcr_stepFuel_le_check {S : Setup} {b : QueryBudget} {w n : ℕ}
    (tB tS hCost : ℕ) (kk : Fin 2)
    (hTB : tB ≤ if kk = 0 then auShcrKind0TB S b n hCost else auShcrKind1TB S b n hCost)
    (hTS : tS ≤ if kk = 0 then 26 * (n + 1) + 3400000000 else auShcrKind1TS)
    (t : AuthQuery S) (hk : (authGame S).kind t = kk.val) (cAdd : ℕ) (hcAdd : cAdd ≤ 15) :
    let F := canonAuthHeadlineFuels S b n; let tD := 70 * (n + 1) + 30000
    (tD + 5) + tB + (cAdd + (2 + 2 * tS)) + 1 ≤
      stepFuel w ((tD + 5) + (35 * hCost + F.shcrXP) + (cAdd + (2 + 2 * F.shcrTSP)) + 1)
        F.shcrKsPre (authGame S) t ∧
    tD + tB + 2 ≤ auShcrDelta S b n kk := by
  have hTSP : (canonAuthHeadlineFuels S b n).shcrTSP = 26 * (n + 1) + 3400000000 := rfl
  let a := 35 * hCost + (canonAuthHeadlineFuels S b n).shcrXP
  by_cases hkk : kk = 0
  · subst hkk; simp only [↓reduceIte, auShcrKind0TB] at hTB hTS
    have hml := Nat.min_le_left a (10850 * (canonAuthSplitNums S b).shcr.cOn + 4000000000 * (authKindCounts b 0 + 1))
    have hmr := Nat.min_le_right a (10850 * (canonAuthSplitNums S b).shcr.cOn + 4000000000 * (authKindCounts b 0 + 1))
    have hK : (canonAuthHeadlineFuels S b n).shcrKsPre.getD ((authGame S).kind t)
          ((70 * (n + 1) + 30000 + 5) + a + (cAdd + (2 + 2 * (canonAuthHeadlineFuels S b n).shcrTSP)) + 1) =
        10850 * (canonAuthSplitNums S b).shcr.cOn + 4000000000 * (authKindCounts b 0 + 1) +
          280 * (n + 1) + 6800050000 := by
      rw [hk]; dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonKindList]; exact List.getD_cons_zero
    exact ⟨by unfold stepFuel; refine le_min (by rw [hTSP]; dsimp only [a] at hml; clear * - hTB hTS hml; omega)
                ((by rw [hK]; clear * - hTB hTS hmr hcAdd; omega : _ ≤ _).trans (Nat.le_add_right _ _)),
      by dsimp only [auShcrDelta, pqCanonDelta]; clear * - hTB hmr; omega⟩
  · obtain rfl := fin2_eq_one_of_ne_zero hkk; simp only [hkk, ↓reduceIte, auShcrKind1TB, auShcrKind1TS] at hTB hTS
    have hml := Nat.min_le_left a (10850 * (canonAuthSplitNums S b).shcr.cOff + 400000000)
    have hmr := Nat.min_le_right a (10850 * (canonAuthSplitNums S b).shcr.cOff + 400000000)
    have hK : (canonAuthHeadlineFuels S b n).shcrKsPre.getD ((authGame S).kind t)
          ((70 * (n + 1) + 30000 + 5) + a + (cAdd + (2 + 2 * (canonAuthHeadlineFuels S b n).shcrTSP)) + 1) =
        10850 * (canonAuthSplitNums S b).shcr.cOff + 400000000 + 100 * (n + 1) + 400000 := by
      rw [hk, Fin.val_one]; dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonKindList]; rfl
    exact ⟨by unfold stepFuel; refine le_min (by rw [hTSP]; dsimp only [a] at hml; clear * - hTB hTS hml; omega)
                ((by rw [hK]; clear * - hTB hTS hmr hcAdd; omega : _ ≤ _).trans (Nat.le_add_right _ _)),
      by dsimp only [auShcrDelta, pqCanonDelta]; clear * - hTB hmr; omega⟩

/-! ## §5. `Auth2StagePack`, `Auth2StageHonestPack`, & Exported Closed Certificates -/

private theorem shcr_qBounds (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    let Rd := canonAuShcrR2 S b w hw0
    Rd.init.queries (fun _ => 1) (fun _ => 0) ≤
      min (_root_.SignalPqxdh.Security.stepCostBudgetRAM S b)
        (_root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.chDone.queries (fun _ => 1) (fun _ => 0) ≤
      min (_root_.SignalPqxdh.Security.stepCostBudgetRAM S b)
        (_root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.resume.queries (fun _ => 1) (fun _ => 0) ≤
      min (_root_.SignalPqxdh.Security.stepCostBudgetRAM S b)
        (_root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.finish.queries (fun _ => 1) (fun _ => 0) ≤
      min (_root_.SignalPqxdh.Security.stepCostBudgetRAM S b)
        (_root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 ∧
    Rd.handlePost.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 ∧
    (∀ s t, (authGame S).kind t = 1 → ∀ A
      (Q : ∀ g : _root_.SignalPqxdh.Costed.AuthPTag, g.dom.denote → Prop) Q_cap,
      Computational.Proofs.WordRAM.Compile.CompileSim.GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
    (∀ s t, (authGame S).kind t = 1 → ∀ A
      (Q : ∀ g : _root_.SignalPqxdh.Costed.AuthPTag, g.dom.denote → Prop) Q_cap,
      Computational.Proofs.WordRAM.Compile.CompileSim.GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval Rd.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (clampPhase1 (shcrKindInitC S b)))).queries (fun _ => 1) (fun _ => 0) ≤ _
    rw [canonPrimReSamp_queries_unit, queries_clampPhase1]; exact (shcrKindInitC_queries_prim_le S b).trans_le (Nat.zero_le _)
  · change (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (shcrKindChDoneC S _))).queries (fun _ => 1) (fun _ => 0) ≤ _
    rw [canonPrimReSamp_queries_unit]; exact (shcrKindChDoneC_queries_prim_le S _).trans_le (Nat.zero_le _)
  · change (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (clampPhase3 (shcrKindResumeC S _)))).queries (fun _ => 1) (fun _ => 0) ≤ _
    rw [canonPrimReSamp_queries_unit, queries_clampPhase3]
    have hU := stepCostBudgetRAM_floor S b; have hS := stepCostBudgetSplitRAM_decomp S b (b.q_ro + b.q_roRoot); dsimp only at hS
    exact (shcrKindResumeC_queries_prim_le S _).trans (le_min (by clear * - hU; omega) (by clear * - hS; omega))
  · change (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (clampPhase3 (shcrKindFinishC S _)))).queries (fun _ => 1) (fun _ => 0) ≤ _
    rw [canonPrimReSamp_queries_unit, queries_clampPhase3]
    have hf := shcrKindFinishC_queries_prim_le S (FK S b)
    have hKon : (FK S b).K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
    have hm0 : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
    have hU := stepCostBudgetRAM_quad_lb S b; have hS := stepCostBudgetSplitRAM_decomp S b (b.q_ro + b.q_roRoot); dsimp only at hS
    have h1 : min b.q_on b.q_total ≤ min b.q_on b.q_total * (min b.q_on b.q_total + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [hKon] at hf; exact hf.trans (le_min (by clear * - hm0 hU; nlinarith) (by change min b.q_on b.q_total ≤ _; clear * - hS h1; omega))
  · change (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (shcrKindHandlePreC S _))).queries (fun _ => 1) (fun _ => 0) ≤ _
    rw [canonPrimReSamp_queries_unit]
    exact (shcr_handle_queries_unit_le S b).1.trans (by dsimp only [pqCanonQKind, Matrix.cons_val_zero, authKindCounts]; clear * -; omega)
  · change (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (shcrKindHandlePostC S _))).queries (fun _ => 1) (fun _ => 0) ≤ _
    rw [canonPrimReSamp_queries_unit]
    exact (shcr_handle_queries_unit_le S b).2.trans (by dsimp only [pqCanonQKind, Matrix.cons_val_zero, authKindCounts]; clear * -; omega)
  · exact fun s t hk A Q Q_cap => prim_kind1_guarded hw0 (shcrKindHandlePreC S (FK S b)) _ _ _ _ _ _ _ _ _ _ _ _ rfl (by krfl) (by krfl) A Q Q_cap s t hk
  · exact fun s t hk A Q Q_cap => prim_kind1_guarded hw0 (shcrKindHandlePostC S (FK S b)) _ _ _ _ _ _ _ _ _ _ _ _ rfl (by krfl) (by krfl) A Q Q_cap s t hk

private theorem shcr_step_cost_work_pre {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (s : ShcrStTy.denote) (t : AuthQuery S) (kk : Fin 2)
    (hk : (authGame S).kind t = kk.val) (hmOn : kk = 0 → 1 ≤ authKindCounts b 0) :
    let hw0 := hw0OfSide hs; let Rd := canonAuShcrR2 S b w hw0
    35 * costAtS Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) +
        (if kk = 0 then shcrOnWorkCap (FK S b) else shcrOffWorkCap (FK S b)) ≤
      (if kk = 0 then auShcrKind0TB S b n Rd.handlePre.cost
        else auShcrKind1TB S b n Rd.handlePre.cost) :=
  shcr_step_cost_work_le_gen hs (shcrKindHandlePreC S (FK S b)) s t kk hk hmOn
    (shcrAH_max32768 S b).handlePre (shcr_handle_queries_unit_le S b).1
    (fun h0 => (shcrAuth1KeyKindProgH_splitCert S b).pre_on_le s t h0)
    (fun h1' => (shcrAuth1KeyKindProgH_splitCert S b).pre_off_le s t h1')
    _ _ _ _ _ _ _ _ _ _ _ _ rfl (by krfl) (by krfl)

private theorem shcr_step_cost_work_post {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (s : ShcrStTy.denote) (t : AuthQuery S) (kk : Fin 2)
    (hk : (authGame S).kind t = kk.val) (hmOn : kk = 0 → 1 ≤ authKindCounts b 0) :
    let hw0 := hw0OfSide hs; let Rd := canonAuShcrR2 S b w hw0
    35 * costAtS Rd.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) +
        (if kk = 0 then shcrOnWorkCap (FK S b) else shcrOffWorkCap (FK S b)) ≤
      (if kk = 0 then auShcrKind0TB S b n Rd.handlePost.cost
        else auShcrKind1TB S b n Rd.handlePost.cost) :=
  shcr_step_cost_work_le_gen hs (shcrKindHandlePostC S (FK S b)) s t kk hk hmOn
    (shcrAH_max32768 S b).handlePost (shcr_handle_queries_unit_le S b).2
    (fun h0 => (shcrAuth1KeyKindProgH_splitCert S b).post_on_le s t h0)
    (fun h1' => (shcrAuth1KeyKindProgH_splitCert S b).post_off_le s t h1')
    _ _ _ _ _ _ _ _ _ _ _ _ rfl (by krfl) (by krfl)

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
  have hw0 := hw0OfSide hs; have hw64 := hs.1.1; have hw192 := hs.1.2
  have hn20 : n ≤ 2 ^ 20 := hs.2.2.1
  have hnIO : authNIO n ≤ 2 ^ 20 + 2 ^ 18 := by unfold authNIO; omega
  have h22 : 2 ^ 22 < 2 ^ w := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw64)
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  let Rd := canonAuShcrR2 S b w hw0; let F := canonAuthHeadlineFuels S b n
  let rc := canonAuShcrNatRC2 S b hw64 n F; let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let Ans := pqPrimReSampAns w hw0; let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
  let TR := arm2T 35 w (pqAuthEMF w) EC Rd rc F.shcrKsPre F.shcrKsPost
  let hb := pqCanonHB w (authNIO n); let hm := auShcrHm S b n
  let hGen := canonAuShcrG_redGenOK2HT S b hw64 hw192
  have hPh := shcrAH_phases_le (cap := authAnsCap) S b tightWidths hw64 hw0
  have hFinAll : GsuppFiniteAll (kiPrJ w hw0) Ans := auPrim_gsuppFinite hw0
  let hInv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → ShcrStTy.denote → Prop := fun _ rem snap s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1)) hm ShcrStTy snap s
  let hReach₁ : (Fin 2 → ℕ) → ShcrStTy.denote → Prop := fun rem s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧ SatW w 0 (authN0 b (kStep b rem)) stW s
  let hReach₂ : (Fin 2 → ℕ) → ShcrStTy.denote → Prop := fun rem s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧ SatW w 0 (authN0 b (kStep b rem + 1)) stW s
  let hInvD : Bool → RAMSnapshot numRegs → ShcrStTy.denote → Prop := fun _ snap s =>
    NatInvAt w sEnc hb (auShcrHpD S b hw0 n) hm ShcrStTy snap s
  let hInvP : (Fin 2 → ℕ) → AuthQuery S → RAMSnapshot numRegs → ShcrPauseTy.denote → ShcrStTy.denote → Prop :=
    fun rem _ snap pv s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
        hm (.prod ShcrPauseTy ShcrStTy) snap (pv, s)
  let hReachP : (Fin 2 → ℕ) → ShcrPauseTy.denote → ShcrStTy.denote → Prop := fun rem pv s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧ 1 ≤ authKindCounts b 0 ∧
      SatW w 0 (authN0 b (kStep b rem)) pauseW pv ∧ SatW w 0 (authN0 b (kStep b rem)) stW s
  let hInv₂ : Bytes × Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → ShcrStTy.denote → Prop :=
    fun _ _ rem snap s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (auShcrHp₂ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1)) hm ShcrStTy snap s
  have hLayout : ∀ {Γ τ} (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ τ),
      compReq (pqAuthEMF w) (pqECNatAuthPrim w hw0 authAnsCap) cm ≤ 2000000 →
      LayoutOK (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC cm) :=
    fun cm hle => pqCanonLayoutOK ((compReq_auCapG_eq w hw0 authAnsCap authAnsCap cm).trans_le hle)
  have hLayInit := hLayout Rd.init hPh.1.2; have hLayPre := hLayout Rd.handlePre hPh.2.1.2
  have hLayCD := hLayout Rd.chDone hPh.2.2.1.2; have hLayRes := hLayout Rd.resume hPh.2.2.2.1.2
  have hLayPost := hLayout Rd.handlePost hPh.2.2.2.2.1.2; have hLayFin := hLayout Rd.finish hPh.2.2.2.2.2.2
  clear hPh hLayout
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
    fun B hSpB dec hOut _ rem snap s c₀ ⟨hr0, hr1, hN⟩ ⟨_, _, hS⟩ hTch => by
      have hall := shcr_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hS
      have hts : F.shcrTSC ≤ pqCanonTSMax (authNIO n) := by
        dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax]; clear * -; omega
      have hΔ : auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) +
          (F.shcrTDC + (35 * Rd.chDone.cost + F.shcrXC)) ≤ auShcrHpD S b hw0 n := by
        dsimp only [auShcrHpD, auShcrHp₁, Rd, F, canonAuthHeadlineFuels, canonAuthNatFuels]
        have h0 := Nat.mul_le_mul_right (auShcrDelta S b n 0) (Nat.sub_le (authKindCounts b 0) (rem 0))
        have h1 := Nat.mul_le_mul_right (auShcrDelta S b n 1) (Nat.sub_le (authKindCounts b 1) (rem 1))
        clear * - h0 h1; omega
      exact natCD_phaseOKG_and_touched_at (B := B) hw0 RAMMacros.none sEnc Ans (pqAuthEMF w) EC
        (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.chDone)
        (auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
        (auShcrHpD S b hw0 n) hm F.shcrXC (35 * Rd.chDone.cost + F.shcrXC) F.shcrTDC F.shcrTSC
        TR.tCD ((pqCanonHm_add_ts_le S b hts).trans hSpB) boolLay (layW_bool w) (by decide)
        (pbSer w 1568 []) (pbSer_t w 1568 []) Rd.chDone
        (hGen.chDone (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.chDone)) le_rfl dec
        (fun ch => ch.length ≤ 1568) hall.2.1 (pqCanonHm_auth_natWidthAt hs hts) hLayCD hΔ
        ((Nat.le_add_right _ _).trans (auShcr_hp_le_hm hs (Nat.zero_le _) (Nat.zero_le _)).2.1)
        (fun ch hch => by
          have hpb := pbSer_time_le w 1568 ch; rw [bytes_encode_length] at hpb
          dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels]; clear * - hpb hch; omega)
        (fun ch hch => by rw [pbSer_bits]; exact hOut ch hch)
        snap hTch hN ((shcrWire (authGame S)).cAOut.encode c₀)
        (au2Stage_inOK hs (by change (BitCodec.encode c₀).length ≤ _; cases c₀ <;> simp [BitCodec.encode]))
        (bool_layEnc c₀).symm (bool_layOK c₀) trivial (bool_ndesSlopeTD_le hw192)
        (Nat.add_le_add_left hall.2.2.2.2 _) le_rfl hall.1
  have hFin_at : ∀ (B : ℕ) (_ : Sp ≤ B) (dec : List Bool → Bytes)
      (_ : ∀ o : Bytes, o.length ≤ 116508 → dec (BitCodec.encode o) = o)
      (hp_cur : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : ShcrStTy.denote) (c₀ : Bool) (y : Bytes × Bytes),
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
      have hts : F.shcrTSF ≤ pqCanonTSMax (authNIO n) := by
        dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax]; clear * -; omega
      have hLen := encode_pbPair_len_le hy
      have hFy : ValFitsW w sEnc ShcrIn2Ty y :=
        ⟨pbValFitsW_of_len hw64 32 (by clear * - hLen hnIO; omega),
         pbValFitsW_of_len hw64 1568 (by clear * - hLen hnIO; omega)⟩
      have hbsLen : ((shcrWire (authGame S)).cAOut.encode c₀ ++ (shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n + 1 := by
        rw [List.length_append]
        have hc1 : ((shcrWire (authGame S)).cAOut.encode c₀).length = 1 := by cases c₀ <;> rfl
        clear * - hy hc1; omega
      exact natFin2_phaseOKG_and_touched_at (B := B) hw0 RAMMacros.none sEnc Ans (pqAuthEMF w) EC
        (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.finish)
        hp_cur hm F.shcrXF (35 * Rd.finish.cost + F.shcrXF) F.shcrTDF F.shcrTSF
        TR.tFin ((pqCanonHm_add_ts_le S b hts).trans hSpB) (fin2PairLay (pbPairLay 32 1568))
        (layW_fin2Pair (layW_pbPair (by clear * - hw64 h22; omega) 32 1568)) (by decide)
        (pbSer w 1568 []) (pbSer_t w 1568 []) Rd.finish
        (hGen.finish (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.finish)) le_rfl dec
        (fun o => o.length ≤ 116508) hall.2.1 (pqCanonHm_auth_natWidthAt hs hts) hLayFin (by decide) hΔ
        (fun o ho => by
          have hpb := pbSer_time_le w 1568 o; rw [bytes_encode_length] at hpb
          dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels]; clear * - hpb ho; omega)
        (fun o ho => by rw [pbSer_bits]; exact hOut o ho)
        snap hTch hN _ (au2Stage_inOK hs hbsLen) (by rw [fin2Pair_layEnc, pbPair_layEnc]; rfl)
        (fin2Pair_layOK _ (pbPair_layOK _ _ _)) ⟨trivial, hFy⟩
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
  have hStepSched : ∀ (rem : Fin 2 → ℕ) (kk : Fin 2) (hrem : 0 < rem kk)
      (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
      (t : AuthQuery S) (hk : (authGame S).kind t = kk.val) (hCost cAdd : ℕ) (hcAdd : cAdd ≤ 15),
      let tB := if kk = 0 then auShcrKind0TB S b n hCost else auShcrKind1TB S b n hCost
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
          (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1)) := fun rem kk hrem hr0 hr1 t hk hCost cAdd hcAdd => by
    obtain ⟨_, _, _, hU0, hU1⟩ := kStep_upd b rem kk hrem hr0 hr1
    have hts : (if kk = 0 then F.shcrTSP else auShcrKind1TS) ≤ pqCanonTSMax (authNIO n) := by
      have hnGe := authNIO_ge_n n
      by_cases hkk : kk = 0 <;> simp only [hkk, ↓reduceIte, F, canonAuthHeadlineFuels,
        canonAuthNatFuels, auShcrKind1TS, pqCanonTSMax] <;> (clear * - hnGe; omega)
    have hFuel := auShcr_stepFuel_le_check (S := S) (b := b) (w := w) (n := n)
      (if kk = 0 then auShcrKind0TB S b n hCost else auShcrKind1TB S b n hCost)
      (if kk = 0 then F.shcrTSP else auShcrKind1TS) hCost kk le_rfl
      (by by_cases hkk : kk = 0 <;> simp [hkk, F, canonAuthHeadlineFuels, canonAuthNatFuels]) t hk cAdd hcAdd
    have hD : ∀ base, base + (authKindCounts b 0 - rem 0) * auShcrDelta S b n 0 +
        (authKindCounts b 1 - rem 1) * auShcrDelta S b n 1 + (F.shcrTDP +
        (if kk = 0 then auShcrKind0TB S b n hCost else auShcrKind1TB S b n hCost) + 2) ≤
        base + (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0) * auShcrDelta S b n 0 +
          (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1) * auShcrDelta S b n 1 := fun base => by
      have hd := hFuel.2; dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels] at hd ⊢
      by_cases hkk : kk = 0
      · subst hkk; obtain ⟨_, _, e0, e1⟩ := hU0 rfl; rw [e0, e1, Nat.add_mul, Nat.one_mul]; clear * - hd; omega
      · obtain rfl := fin2_eq_one_of_ne_zero hkk; obtain ⟨e0, e1⟩ := hU1 rfl
        rw [e0, e1, Nat.add_mul, Nat.one_mul]; clear * - hd; omega
    refine ⟨hts, hFuel.1, hD _, ?_⟩
    have h2 := hD (auShcrHpInit S b hw0 n)
    dsimp only [auShcrHp₂, auShcrHp₁, F, canonAuthHeadlineFuels, canonAuthNatFuels] at h2 ⊢; clear * - h2; omega
  have hStepExB : ∀ {cAt xVal hCost : ℕ} (kk : Fin 2) (t : AuthQuery S),
      (authGame S).kind t = kk.val →
      35 * cAt + (if kk = 0 then shcrOnWorkCap (FK S b) else shcrOffWorkCap (FK S b)) ≤
        (if kk = 0 then auShcrKind0TB S b n hCost else auShcrKind1TB S b n hCost) →
      xVal ≤ (if (authGame S).kind t = 0 then shcrOnWorkCap (FK S b) else shcrOffWorkCap (FK S b)) →
      35 * cAt + xVal ≤ (if kk = 0 then auShcrKind0TB S b n hCost else auShcrKind1TB S b n hCost) :=
    fun kk t hk hCW hEx => by
      by_cases hkk : kk = 0
      · subst hkk; simp only [↓reduceIte, hk, Fin.val_zero] at hCW hEx ⊢; omega
      · obtain rfl := fin2_eq_one_of_ne_zero hkk
        simp only [hkk, ↓reduceIte, hk, Fin.val_one, Nat.one_ne_zero] at hCW hEx ⊢; omega
  have hRespPser : ∀ (kk : Fin 2) (t : AuthQuery S) (k' : ℕ) (r : (authCodec S).R.denote),
      (authGame S).kind t = kk.val →
      (if (authGame S).kind t = 0 then SatW w 0 (authN0 b k') respOnOutW r
        else SatW w 0 (authN0 b k') respOffOutW r) →
      NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        (if kk = 0 then 36000000 else 2720) := fun kk t _ r hk hr => by
    by_cases hkk : kk = 0
    · subst hkk; simp only [↓reduceIte, hk] at hr ⊢; exact respOnOutW_noDh_and_len t hr
    · obtain rfl := fin2_eq_one_of_ne_zero hkk
      simp only [hkk, ↓reduceIte, hk] at hr ⊢; exact respOffOutW_noDh_and_len t hr
  refine
    { hGame := rfl
      hAIn := fun bs => ⟨(), bs, rfl⟩
      Inv₁ := hInv₁, Reach₁ := hReach₁, InvD := hInvD, InvP := hInvP, ReachP := hReachP
      Inv₂ := hInv₂, Reach₂ := hReach₂
      reach1_to_reach2 := fun _ _ ⟨h0, h1, hS⟩ =>
        ⟨h0, h1, sat_rshp_mono_noM stW_noM (by unfold authN0; omega) hS⟩
      qInit := (shcr_qBounds S b hw0).1
      qCD := (shcr_qBounds S b hw0).2.1
      qRes := (shcr_qBounds S b hw0).2.2.1
      qFin := (shcr_qBounds S b hw0).2.2.2.1
      qPre0 := (shcr_qBounds S b hw0).2.2.2.2.1
      qPost0 := (shcr_qBounds S b hw0).2.2.2.2.2.1
      qPre1 := fun s t hk => (shcr_qBounds S b hw0).2.2.2.2.2.2.1 s t hk _ _ _
      qPost1 := fun s t hk => (shcr_qBounds S b hw0).2.2.2.2.2.2.2 s t hk _ _ _
      totalQ := ((totalQueries_reSampR2 _ _ _ _ _).trans ((canonAuthPrimR2_totalQueries tightWidths
        (fun t => by rcases t with t | t <;> cases t <;> rfl) _ _).trans (totalQueries_clampIn2 _ _ _ _))).trans_le
        (shcrAuth1KeyKindProgH_q_prim S b)
      dslInit := fun x₁ hx₁ => by
        have hall := shcr_init_all hs x₁ hx₁; have h0 : kStep b (authKindCounts b) = 0 := by simp [kStep]
        exact ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun h => ⟨le_rfl, le_rfl, h0.symm ▸ h⟩) (hall.2.1 v)⟩
      dslCD := fun rem s c₀ ⟨_, _, hS⟩ =>
        let hall := shcr_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hS; ⟨hall.2.2.1, hall.2.2.2.1⟩
      dslPre := fun rem s t kk hk hrem hq ⟨hr0, hr1, hS⟩ => by
        have hall := (shcr_step_dom_short hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s t hq hS).2
        obtain ⟨hr0', hr1', hks', hU0, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        refine ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun hv' => ?_) (hall.2.1 v)⟩
        rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
        · exact ⟨hr0', hr1', hks'.symm ▸ hv'.2⟩
        · have hkk0 : kk = 0 := by
            by_cases hkk : kk = 0; exact hkk
            obtain rfl := fin2_eq_one_of_ne_zero hkk; cases hk.symm.trans hv'.1
          exact ⟨hr0', hr1', (hU0 hkk0).1, hks'.symm ▸ hv'.2.2.1, hks'.symm ▸ hv'.2.2.2⟩
      dslRes := fun rem pv s ⟨hr0, hr1, hm1, hPv, hS⟩ y hy =>
        let hall := shcr_res_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) hm1 pv s y hS hPv hy
        ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun h => ⟨hr0, hr1, h.2⟩) (hall.2.1 v)⟩
      dslPost := fun rem s t kk _ hrem hq ⟨hr0, hr1, hS⟩ => by
        have hall := (shcr_step_dom_short hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s t hq hS).1
        obtain ⟨hr0', hr1', hks', _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        exact ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun h => ⟨hr0', hr1', (congrArg (· + 1) hks').symm ▸ h.2⟩) (hall.2.1 v)⟩
      dslFin := fun rem s c₀ ⟨_, _, hS⟩ y hy =>
        let hall := shcr_fin_all hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s c₀ y hS hy; ⟨hall.2.2.1, hall.2.2.2.1⟩
      ramInit := fun x₁ hx₁ => by
        have hall := shcr_init_all hs x₁ hx₁
        have hts : F.shcrTSI ≤ pqCanonTSMax (authNIO n) := by
          dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax]; clear * -; omega
        have hF1 := (shcr_pbPair_fits hs 1568 3168 hx₁).1
        have hHp00 : auShcrHp₁ S b hw0 n 0 0 = auShcrHpInit S b hw0 n := by
          dsimp only [auShcrHp₁]; rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
        have hHp0 : auShcrHp₁ S b hw0 n (authKindCounts b 0 - authKindCounts b 0)
            (authKindCounts b 1 - authKindCounts b 1) = auShcrHpInit S b hw0 n := by
          rw [Nat.sub_self, Nat.sub_self]; exact hHp00
        have hinit := natInit_phaseOKG_and_touched_at (B := Sp) hw0 RAMMacros.none sEnc Ans (pqAuthEMF w) EC
          (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.init)
          (auShcrHpInit S b hw0 n) hm F.shcrXI (35 * Rd.init.cost + F.shcrXI) F.shcrTDI F.shcrTSI
          TR.tInit (pqCanonHm_add_ts_le S b hts)
          (pbPairLay 1568 3168) (layW_pbPair (by clear * - hw64 h22; omega) 1568 3168) (by decide)
          (unitSer w []) (unitSer_t w []) Rd.init (hGen.init (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.init))
          le_rfl (shcrWire (authGame S)).cAIn.decodeOut (pqCanonHm_auth_natWidthAt hs hts) hLayInit
          (by dsimp only [auShcrHpInit, Rd, F, canonAuthHeadlineFuels, canonAuthNatFuels]; exact le_rfl)
          (hHp00 ▸ (auShcr_hp_le_hm hs (Nat.zero_le _) (Nat.zero_le _)).1)
          ((shcrWire (authGame S)).cIn₁.encode x₁) (au2Stage_inOK hs (hx₁.trans (Nat.le_succ _)))
          (pbPair_layEnc 1568 3168 x₁).symm (pbPair_layOK 1568 3168 x₁) hF1
          (lay_ndesSlopeTD_le _ (by decide) (by decide) hw192 (hx₁.trans (Nat.le_succ _)))
          (unitSer_tS_le w) (fun () => rfl) (Nat.add_le_add_left hall.2.2.2.2.1 _) le_rfl hall.1
        exact ⟨phaseOKG_rel_mono (fun _ _ h => ⟨h.1, le_rfl, le_rfl, hHp0.symm ▸ h.2⟩) hinit.1, hinit.2⟩
      ramCD := fun k rem snap s c₀ hI hR =>
        ⟨(hCD_at (max Sp (snap.touched.sup id + 1)) (Nat.le_max_left _ _)
            (shcrWire (authGame S)).cCh.decodeOut (fun c _ => nativeWire_decodeOut_encode lawful_bytes [] c)
            k rem snap s c₀ hI hR (snap_touched_lt_max Sp snap)).1,
         fun hT {outB c} =>
          let hS := hCD_at Sp le_rfl (sentinelDecBytes 1568) (fun c _ => sentinelDecBytes_encode 1568 c) k rem snap s c₀ hI hR hT
          and_imp_intro hS.2 (phaseOKG_out_elim_imp hS.1 fun v =>
            imp_comp (fun hlen hrel => let ⟨chV, tail, hd⟩ := sentinelDecBytes_decode_some hrel.1 hlen; ⟨chV, tail, hd, trivial⟩)
              ((shcr_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hR.2.2).2.1 v))⟩
      ramDone := fun c₀ snap s rem hI hR y hy =>
        hFinPair (auShcrHpD S b hw0 n) rem snap s c₀ y hI hR hy
          (auShcr_hp_le_hm hs (Nat.zero_le _) (Nat.zero_le _)).2.1
      ramPre := fun k rem snap s t kk hk hrem hq ⟨hr0, hr1, hN⟩ ⟨_, _, hS⟩ => by
        obtain ⟨hr0', hr1', _, hU0, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        have hall := (shcr_step_dom_short hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s t hq hS).2
        let tB := if kk = 0 then auShcrKind0TB S b n Rd.handlePre.cost else auShcrKind1TB S b n Rd.handlePre.cost
        let tS := if kk = 0 then F.shcrTSP else auShcrKind1TS
        obtain ⟨hts, hFuel, hΔ, _⟩ := hStepSched rem kk hrem hr0 hr1 t hk Rd.handlePre.cost 15 le_rfl
        have hCW := shcr_step_cost_work_pre hs s t kk hk (fun h0 => (hU0 h0).1)
        exact mkRamPrePair hs Rd (shcrWire (authGame S)).cCh (fun _ => True) Sp
          (auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
          (auShcrHp₁ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
            (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1))
          hm F.shcrXP tB F.shcrTDP tS F.shcrTSP (stepFuel w TR.tPre TR.tPreK (authGame S) t)
          (pqCanonHm_add_ts_le S b hts) (pqCanonHm_auth_natWidthAt hs hts) hLayPre
          (pbSer w 1568 [true]) (pbSer_t w 1568 [true]) (sentinelDecBytes 116508)
          (hGen.handlePreAt (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.handlePre)) t s snap hq hN hΔ
          (auShcr_hp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).1
          (Sum.elim (fun r => NoDhSecretsAuth r ∧
              (BitCodec.encode ((authCodec S).rdec t r)).length ≤ (if kk = 0 then 36000000 else 2720))
            (fun ch => kk = 0 ∧ ch.length ≤ 116508))
          (fun r s' => imp_comp (fun h => hRespPser kk t _ r hk h.1) (hall.2.1 (.inl (r, s'))))
          (fun ch pv s' => imp_comp (fun hv' =>
            ⟨(if hkk : kk = 0 then hkk else by obtain rfl := fin2_eq_one_of_ne_zero hkk; cases hk.symm.trans hv'.1),
             hv'.2.1⟩) (hall.2.1 (.inr (ch, pv, s'))))
          (fun _ hr => hr.1)
          (fun r hr => (authRSer_pre_tS_le w t hr.1 hr.2).trans (by
            by_cases hkk : kk = 0 <;> simp only [hkk, ↓reduceIte, tS, F, canonAuthHeadlineFuels,
              canonAuthNatFuels, auShcrKind1TS] <;> omega))
          (fun ch ⟨h0, hlen⟩ => by
            have hpb := pbSer_time_pre_le w 1568 ch; rw [bytes_encode_length] at hpb
            dsimp only [tS]; rw [h0]; simp only [↓reduceIte, F, canonAuthHeadlineFuels, canonAuthNatFuels]; omega)
          (fun ch _ => by rw [pbSer_bits]; exact nativeWire_decodeOut_encode lawful_bytes [] ch)
          (fun ch _ => by rw [pbSer_bits]; exact sentinelDecBytes_encode 116508 ch)
          (fun ch chB hp hch => let ⟨v, tl, hd⟩ := sentinelDecBytes_decode_some hch hp.2; ⟨v, tl, hd, trivial⟩)
          ((authQ_ndesSlopeTD_le t hq).trans (by dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels]; clear * - hw192; omega))
          (hStepExB kk t hk hCW hall.2.2.2.2) hFuel hall.1
          (hInv₁ k (Function.update rem kk (rem kk - 1))) (hInvP (Function.update rem kk (rem kk - 1)) t)
          (fun _ _ h => ⟨hr0', hr1', h⟩) (fun _ _ _ h => ⟨hr0', hr1', h⟩)
      ramRes := fun rem t snap pv s ⟨hr0, hr1, hN⟩ ⟨_, _, hm1, hPv, hS⟩ y hy => by
        have hall := shcr_res_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) hm1 pv s y hS hPv hy
        have hts : F.shcrTSR ≤ pqCanonTSMax (authNIO n) := by
          dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax]; clear * -; omega
        exact mkRamResPair hs Rd.resume (shcrWire (authGame S)).cIn₂ Sp
          (auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
          (auShcrHp₂ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
          hm F.shcrXR F.shcrTDR F.shcrTSR TR.tRes
          (pqCanonHm_add_ts_le S b hts) (pqCanonHm_auth_natWidthAt hs hts) hLayRes
          (pbPairLay 32 1568) (layW_pbPair (by clear * - hw64 h22; omega) 32 1568) (by decide)
          (hGen.resume (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.resume)) t pv s y snap hy hN
          (by dsimp only [auShcrHp₂, Rd, F, canonAuthHeadlineFuels, canonAuthNatFuels]; exact le_rfl)
          ((Nat.le_add_right _ _).trans (auShcr_hp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2.2)
          (fun v => imp_comp (fun h => respOnOutW_noDh_and_len t h.1) (hall.2.1 v))
          (fun r hr => (authRSer_tS_le w t hr.1 hr.2).trans
            (by dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels]; clear * -; omega))
          (pbPair_layEnc 32 1568 y).symm (pbPair_layOK 32 1568 y) (shcr_pbPair_fits hs 32 1568 hy).1
          (lay_ndesSlopeTD_le _ (by decide) (by decide) hw192 (hy.trans (Nat.le_succ _)))
          hall.2.2.2.2.1 le_rfl hall.1 (hInv₂ y b.q_total rem) (fun _ _ h => ⟨hr0, hr1, h⟩)
      ramPostFin := fun y k rem snap s ⟨_, _, hN⟩ hR hy c₀ =>
        hFinPair (auShcrHp₂ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
          rem snap s c₀ y hN hR hy (auShcr_hp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2.2
      ramPost := fun y k rem snap s t kk hk hrem hq ⟨hr0, hr1, hN⟩ ⟨_, _, hS⟩ _ => by
        obtain ⟨hr0', hr1', _, hU0, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        have hall := (shcr_step_dom_short hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s t hq hS).1
        let tB := if kk = 0 then auShcrKind0TB S b n Rd.handlePost.cost else auShcrKind1TB S b n Rd.handlePost.cost
        let tS := if kk = 0 then F.shcrTSO else auShcrKind1TS
        obtain ⟨hts, hFuel, _, hΔ⟩ := hStepSched rem kk hrem hr0 hr1 t hk Rd.handlePost.cost 7 (by decide)
        have hCW := shcr_step_cost_work_post hs s t kk hk (fun h0 => (hU0 h0).1)
        exact mkRamPostPair hs Rd.handlePost Sp
          (auShcrHp₂ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
          (auShcrHp₂ S b hw0 n (authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
            (authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1))
          hm F.shcrXO tB F.shcrTDO tS F.shcrTSO (stepFuel w TR.tPost TR.tPostK (authGame S) t)
          (pqCanonHm_add_ts_le S b hts) (pqCanonHm_auth_natWidthAt hs hts) hLayPost
          (hGen.handlePostAt (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.handlePost)) t s snap hq hN hΔ
          ((Nat.le_add_right _ _).trans (auShcr_hp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2.2)
          (fun r => NoDhSecretsAuth r ∧
            (BitCodec.encode ((authCodec S).rdec t r)).length ≤ (if kk = 0 then 36000000 else 2720))
          (fun v => imp_comp (fun h => hRespPser kk t _ v.1 hk h.1) (hall.2.1 v))
          (fun _ hr => hr.1)
          (fun r hr => (authRSer_tS_le w t hr.1 hr.2).trans (by
            by_cases hkk : kk = 0 <;> simp only [hkk, ↓reduceIte, tS, F, canonAuthHeadlineFuels,
              canonAuthNatFuels, auShcrKind1TS] <;> omega))
          ((authQ_ndesSlopeTD_le t hq).trans (by dsimp only [F, canonAuthHeadlineFuels, canonAuthNatFuels]; clear * - hw192; omega))
          (hStepExB kk t hk hCW hall.2.2.2.2) hFuel hall.1
          (hInv₂ y k (Function.update rem kk (rem kk - 1))) (fun _ _ h => ⟨hr0', hr1', h⟩) }

private noncomputable def auShcrHonestPack {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Auth2StageHonestPack S b hs (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b)))
      (shcrWire (authGame S)) (fun _ => True) ShcrIn₁Honest ShcrIn₂Honest := by
  have hStW : RShp.le ShcrStTy stH stW = true := by krfl
  exact
    { HSt := fun rem s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
        SatW w 0 (authN0 b (kStep b rem)) stH s
      HSt₂ := fun rem s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
        SatW w 0 (authN0 b (kStep b rem + 1)) stH s
      HPause := fun rem _ t pv s =>
        rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧ 1 ≤ authKindCounts b 0 ∧
        ∃ M ≤ 116508,
          ((∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
           (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M)) ∧
          SatW w M (authN0 b (kStep b rem)) pauseH pv ∧ SatW w 0 (authN0 b (kStep b rem)) stH s
      hIn₁_fit := fun x₁ hx₁ => (shcrIn₁_fit (authGame S) n x₁ hx₁).trans (Nat.le_max_left _ _)
      hIn₂_fit := fun c y _ hy => (shcrIn₂_fit (authGame S) n c y hy).trans (Nat.le_max_left _ _)
      hInit := fun x₁ hx₁ v =>
        have h0 : kStep b (authKindCounts b) = 0 := by simp [kStep]
        imp_comp (fun h => ⟨le_rfl, le_rfl, h0.symm ▸ h⟩)
          ((shcr_init_all hs x₁ ((shcrIn₁_fit (authGame S) n x₁ hx₁).trans (Nat.le_max_left _ _))).2.2.2.2.2 hx₁ v)
      hPre := fun rem s t kk hk hrem ⟨hr0, hr1, hS⟩ hq v =>
        let ⟨hr0', hr1', hks', hU0, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        imp_comp (fun hv' => by
          rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
          · exact ⟨hv'.1, hr0', hr1', hks'.symm ▸ hv'.2⟩
          · obtain ⟨M, hM, hTag, hPv, hSt⟩ := hv'
            have hkk0 : kk = 0 := by
              by_cases hkk : kk = 0; exact hkk
              obtain rfl := fin2_eq_one_of_ne_zero hkk
              rcases hTag with ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨_, _, _, _, _, rfl, _, _⟩ <;> cases hk
            exact ⟨trivial, hr0', hr1', (hU0 hkk0).1, M, hM, hTag, hks'.symm ▸ hPv, hks'.symm ▸ hSt⟩)
          ((shcr_step_honest hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s t hq hS).2 v)
      hRes := fun rem c t pv s _ ⟨hr0, hr1, hm1, M, hM, hTag, hPv, hS⟩ y hy v =>
        imp_comp (fun ⟨hR, hSt⟩ => ⟨hR, hr0, hr1, hSt⟩)
          ((shcr_res_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) hm1 pv s y (sat_rshp_le hStW hS)
            (sat_pauseH_to_W hM hPv) ((shcrIn₂_fit (authGame S) n c y hy).trans (Nat.le_max_left _ _))).2.2.2.2.2
            (by clear * - hM; omega : M ≤ 2 ^ 17) hTag hS hPv v)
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
