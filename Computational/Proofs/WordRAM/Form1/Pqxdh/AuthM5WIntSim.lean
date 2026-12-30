/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalAtBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Closed Audit-M5 `Auth.int` Simulation, Domain, Chain-Halting, & Honest-Response Exports (`AuthM5WIntSim`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Certifies `prfHmacM5_1KeyKindProgH S b` (`canonAuIntM5R`) directly via the shared relational
abstract interpreter `PqAuthRegime*` (`pqHmHooksDom`, `pqHmHooksShort`, `pqHmHooksHonest`)
and instantiates `M5PrfCoreInst` (`AuthM5WPrfCore`) to export with **zero residual hypotheses**:
1. `auIntM5_kernel_closed` (`KernelSim1` for `authM5IntRed`);
2. `auIntM5_dom_hmDomShort_closed` (`CanonDom1` for `AuthHmDomShort (2 ^ 17) ...`);
3. `auIntM5_dom_shortDom_closed` (`CanonDom1` for conjoined `ShortAnsAt ∧ nativeAnsAG` and `AuHmShortDom`);
4. `auIntM5_chain_halts_closed` (`RAMHandleChainHaltsByKind`);
5. `auIntM5_honestResp_closed` (`RAMHandleChainHonestResp`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntSim

open OracleComp (IsQueryBoundP)
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMMacros ShortAnsAt stepFuel)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface PB Ty Var bits bundleV pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes PreKeyBundleInput PreKeyMsg
  QueryBudget Setup authSpec prfHmacSpec primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqPrfHmacIface preKeyMsgT preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted (authRdec hmacPrfOracle pqPrimIface pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts stepCostBudgetRAM)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin intWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT aNone authRespTy authStateTy bindV
  caseOptV caseSumV eCaseSum hkdfRoC idealAuthSessionTy idealShadowTy isSomeE letV liftPrimComp
  natLt pkbOpkB? preKeyBundleTy primW primWS queries_letC queryPrim recvQTy recvFinishTagTy
  rootRoC sampleChal samplePrim sendQTy v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp (letC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (emptyMuE encPostC hmEncPreC hmEncPreIdC
  hmForgeC hmForgeIdC hmKeyIdC muMk muStTy queryHmacEval)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac embedCtx embedTy embedVar mapComp
  mapComp_queries_le mapExpr mapSampCast one_le_hmacPrfOracle_qCost one_le_pqAuthChalIface_qCost
  projVal tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ
  emptyRoBothAvlE roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
  (ofBudget_bits_K_cap_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (dispatchAuthQ_queries_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
  (shadowArmC_queries shadowBindC_queries shadowInitC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5StateTy emptyAuthM5StateE evalCorruptedTailKC finishAuthM5RecvKC liftM5Comp1
  m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RecvSchedResTy m5RegisterB mkKeyTy pmrAd pmrMsg
  pmrTag preparedM5RecvTy preparedM5SendTy roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
  (evalIdealRootCacheKC_prim_eq finishAuthM5RecvKC_prim_le liftM5Comp1_queries_le
   liftM5PrimChal1_queries_le liftPrimComp_queries m5CorruptB_prim_eq m5GenOpkB_prim_le
   m5GenSpkB_prim_le m5InitPrin1KeyB_prim_le m5RegisterB_prim_le roM5ShadowArmC_queries_zero
   roRootM5ShadowArmC_queries_zero syncM5ShadowRespC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA
  finishAuthM5SendNoPHC finishNonIdealSendHC prepareAuthM5RecvHC prepareAuthM5SendHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
  (finishUnifSendHC_prim_le prepareAuthM5RecvHC_prim_le prepareAuthM5SendHC_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (RSIntArm
  addNonB2IfSBAtomicE armAMk armAStTy armBBornMk armBForged armBJmk armBMk armBStTy armBTargetMk?
  armSForged armSMk armSNonB2 armSSIdx armSSendCount armSStTy bumpSendCountIfSE intArmAtomicTy
  intArmMA intArmMB intArmMS intArmStateTy intShadowStTy m5IntARecvSchedC m5IntBRecvPreC
  m5IntBRecvSchedC m5IntBTagChalC m5IntBaseArmC m5IntFinishLegC m5IntInitLegC m5IntSCheckDecC
  m5IntSRecvSchedC prfHmacM5FinishC prfHmacM5InitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (RSIntArmH
  intShadowStHTy m5IntASendTailHC m5IntBSendTailHC m5IntRecvArmHC m5IntRecvHC m5IntSSendTailHC
  m5IntSendArmHC m5IntSendHC prfHmacM5HandleHC prfHmacM5InitHC prfHmacM5_1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
  (prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsVal BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (pullEnv pullEnv_get
  wireEval_renameM)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOps_of_compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin
  compQFit wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats (intM5H_inRange intM5H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS
  costAtS_eq_of_dispatchesToS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (queries_unit_le_cost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqPrfHmac_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (authM5IntKs authM5IntRed
  authM5IntRed_of_ge64 authM5IntSplitNums authM5IntSplitNums_eq authM5IntTrans authM5IntXF
  canonAuIntM5G_redGenOK1HT canonAuIntM5NatRC canonAuIntM5R canonAuIntM5_costAtS_on_le
  canonAuIntM5_hp_le_hm intM5H_phases_le prfHmacM5_1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (M5PrfCoreInst
  advGameBounded_to_kindBounds authGame_kind_Zero_or_One canonDom1_of_eq_reSampR
  compQFit_mono_ans_dom inOK_pqCanonHB_of_len_le m5PrfDelta0 m5PrfDelta1 m5PrfDeltaInit
  m5Prf_stepFuel_ge_off m5Prf_tB_off_le_delta1 m5Prf_tB_on_le_delta0 pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuHmShortDom
  auHm_shortAnsAt_to_nativeAnsAG guardedQueriesWithin_mono guardedQueriesWithin_of_queries_zero
  intAnsHonest_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PrfHmacTagInRange canonAuthPTag
  canonPrfHmacC canonPrfHmacR pqPrfHmacWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage (auth_q_fit
  compOkAt_syncM5ShadowResp compQFit_syncM5ShadowResp comp_queries_zero_of_noQueriesB gsupp_and
  gsupp_dispatchAuthQ imp_gsupp sat_rshp_le sat_rshp_mono_noM sat_rshp_step sat_rshp_step_sameM
  sat_rshp_to_next_noM valFitsW_of_sat_rshp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (CompOkAt b1568 b29 b32 b93 bC bW
  cK canonDomCast capsOk_of_rawEq checkFin checkHon1 checkHon2 checkShort checkWp1 checkWp2
  compLitsLeBI compNatLitsOk_of_leBI compOkAt_bind compOkAt_canonPrfHmacC_dom
  compOkAt_dispatchAuthQ compOkAt_liftM5Comp1_raw compOkAt_mono compOkAt_of_checkFin
  compOkAt_of_checkHon1 compOkAt_of_checkHon2 compOkAt_of_checkShort compOkAt_of_checkWp1
  compOkAt_of_checkWp2 compOkAt_reSampHm_transport compOkAt_ret compOkAt_shadowArmC
  compOkAt_shadowBindC compOkAt_shadowFstC compOkAt_shadowInitC compQFit_canonPrfHmacC_reSamp_short
  compQFit_compRename_eq compQFit_dispatchAuthQ compQFit_of_noQueriesB compQPred
  compQPred_compRename compRename_eq_renameM drKeyShpW fuelTagRaw gsupp_canonPrfHmacC_reSamp_honest
  initKemRecShpW mapQueryComp_eq_self_of_noQueriesB msgKeysShpH msgKeysShpW n0N nNext o1 opkShpH
  opkShpW p8PeerShpH p8PeerShpW prfHmacTagInRangeB prinShpH prinShpW pullEnv_of_get r1
  recvKemRecShpW recvShH recvShShortH recvShW respOffOutW respOffOutW_noDh_and_len
  roBothAvlShpW sendShH sendShW sessShpW sidShp spkShpH spkShpW syncBodyC
  tagsSmall_std tsSync)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk RIfHooks RIfHooksSound
  compLoopCaps evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag LinB NatB REnv RShp
  WorkP pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk RegimeCtx TagsSmall
  regimeCtx_of_unboundedAuthSide_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase (wireRedR_queriesWithin_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk HonestHmAnsR
  PrfHmacDomSmall authAtomicSmpEval authQueryBaseShpH_sat authQueryOffShpC authQueryOffShpC_sat
  authQueryOnShp_sat authQueryRecvShortKemShpH_sat authQueryRecvShpH_sat authQuerySendShpH_sat
  auth_recvQ_ct_le auth_sendQ_len_le bMaxM canonHmReSamp_queries_unit encode_rdec_le_of_respFitR
  encode_rdec_le_of_respRecvOutH gsupp_mono_ans linOfM pqHmHooksDom pqHmHooksDom_sound_plus
  pqHmHooksHonest pqHmHooksHonest_sound pqHmHooksShort pqHmHooksShort_sound pqHmRawAns
  pqHmRawSiteDPlus pqHmReSampAns pqHmShortRawAns pqHmShortReSampAns respBaseOutH
  respBaseOutH_to_respFitR respRecvOutH respRecvShortKemOutH respRecvShortKemOutH_to_respFitR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmJ auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds
  isGameKind0B isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n costAtS_reSampC
  pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOpsB_canonPrfHmacR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanon1Hp pqCanonHB pqCanonHm
  pqCanonTSMax q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalAtBase (checkHon1_at_of_fast
  checkHon2_at_of_fast checkWp1_at_of_fast checkWp2_at_of_fast compLitsLeBAtFast
  compLitsLeBI_eq_fast compLoopCapsAtAcc compLoopCaps_eq_acc evalAtCompFast)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase (FEnv LShp checkHon1L checkHon2L
  checkHon2_map_toR checkShortL checkShort_map_toR checkWp1A checkWp1L checkWp2L checkWp2_map_toR
  fAtEnvOfREnv fWorkAdd fWorkJoin lBot lJoinF lOfR lOfR_id optB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks (checkFin_mapHm_dom
  checkHon1_mapHm_hon checkShort_mapHm_short checkWp1_mapHm_dom evalCompR_mapHm_fast_dom
  evalCompR_mapHm_fast_hon evalCompR_mapHm_fast_short fHmPrimQryDom fHmPrimQryShort fHmQryDom
  fHmQryHon fHmQryShort fPrimQryHon)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase (compLitsLeBI_mapHm
  compLitsLeBPqFast compLitsLeBPq_eq_fast compLitsLeBPq_liftPrim compLoopCapsPqAcc
  compLoopCapsPq_eq_acc compLoopCapsPq_eq_acc_aux compLoopCapsPq_liftPrim compLoopCaps_mapHm
  compQPred_eq_fast evalLegCompFast evalLegCompFast_liftPrimComp evalLegExprFast legSmpEval
  psampLitsLeBFast psampLitsLeB_eq_fast)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG auPrfHmacCapG_le
  isVarAuthPTag nativeAnsAG pqECNatPrfHmacG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded IntAnsHonest
  RAMHandleChainHaltsByKind RAMHandleChainHonestResp UnboundedAuthSide UnitInHonest authNIO
  pqChalAnsBudget)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (LayOK)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_unit)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (hp2Kind)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth
  authRSer_worstCase_ansCap23_le unitLay unit_layEnc)

private abbrev FK (S : Setup) (b : QueryBudget) : AuthKindFuels := AuthKindFuels.ofBudget S b
private abbrev SatW (w M N0 : ℕ) {t} (s : RShp t) (v : t.denote) : Prop :=
  AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s) v
private abbrev HmDomQ (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote) : Prop :=
  AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfHmacDomSmall g x
private abbrev HmDomOk (w : ℕ) {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :=
  CompOkAt pqPrfHmacIface w pqHmRawAns HmDomQ (pqHmRawSiteDPlus w) c
private abbrev HmQFit {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :=
  compQFit pqHmShortRawAns AuHmShortDom c
private abbrev hmI := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface

/-! ## §1. Static Cost, Fuel, `compQPred`, & Per-Phase Query Bounds -/

section StaticHelpers

private def noVarHm : pqPrfHmacIface.Tag → Bool
  | .inl t => !isVarAuthPTag t
  | .inr _ => true

private theorem noVarHm_dom (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote)
    (hv : noVarHm g = true) :
    AuHmShortDom g x ∧ AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x := by
  rcases g with (t | t) | _
  · exact ⟨trivial, trivial⟩
  · cases t with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases hv
    | _ => exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩

private theorem auHm_compXB_exactX (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps (auHmJ w hw0) Γ t) :
    CompXB (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) c
      (exactX (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) c) :=
  compXB_exactX (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
    (fun {_} oa =>
      (pqPrfHmac_gsuppFiniteAll (pqBaseSampFn w hw0) authAnsCap oa).subset
        (gsupp_mono_ans (I₁ := auHmJ w hw0) (fun g _ _ hy =>
          le_trans hy (auPrfHmacCapG_le (by
            unfold authAnsCap
            decide) g)) oa)) c

private theorem compQFit_of_compQPred {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (p : I.Tag → Bool)
    (hQ : ∀ g x, p g = true → Q g x) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ), compQPred p c = true → compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h => by
      simp only [compQPred, Bool.and_eq_true] at h
      exact ⟨compQFit_of_compQPred A Q p hQ c ρ h.1,
        fun x _ => compQFit_of_compQPred A Q p hQ k (.cons x ρ) h.2⟩
  | _, _, .ite _ c d, ρ, h => by
      simp only [compQPred, Bool.and_eq_true] at h
      dsimp only [compQFit]
      split_ifs
      · exact compQFit_of_compQPred A Q p hQ c ρ h.1
      · exact compQFit_of_compQPred A Q p hQ d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by
      simp only [compQPred, Bool.and_eq_true] at h
      dsimp only [compQFit]
      cases e.eval ρ with
      | none => exact compQFit_of_compQPred A Q p hQ n ρ h.1
      | some _ => exact compQFit_of_compQPred A Q p hQ s _ h.2
  | _, _, .caseSum e l r, ρ, h => by
      simp only [compQPred, Bool.and_eq_true] at h
      dsimp only [compQFit]
      cases e.eval ρ with
      | inl _ => exact compQFit_of_compQPred A Q p hQ l _ h.1
      | inr _ => exact compQFit_of_compQPred A Q p hQ r _ h.2
  | _, _, .iter _ _ bd, ρ, h => fun _ _ a _ => compQFit_of_compQPred A Q p hQ bd (.cons a ρ) h
  | _, _, .findM _ _ q, ρ, h | _, _, .anyM _ _ q, ρ, h
  | _, _, .mapM _ _ q, ρ, h | _, _, .consumeFirstM _ _ q _, ρ, h => fun x _ =>
      compQFit_of_compQPred A Q p hQ q (.cons x ρ) h
  | _, _, .foldM _ _ _ f, ρ, h => fun _ _ x _ acc _ =>
      compQFit_of_compQPred A Q p hQ f (.cons x (.cons acc ρ)) h

private theorem compQPred_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (p : I.Tag → Bool) {Γ t} (c : Comp pqAtomicOps I Γ t) :
    compQPred (I := reSampI I f) p (reSampC f c) = compQPred p c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      simp only [reSampC, compQPred, i1, i2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

private theorem compQPred_canonHmReSamp {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (hc : compQPred noVarHm c = true) :
    compQPred (I := auHmJ w hw0) noVarHm
      (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) = true := by
  rw [compQPred_reSampC]
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ =>
      rcases g with (t0 | t0) | _
      · cases t0 with
        | _ => rfl
      · cases t0 with
        | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases hc
        | _ => rfl
      · rfl
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      simp only [compQPred, Bool.and_eq_true] at hc
      change compQPred noVarHm (canonPrfHmacC tightWidths _) &&
        compQPred noVarHm (canonPrfHmacC tightWidths _) = true
      rw [i1 hc.1, i2 hc.2]
      rfl
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

private theorem canonAuIntM5R_init_finish_compQFit (S : Setup) (b : QueryBudget) (w : ℕ)
    (hw0 : 0 < w) (A : AnsPred (auHmJ w hw0))
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ : ∀ g x, noVarHm g = true → Q_dom g x) :
    (∀ ρ, compQFit A Q_dom (canonAuIntM5R S b w hw0).init ρ) ∧
    (∀ ρ, compQFit A Q_dom (canonAuIntM5R S b w hw0).finish ρ) :=
  ⟨fun ρ => compQFit_of_compQPred A Q_dom noVarHm hQ _ ρ (compQPred_canonHmReSamp hw0 _ (by krfl)),
   fun ρ => compQFit_of_compQPred A Q_dom noVarHm hQ _ ρ (compQPred_canonHmReSamp hw0 _ (by krfl))⟩

private inductive SumDisp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig},
      Comp pqAtomicOps I Γ u → Env Γ → ℕ → Comp pqAtomicOps I Δ u → Env Δ → Prop
  | refl {Γ u} (c : Comp pqAtomicOps I Γ u) (ρ : Env Γ) : SumDisp c ρ 0 c ρ
  | inl {Γ Δ a b u} {e : Expr pqAtomicOps Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) u}
      {r : Comp pqAtomicOps I (b :: Γ) u} {ρ : Env Γ} {x : a.denote} {d : ℕ}
      {c' : Comp pqAtomicOps I Δ u} {ρ' : Env Δ}
      (he : e.eval ρ = .inl x) (h : SumDisp l (.cons x ρ) d c' ρ') :
      SumDisp (.caseSum e l r) ρ (d + e.cost + 1) c' ρ'
  | inr {Γ Δ a b u} {e : Expr pqAtomicOps Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) u}
      {r : Comp pqAtomicOps I (b :: Γ) u} {ρ : Env Γ} {y : b.denote} {d : ℕ}
      {c' : Comp pqAtomicOps I Δ u} {ρ' : Env Δ}
      (he : e.eval ρ = .inr y) (h : SumDisp r (.cons y ρ) d c' ρ') :
      SumDisp (.caseSum e l r) ρ (d + e.cost + 1) c' ρ'

private theorem SumDisp.eval {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ u} {c : Comp pqAtomicOps I Γ u} {ρ : Env Γ} {d : ℕ}
    {c' : Comp pqAtomicOps I Δ u} {ρ' : Env Δ} (h : SumDisp c ρ d c' ρ') :
    DispatchesToS c ρ d c' ρ' ∧ wireEval c ρ = wireEval c' ρ' ∧
    ∀ A Q, compQFit A Q c' ρ' → compQFit A Q c ρ := by
  induction h with
  | refl c ρ => exact ⟨.refl c ρ, rfl, fun _ _ h => h⟩
  | inl he _ ih =>
      exact ⟨.caseSum_inl he ih.1,
        by
          dsimp only [wireEval]
          rw [he]
          exact ih.2.1,
        fun A Q hq => by
          dsimp only [compQFit]
          rw [he]
          exact ih.2.2 A Q hq⟩
  | inr he _ ih =>
      exact ⟨.caseSum_inr he ih.1,
        by
          dsimp only [wireEval]
          rw [he]
          exact ih.2.1,
        fun A Q hq => by
          dsimp only [compQFit]
          rw [he]
          exact ih.2.2 A Q hq⟩

private theorem SumDisp.map {Γ Δ u} {c : Comp pqAtomicOps pqPrfHmacIface Γ u} {ρ : Env Γ}
    {d : ℕ} {c' : Comp pqAtomicOps pqPrfHmacIface Δ u} {ρ' : Env Δ}
    (h : SumDisp c ρ d c' ρ') (w : ℕ) (hw0 : 0 < w) :
    SumDisp (canonPrfHmacC tightWidths c) ρ d (canonPrfHmacC tightWidths c') ρ' ∧
    SumDisp (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) ρ d
      (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c')) ρ' := by
  induction h with
  | refl _ _ => exact ⟨.refl _ _, .refl _ _⟩
  | inl he _ ih => exact ⟨.inl he ih.1, .inl he ih.2⟩
  | inr he _ ih => exact ⟨.inr he ih.1, .inr he ih.2⟩

private theorem canonAuIntM5R_handle_kind1_off (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuIntM5R S b w hw0).σ.denote) (t : AuthQuery S) (hk : (authGame S).kind t ≠ 0) :
    (∀ (A : AnsPred (auHmJ w hw0))
        (Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop),
      compQFit A Q (canonAuIntM5R S b w hw0).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil))) ∧
    (∀ (A : AnsPred (auHmJ w hw0))
        (Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop) (Q_cap : ℕ),
      GuardedQueriesWithin (auHmJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval (canonAuIntM5R S b w hw0).handle
          (.cons st (.cons ((authCodec S).qenc t) .nil)))) ∧
    35 * costAtS (canonAuIntM5R S b w hw0).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (authM5IntSplitNums S b).cOff := by
  let F := FK S b
  let ρ : Env [intShadowStHTy, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  have hClose : ∀ {Γ'} (body : Comp pqAtomicOps pqPrfHmacIface Γ' (.prod (authCodec S).R intShadowStHTy))
      (ρ' : Env Γ') (k0 : ℕ), compQPred (fun _ => false) body = true →
      SumDisp (prfHmacM5HandleHC S F) ρ k0 body ρ' →
      costAtS (canonPrfHmacC tightWidths (prfHmacM5HandleHC S F)) ρ =
        costAtS (prfHmacM5HandleHC S F) ρ ∧
      (∀ A Q, compQFit A Q (canonAuIntM5R S b w hw0).handle ρ) ∧
      (∀ A Q Q_cap, GuardedQueriesWithin (auHmJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval (canonAuIntM5R S b w hw0).handle ρ)) := fun body ρ' _ hc hDr => by
    have heq : canonPrfHmacC tightWidths body = body := mapQueryComp_eq_self_of_noQueriesB _ body hc
    have hre : compQPred (I := auHmJ w hw0) (fun _ => false)
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths body)) = true := by
      rw [heq]
      exact (compQPred_reSampC (I := pqPrfHmacIface) (pqBaseSampFn w hw0) (fun _ => false) body).trans hc
    have hM := hDr.map w hw0
    have hEr := hDr.eval
    have hEc := hM.1.eval
    have hErc := hM.2.eval
    refine ⟨?_, fun A Q => hErc.2.2 A Q (compQFit_of_noQueriesB _ hre ρ'),
      fun A Q Q_cap => ?_⟩
    · rw [costAtS_eq_of_dispatchesToS hEc.1, costAtS_eq_of_dispatchesToS hEr.1]
      exact congrArg (· + _) (congrArg (fun c => costAtS c _) heq)
    · change GuardedQueriesWithin (auHmJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (prfHmacM5HandleHC S F))) ρ)
      rw [hErc.2.1]
      exact guardedQueriesWithin_of_queries_zero A Q Q_cap _ ρ'
        (comp_queries_zero_of_noQueriesB _ hre)
  have h8 : compQPred (fun _ => false) (shadowArmC (sh := shA) (σR := intShadowStTy) (Γ := [(authCodec S).Q])
      (.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))) = true := by krfl
  have h9 : compQPred (fun _ => false) (shadowArmC (sh := shA) (σR := intShadowStTy) (Γ := [(authCodec S).Q])
      (.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))))) = true := by krfl
  have hCostEq : costAtS (canonPrfHmacC tightWidths (prfHmacM5HandleHC S F)) ρ =
      costAtS (prfHmacM5HandleHC S F) ρ ∧
      (∀ A Q, compQFit A Q (canonAuIntM5R S b w hw0).handle ρ) ∧
      (∀ A Q Q_cap, GuardedQueriesWithin (auHmJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval (canonAuIntM5R S b w hw0).handle ρ)) := by
    cases t with
    | roQuery _ =>
        exact hClose _ _ _ ((compQPred_compRename _ _ _).trans h8)
          (.inr rfl <| .inr rfl <| .inr rfl <| .inr rfl <| .inr rfl <| .inr rfl <|
            .inr rfl <| .inr rfl <| .inl rfl (.refl _ _))
    | roRootQuery _ _ =>
        exact hClose _ _ _ ((compQPred_compRename _ _ _).trans h9)
          (.inr rfl <| .inr rfl <| .inr rfl <| .inr rfl <| .inr rfl <| .inr rfl <|
            .inr rfl <| .inr rfl <| .inr rfl <| .inl rfl (.refl _ _))
    | _ => exact absurd rfl hk
  have hOffEq : (prfHmacM5_1KeyKindProgH_splitCert S b).cOff = (authM5IntSplitNums S b).cOff :=
    congrArg (·.cOff) (authM5IntSplitNums_eq S b)
  have hCert : costAtS (prfHmacM5HandleHC S F) ρ ≤ (authM5IntSplitNums S b).cOff :=
    hOffEq ▸ (prfHmacM5_1KeyKindProgH_splitCert S b).off_le st t ((authGame_kind_Zero_or_One S t).2.mp hk).2
  have hRe := costAtS_reSampC (I := pqPrfHmacIface) (pqBaseSampFn w hw0)
    (canonPrfHmacC tightWidths (prfHmacM5HandleHC S F)) ρ
  exact ⟨hCostEq.2.1, hCostEq.2.2,
    Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRe.trans hCostEq.1)) hCert)⟩

private theorem tlPrfHmac_q1_le {Γ : List (Ty pqAtomicSig)}
    (g : hmI.Tag) (e : Expr pqAtomicOps Γ (embedTy (hmI.dom g))) :
    (tlPrfHmac.mapQuery g e).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  cases g with
  | inl t =>
      cases t with
      | _ => exact le_rfl
  | inr _ => exact le_rfl

private theorem canonAuIntM5R_init_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuIntM5R S b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonHmReSamp_queries_unit w hw (prfHmacM5_1KeyKindProgH S b).init).trans ?_
  dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC]
  rw [shadowInitC_queries]
  dsimp only [prfHmacM5InitC, Comp.queries]
  rw [Nat.add_zero]
  have h1 := mapComp_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
    tlPrfHmac_q1_le (m5IntInitLegC S b)
  have h0 : (m5IntInitLegC S b).queries (fun _ => 1) (fun _ => 0) = 0 := by
    simp [m5IntInitLegC, bindV, letV, letC, sampleChal, Comp.queries]
  exact Nat.eq_zero_of_le_zero (h1.trans h0.le)

private theorem canonAuIntM5R_finish_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuIntM5R S b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
  rw [show (canonAuIntM5R S b w hw).finish.queries (fun _ => 1) (fun _ => 0) =
      (prfHmacM5_1KeyKindProgH S b).finish.queries (fun _ => 1) (fun _ => 0) from
    canonHmReSamp_queries_unit w hw (prfHmacM5_1KeyKindProgH S b).finish]
  have hle := queries_unit_le_cost (one_le_pqAuthChalIface_qCost one_le_hmacPrfOracle_qCost)
    (prfHmacM5_1KeyKindProgH S b).finish
  have ht := prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
  change _ ≤ stepCostBudgetRAM S b at ht
  unfold CostedReduction.totalCost at ht
  have hf := (prfHmacM5_1KeyKindProgH_splitCert S b).fix_le
  have hs := (prfHmacM5_1KeyKindProgH_splitCert S b).split_le
  exact le_min (hle.trans (by omega)) (hle.trans (by omega))

private theorem liftPrimComp_q1 {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := hmacPrfOracle) c).queries (fun _ => 1) (fun _ => 0) =
      c.queries primW primWS :=
  liftPrimComp_queries (fun _ => 1) (fun _ => 0) c

private theorem m5IntSendRecvHC_q1_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 ∧
    (m5IntRecvHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := by
  constructor
  · have hPrep := prepareAuthM5SendHC_prim_le false S F.K_on F.K_ro opk
      (Γ₁ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy])
      (Γ₂ := [sendQTy, intArmStateTy, authM5StateTy,
        .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy])
      (Δ := [preKeyBundleTy, idealShadowTy, sendQTy, intArmStateTy, authM5StateTy,
        .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy])
      (.bool false) .zero .zero
    have hB : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
        (p : Var Γ₁ _) (mst : Var Γ₂ _) (bSt : Var Γ₃ _) (sh : Var Γ₄ _),
        (m5IntBSendTailHC p mst bSt sh (Δ := Δ)).queries primW primWS ≤ 20 := fun _ _ _ _ => by
      simp only [m5IntBSendTailHC, bindV, letV, queries_letC, Comp.queries]
      exact (Nat.add_le_add_right (finishUnifSendHC_prim_le _ _ _ _) 0).trans (by omega)
    unfold m5IntSendHC
    simp only [m5IntASendTailHC, m5IntSSendTailHC, letV, bindV, caseOptV, caseSumV, queries_letC,
      Comp.queries, liftPrimComp_q1, hmEncPreC, hmEncPreIdC, hmKeyIdC, encPostC, sampleChal,
      samplePrim, queryPrim, liftPrimComp, queryHmacEval, finishAuthM5SendNoPHC,
      finishNonIdealSendHC, primW, primWS]
    refine (Nat.max_le.mpr ⟨Nat.zero_le _, Nat.add_le_add hPrep (Nat.max_le.mpr ⟨Nat.zero_le _,
      Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega,
        Nat.add_le_add_right (hB _ _ _ _) 0⟩⟩⟩)⟩).trans (by omega)
  · have hPrep := prepareAuthM5RecvHC_prim_le false S F.K_on opk
      (Γ₁ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy])
      (Γ₂ := [recvQTy, intArmStateTy, authM5StateTy,
        .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy])
      (Γ₃ := [idealShadowTy, recvQTy, intArmStateTy, authM5StateTy,
        .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy])
      (Δ := [idealShadowTy, recvQTy, intArmStateTy, authM5StateTy,
        .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy]) .zero .zero .zero
    have hRo : ∀ K {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (st : Var Γ₁ _) (e : Expr pqxdhOps Δ _),
        (hkdfRoC K st e (Δ := Δ)).queries primW primWS = 0 := fun _ _ _ => by
      simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim, primWS]
    have hRoot : ∀ K {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (st : Var Γ₁ _) (e1 e2 : Expr pqxdhOps Δ _),
        (rootRoC K st e1 e2 (Δ := Δ)).queries primW primWS = 0 := fun _ _ _ _ => by
      simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim, primWS]
    have hA : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
        (mst : Var Γ₁ _) (p : Var Γ₂ _) (aSt : Var Γ₃ _),
        (m5IntARecvSchedC F.K_on F.K_ro mst p aSt (Δ := Δ)).queries primW primWS ≤ 12 := fun _ _ _ => by
      simp only [m5IntARecvSchedC, hmForgeC, hmForgeIdC, hmKeyIdC, letV, bindV, caseOptV,
        queries_letC, Comp.queries, hRo, hRoot, evalIdealRootCacheKC_prim_eq, evalCorruptedTailKC,
        samplePrim, queryPrim, primW, primWS]
      omega
    have hS : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
        (mst : Var Γ₁ _) (p : Var Γ₂ _) (sSt : Var Γ₃ _),
        (m5IntSRecvSchedC F.K_on F.K_ro mst p sSt (Δ := Δ)).queries primW primWS ≤ 12 := fun _ _ _ => by
      simp only [m5IntSRecvSchedC, m5IntSCheckDecC, letV, bindV, caseOptV, queries_letC, Comp.queries,
        hRo, hRoot, evalIdealRootCacheKC_prim_eq, evalCorruptedTailKC, queryPrim, primW]
      omega
    have hB : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
        (mst : Var Γ₁ _) (p : Var Γ₂ _) (bSt : Var Γ₃ _),
        (m5IntBRecvSchedC F.K_on F.K_ro mst p bSt (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 12 := fun _ _ _ => by
      have hPre : ∀ {Γ₁' Γ₂' Γ₃' Δ' : List PT} [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ']
          (m' : Var Γ₁' _) (p' : Var Γ₂' _) (b' : Var Γ₃' _),
          (m5IntBRecvPreC F.K_on F.K_ro m' p' b' (Δ := Δ')).queries primW primWS ≤ 6 := fun _ _ _ => by
        simp only [m5IntBRecvPreC, letV, bindV, caseOptV, queries_letC, Comp.queries, hRo, hRoot,
          evalIdealRootCacheKC_prim_eq, evalCorruptedTailKC, queryPrim, primW]
        omega
      have hTag : ∀ {Γ₁' Δ' : List PT} [Ext Γ₁' Δ'] (b' : Var Γ₁' _) (a c d : Expr pqxdhOps Δ' _),
          (m5IntBTagChalC F.K_on b' a c d (Δ := Δ')).queries (fun _ => 1) (fun _ => 0) ≤ 1 := fun _ _ _ _ => by
        simp [m5IntBTagChalC, letV, letC, bindV, queryHmacEval, Comp.queries]
      simp only [m5IntBRecvSchedC, bindV, caseOptV, Comp.queries, liftPrimComp_q1]
      exact (Nat.add_le_add (hPre _ _ _) (Nat.max_le.mpr ⟨Nat.zero_le _,
        Nat.add_le_add_right (hTag _ _ _ _) 0⟩)).trans (by omega)
    unfold m5IntRecvHC
    simp only [letV, bindV, caseOptV, caseSumV, queries_letC, Comp.queries, liftPrimComp_q1]
    exact (Nat.add_le_add hPrep (Nat.max_le.mpr ⟨Nat.zero_le _,
      Nat.add_le_add (Nat.max_le.mpr ⟨Nat.add_le_add_right (hA _ _ _) 0,
        Nat.max_le.mpr ⟨Nat.add_le_add_right (hS _ _ _) 0, Nat.add_le_add_right (hB _ _ _) 0⟩⟩)
        (Nat.add_le_add_right (finishAuthM5RecvKC_prim_le false S F.K_on _ _) 0)⟩)).trans (by omega)

private theorem canonAuIntM5R_handle_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ)
    (hw : 0 < w) :
    (canonAuIntM5R S b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b q_off 0 := by
  let F := FK S b
  rw [show (canonAuIntM5R S b w hw).handle.queries (fun _ => 1) (fun _ => 0) =
      (prfHmacM5HandleHC S F).queries (fun _ => 1) (fun _ => 0) from
    canonHmReSamp_queries_unit w hw (prfHmacM5HandleHC S F)]
  have hBase : ∀ {arg : PT} {Γ : List (Ty pqAtomicSig)}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) {M : ℕ},
      (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
        (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
        (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).queries primW primWS ≤ M →
      (shadowArmC (sh := shA) (m5IntBaseArmC S step (Γ := Γ))).queries (fun _ => 1) (fun _ => 0) ≤ M :=
    fun step M hM => by
      rw [shadowArmC_queries]
      dsimp only [m5IntBaseArmC, Comp.queries]
      rw [Nat.add_zero]
      refine (liftM5PrimChal1_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
        tlPrfHmac_q1_le _ _).trans ?_
      unfold primW primWS at hM
      simp only [letV, letC, Comp.queries, Nat.zero_add]
      exact hM
  have hBind : ∀ {a : Ty pqAtomicSig} {t : PT}
      (pre : Comp pqAtomicOps pqPrfHmacIface [a, intShadowStTy, shA, (authCodec S).Q] (.prod (embedTy t) shA))
      (post : Comp pqAtomicOps pqPrfHmacIface [embedTy t, a, intShadowStTy, (authCodec S).Q]
        (.prod authRespAtomicTy intShadowStTy)),
      pre.queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 →
      post.queries (fun _ => 1) (fun _ => 0) = 0 →
      (shadowBindC (sh := shA) (σR := intShadowStTy) pre post).queries (fun _ => 1) (fun _ => 0) ≤
        26 * min F.K_on S.N_dh + 60 := fun pre post h1 h2 => by
    refine (shadowBindC_queries (sh := shA) (σR := intShadowStTy) (fun _ => 1) (fun _ => 0) pre post).trans_le ?_
    omega
  have hSend : ∀ opk : Bool,
      (m5IntSendArmHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := fun opk =>
    hBind _ _
      ((liftM5Comp1_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
        tlPrfHmac_q1_le (m5IntSendHC S F opk) _).trans (m5IntSendRecvHC_q1_le S F opk).1)
      (by
        dsimp only [Comp.queries]
        rw [syncM5ShadowRespC_queries_zero, Nat.add_zero])
  have hRecv : ∀ opk : Bool,
      (m5IntRecvArmHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := fun opk =>
    hBind _ _
      (by
        dsimp only [Comp.queries]
        rw [Nat.add_zero]
        exact (liftM5Comp1_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
          tlPrfHmac_q1_le (m5IntRecvHC S F opk) _).trans (m5IntSendRecvHC_q1_le S F opk).2)
      (by
        dsimp only [Comp.queries]
        rw [syncM5ShadowRespC_queries_zero, Nat.add_zero])
  have hHandle : (prfHmacM5HandleHC S F).queries (fun _ => 1) (fun _ => 0) ≤
      26 * min F.K_on S.N_dh + 60 := by
    unfold prfHmacM5HandleHC
    refine dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((hBase _ (m5InitPrin1KeyB_prim_le false F.K_on _ _)).trans (by clear * -; omega))
      ((hBase _ (le_of_eq (m5CorruptB_prim_eq false F.K_on _ _))).trans (by clear * -; omega))
      ((hBase _ (m5GenSpkB_prim_le false F.K_on _ _)).trans (by clear * -; omega))
      ((hBase _ (m5GenOpkB_prim_le false F.K_on _ _)).trans (by clear * -; omega))
      (hSend true) (hSend false) (hRecv true) (hRecv false) ?_ ?_ (by simp [Comp.queries])
      ((hBase _ (m5RegisterB_prim_le false _ _)).trans (by clear * -; omega))
    · rw [shadowArmC_queries]
      dsimp only [Comp.queries]
      rw [Nat.add_zero]
      exact (le_of_eq (roM5ShadowArmC_queries_zero aiPrfHmac false (fun _ => 1) F.K_cap _ _)).trans
        (Nat.zero_le _)
    · rw [shadowArmC_queries]
      dsimp only [Comp.queries]
      rw [Nat.add_zero]
      exact (le_of_eq (roRootM5ShadowArmC_queries_zero aiPrfHmac false (fun _ => 1) F.K_cap _ _)).trans
        (Nat.zero_le _)
  have hKon : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  exact hHandle.trans (by
    dsimp only [pqCanonQKind, Matrix.cons_val_zero]
    rw [← hKon]
    omega)

private theorem auIntM5_stepFuel_ge (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) :
    let R := canonAuIntM5R S b w hw0
    let rc := canonAuIntM5NatRC S b hw64 n
    let s := authM5IntSplitNums S b
    let tD := 70 * (n + 1) + 30000
    ((authGame S).kind t = 0 →
      (tD + 5) + min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10725 * s.cOn + (4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 ≤
        stepFuel w (phaseFuel 35 rc.step R.handle) (authM5IntKs S b n) (authGame S) t) ∧
    ((authGame S).kind t ≠ 0 →
      (tD + 5) + min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10035 * s.cOff + 30 * (n + 1) + 400000000) + (7 + (2 + 2 * 150000)) + 1 ≤
        stepFuel w (phaseFuel 35 rc.step R.handle) (authM5IntKs S b n) (authGame S) t) := by
  refine ⟨fun hk0 => ?_, fun hk1 => ?_⟩
  · let a := 35 * (canonAuIntM5R S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    let onB := 10725 * (authM5IntSplitNums S b).cOn + (4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
    have hStep : phaseFuel 35 (canonAuIntM5NatRC S b hw64 n).step (canonAuIntM5R S b w hw0).handle =
        ((70 * (n + 1) + 30000) + 5) + a + (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 := rfl
    dsimp only [authM5IntKs, stepFuel, pqCanonKindList]
    rw [hk0, hStep]
    simp only [List.getD_cons_zero]
    have hl := Nat.min_le_left a onB
    have hr := Nat.min_le_right a onB
    exact le_min (by omega) (by omega)
  · have hoff := m5Prf_stepFuel_ge_off (w := w) S b n (canonAuIntM5R S b w hw0).handle.cost
      (authM5IntSplitNums S b) t hk1
    refine le_trans ?_ hoff
    have hle : min (35 * (canonAuIntM5R S b w hw0).handle.cost +
          (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10035 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000) ≤
      min (35 * (canonAuIntM5R S b w hw0).handle.cost +
          (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10835 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000) :=
      le_min (Nat.min_le_left _ _) ((Nat.min_le_right _ _).trans (by omega))
    omega

end StaticHelpers

/-! ## §2. Parameterized `PqAuthRegime` Shapes, Response Bounds, & Grouped `krfl` Certificates -/

section RegimeCerts

private def tsFin : List FuelTag := List.replicate 6 o1
private def tsSend : List FuelTag := List.replicate 16 o1 ++ [r1, r1] ++ List.replicate 4 o1
private def tsRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 9 else 8) o1 ++ [r1, r1] ++ List.replicate 6 o1 ++
    [r1, r1, r1, o1, r1, r1, r1] ++ List.replicate 7 o1

private def intAuthStShp (isH : Bool) (nL : NatB) : RShp (embedTy authStateTy) :=
  let bSent := if isH then bC 1200000 else bMaxM
  let bRec := if isH then bC 1200000 else b93
  let bRo := if isH then b32 else bW
  (BoolAbs.top, (BoolAbs.top,
    ((nL, (n0N, if isH then prinShpH else prinShpW)),
     ((nL, ((n0N, n0N), if isH then spkShpH else spkShpW)),
     ((nL, ((n0N, (n0N, n0N)), if isH then opkShpH else opkShpW)),
     ((nL, sessShpW), ((nL, sidShp), ((nL, (n0N, (n0N, n0N))), ((nL, (n0N, (n0N, n0N))),
     ((nL, (n0N, ((), ((), bMaxM)))),
     ((nL, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bSent, BoolAbs.top))))))))),
     ((nL, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bSent, BoolAbs.top)))))))),
     ((nL, (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, bRec))))))))),
     ((nL, (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, bRec)))))))),
     ((nL, (bMaxM, drKeyShpW)), ((nL, ((bMaxM, bMaxM), (b32, b32))),
     (nL, (bRo, bRo))))))))))))))))))

private def intIasShp (isH : Bool) : RShp (embedTy idealAuthSessionTy) :=
  if isH then
    (sidShp, (b32, (bMaxM, (bMaxM, ((.any, bMaxM), (b32, (bMaxM, (b1568, (b32, ((.any, b32),
      (bC 8192, (bC 126000, (bC 1080000, (linOfM, (drKeyShpW, (b32, (b32, (b32, (b32, msgKeysShpH)))))))))))))))))))
  else
    (sidShp, (bW, (bMaxM, (bMaxM, ((.any, bMaxM), (bW, (bMaxM, (bMaxM, (bW, ((.any, b93),
      (b93, (bC 1080000, (bC 932075, (bMaxM, (drKeyShpW, (b32, (b32, (bW, (bW, msgKeysShpW)))))))))))))))))))

private def intM5StShp (isH : Bool) (nL : NatB) : RShp authM5AtomicTy :=
  ((intAuthStShp isH nL, ((nL, initKemRecShpW), ((nL, recvKemRecShpW), (nL, intIasShp isH)))),
    ((nL, ((sidShp, if isH then b32 else bW), (b32, b32))),
     (nL, ((sidShp, b32), if isH then msgKeysShpH else msgKeysShpW))))

private def intIdealShp (isH : Bool) (nL : NatB) : RShp shA :=
  (nL, (intIasShp isH, if isH then p8PeerShpH else p8PeerShpW))

private def intArmShp (isH : Bool) (nL : NatB) : RShp intArmAtomicTy :=
  let mkK : RShp (embedTy mkKeyTy) :=
    ((SumTag.any, (sidShp, if isH then b32 else bW), (b32, if isH then b32 else bW)), b32)
  let muS : RShp (embedTy muStTy) :=
    ((nL, ((SumTag.any, sidShp, nL), (nL, if isH then msgKeysShpH else msgKeysShpW))),
     ((nL, ((SumTag.any, sidShp, nL),
        if isH then (bC 126000, bC 1200000) else (bC 1080000, bC 932075))),
      ((nL, (nL, (if isH then bC 1800000 else bC 845668, b32))), BoolAbs.top)))
  let armA : RShp (embedTy armAStTy) :=
    (nL, ((nL, (sidShp, nL)), ((nL, ((sidShp, b32), nL)), (nL, muS))))
  let armS : RShp (embedTy armSStTy) := (nL, (nL, ((nL, bMaxM), BoolAbs.top)))
  let armB : RShp (embedTy armBStTy) :=
    (nL, ((nL, bMaxM), ((nL, mkK), ((OptTag.any, mkK), BoolAbs.top))))
  (SumTag.any, armA, (SumTag.any, armS, armB))

private def intSt (isH : Bool) (nL : NatB) : RShp intShadowStHTy :=
  (((intM5StShp isH nL, roBothAvlShpW nL), intArmShp isH nL), intIdealShp isH nL)

private def intRespOnOutW : RShp authRespAtomicTy :=
  let msgW : RShp preKeyMsgT :=
    ((bW, (bW, ((), ((.any, ()), ((), bMaxM))))), (bW, (b93, bC 932075)))
  let buW := (bW, ((), (bW, (bW, ((.any, ((), bW)), ((), (b29, bW)))))))
  (.any, (), (.any, (bW, bW), (.any, bW, (.any, (bW, bW), (.any, buW,
    (.any, msgW, (.any, (drKeyShpW, (b32, (bW, msgW))),
      (.any, (), (.any, (drKeyShpW, (b32, (bW, b93))),
        (.any, drKeyShpW, (.inl, (b32, b32), RShp.bot _)))))))))))

private def intRespSendOutH (S : Setup) : RShp (authCodec S).R :=
  let dk := (b32, (b32, b32))
  let msg : RShp preKeyMsgT :=
    ((b32, (b32, ((), ((.any, ()), ((), b1568))))), (b32, (bC 8192, ⟨32, 1⟩)))
  (.any, (), (.inr, (bC 0, bC 0), (.inr, bC 0, (.inr, (bC 0, bC 0), (.inr, RShp.bot _,
    (.any, msg, (.any, (dk, (b32, (b32, msg))),
      (.bot, (), (.bot, (dk, (bC 0, (bC 0, bC 0))), (.bot, dk, (.bot, (bC 0, bC 0), RShp.bot _)))))))))))

private def recvShLen32 : RShp authRecvQAtomicTy :=
  (n0N, (n0N, (n0N, ((b32, (b32, ((), ((.any, ()), ((), bMaxM))))), (b32, (bMaxM, bMaxM))))))

private def intN0 (b : QueryBudget) (k : ℕ) : ℕ :=
  max (2 ^ 32) (b.q_total + 2 ^ 20) + 1560 * (k + b.q_total / 500 + 1)

private theorem intN0_ge32 (b : QueryBudget) (k : ℕ) : 2 ^ 32 ≤ intN0 b k := by
  unfold intN0
  omega

private theorem intN0_ge4096 (b : QueryBudget) (k : ℕ) : 4096 ≤ intN0 b k :=
  le_trans (by decide) (intN0_ge32 b k)

private theorem intN0_ge1 (b : QueryBudget) (k : ℕ) : 1 ≤ intN0 b k :=
  le_trans (by decide) (intN0_ge32 b k)

private theorem int_ctx {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {M k : ℕ} (hM : M ≤ 2 ^ 17) (hk : k ≤ b.q_total + 1) :
    RegimeCtx w M (intN0 b k) (FK S b) :=
  regimeCtx_of_unboundedAuthSide_step hs (hM.trans (by decide)) (by omega)

private theorem sat_intSt_step {isH : Bool} {w M a b : ℕ} {s : intShadowStHTy.denote}
    (hs : SatW w M a (intSt isH nNext) s) (h : a + 1560 ≤ b) :
    SatW w M b (intSt isH n0N) s := by
  cases isH with
  | false => exact sat_rshp_step (by krfl) (by krfl) h hs
  | true => exact sat_rshp_step_sameM (by krfl) h hs

private theorem sat_intSt_next {isH : Bool} {w M k : ℕ} {b : QueryBudget} {s : intShadowStHTy.denote}
    (hs : SatW w M (intN0 b k) (intSt isH nNext) s) :
    SatW w M (intN0 b (k + 1)) (intSt isH n0N) s :=
  sat_intSt_step hs (by
    unfold intN0
    omega)

private theorem rshp_toAbsVal_mono_M {M₁ M₂ idx N0 : ℕ} (hM : M₁ ≤ M₂) :
    ∀ (t : Ty pqAtomicSig) (s : RShp t),
      AbsVal.Le pqBaseAbs t (RShp.toAbsVal M₁ idx N0 t s) (RShp.toAbsVal M₂ idx N0 t s)
  | .base b₀, a => by
      cases b₀ with
      | pbytes _ | bytes _ =>
          have h1 : a.eval M₁ ≤ a.eval M₂ :=
            Nat.add_le_add_left (Nat.mul_le_mul_left a.aM hM) a.c
          exact ⟨h1, h1, show 9 * a.eval M₁ + 1 ≤ 9 * a.eval M₂ + 1 by omega⟩
      | _ => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | .unit, _ => trivial
  | .bool, _ => BoolAbs.le_refl _
  | .nat, _ => ⟨le_rfl, id⟩
  | .opt t, (_, a) => ⟨OptTag.le_refl _, rshp_toAbsVal_mono_M hM t a⟩
  | .prod t u, (a, b) => ⟨rshp_toAbsVal_mono_M hM t a, rshp_toAbsVal_mono_M hM u b⟩
  | .sum t u, (_, a, b) => ⟨SumTag.le_refl _, rshp_toAbsVal_mono_M hM t a, rshp_toAbsVal_mono_M hM u b⟩
  | .list t, (_, a) => ⟨le_rfl, rshp_toAbsVal_mono_M hM t a⟩
  | .tbl t, a => rshp_toAbsVal_mono_M hM t a

private def rshpNatLeB : (t : Ty pqAtomicSig) → RShp t → RShp t → Bool
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => true
  | .nat, a, b => NatB.le a b
  | .opt t, (_, a), (_, b) => rshpNatLeB t a b
  | .prod t u, (a1, a2), (b1, b2) => rshpNatLeB t a1 b1 && rshpNatLeB u a2 b2
  | .sum t u, (_, a1, a2), (_, b1, b2) => rshpNatLeB t a1 b1 && rshpNatLeB u a2 b2
  | .list t, (l1, a), (l2, b) => NatB.le l1 l2 && rshpNatLeB t a b
  | .tbl t, a, b => rshpNatLeB t a b

private theorem sat_replace_N0_of_natLeB {w M1 M2 idx N1 N2 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (sW sH : RShp t), rshpNatLeB t sW sH = true →
      ∀ (v : t.denote),
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M1 idx N2 t sW) v →
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 idx N1 t sH) v →
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 idx N2 t sH) v
  | .base _, _, _, _, _, _, hH | .unit, _, _, _, _, _, hH | .bool, _, _, _, _, _, hH => hH
  | .nat, _, _, h, _, hW, _ => Nat.le_trans hW (NatB.le_eval h)
  | .opt t, (tgW, aW), (tgH, aH), h, v, hW, hH => by
      cases v with
      | none =>
          cases tgH with
          | _ => exact hH
      | some x =>
          cases tgW with
          | bot | none => exact False.elim hW
          | some | any =>
              cases tgH with
              | bot | none => exact False.elim hH
              | some | any => exact sat_replace_N0_of_natLeB t aW aH h x hW hH
  | .prod t u, (a1, a2), (b1, b2), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      exact ⟨sat_replace_N0_of_natLeB t a1 b1 h.1 v.1 hW.1 hH.1,
        sat_replace_N0_of_natLeB u a2 b2 h.2 v.2 hW.2 hH.2⟩
  | .sum t u, (tgW, a1, a2), (tgH, b1, b2), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      cases v with
      | inl x =>
          cases tgW with
          | bot | inr => exact False.elim hW
          | inl | any =>
              cases tgH with
              | bot | inr => exact False.elim hH
              | inl | any => exact sat_replace_N0_of_natLeB t a1 b1 h.1 x hW hH
      | inr x =>
          cases tgW with
          | bot | inl => exact False.elim hW
          | inr | any =>
              cases tgH with
              | bot | inl => exact False.elim hH
              | inr | any => exact sat_replace_N0_of_natLeB u a2 b2 h.2 x hW hH
  | .list t, (l1, a), (l2, b), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      exact ⟨Nat.le_trans hW.1 (NatB.le_eval h.1),
        fun x hx => sat_replace_N0_of_natLeB t a b h.2 x (hW.2 x hx) (hH.2 x hx)⟩
  | .tbl t, a, b, h, v, hW, hH =>
      fun i hi => sat_replace_N0_of_natLeB t a b h (v i) (hW i hi) (hH i hi)

private theorem sat_intArmH_bumpSendCount_var {w M N0 : ℕ} {Γ : List PT}
    (x : Var Γ intArmStateTy) (ρ : Env (embedCtx Γ))
    (h : SatW w M N0 (intArmShp true n0N) (ρ.get (embedVar x))) :
    SatW w M N0 (intArmShp true nNext) ((mapExpr (bumpSendCountIfSE (.var x))).eval ρ) := by
  dsimp only [bumpSendCountIfSE, eCaseSum, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    armSMk, armSSIdx, armSSendCount, armSNonB2, armSForged, mapExpr, Expr.eval]
  rcases hval : ρ.get (embedVar x) with a | (s | b)
  · rw [hval] at h
    exact sat_rshp_le (s1 := intArmShp true n0N) (by krfl) (v := .inl a) h
  · rw [hval] at h
    have hNext := sat_rshp_le (s1 := intArmShp true n0N) (s2 := intArmShp true nNext)
      (by krfl) (v := .inr (.inl s)) h
    exact ⟨hNext.1, Nat.le_trans (Nat.add_le_add_right (show s.2.1 ≤ 0 + 0 * 0 + 1 * N0 from h.2.1) 1)
      (by omega : 0 + 0 * 0 + 1 * N0 + 1 ≤ 1560 + 0 * 0 + 1 * N0), hNext.2.2⟩
  · rw [hval] at h
    exact sat_rshp_le (s1 := intArmShp true n0N) (by krfl) (v := .inr (.inr b)) h

private theorem encode_nat_le12 {k : ℕ} (hk : k < 31) : (BitCodec.encode k).length ≤ 12 := by
  have h1 := encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
  omega

private theorem pbLen_const {w M c : ℕ} {k : ℕ+} {bs : Bytes}
    (h : AbsVal.Sat pqBaseAbs w (PB k) (PqAuthRegimeDomain.BaseShp.toAbsVal M (.pbytes k) (bC c)) bs) :
    bs.length ≤ c := by
  have h0 := h.1
  dsimp only [PqAuthRegimeDomain.BaseShp.toAbsVal, bC, LinB.const, LinB.eval,
    PqAuthRegimeDomain.pbDom, PqAuthRegimeDomain.pqLevPred] at h0
  omega

private theorem enc_pkm_le {ik ek kct eph pqm act : Bytes} (spkId : UInt32)
    (opk? : Option UInt32) (pqId : UInt32) {c1 c2 c3 c4 c5 c6 : ℕ}
    (h1 : ik.length ≤ c1) (h2 : ek.length ≤ c2) (h3 : kct.length ≤ c3)
    (h4 : eph.length ≤ c4) (h5 : pqm.length ≤ c5) (h6 : act.length ≤ c6) :
    (BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : PreKeyMsg)).length ≤
      9 * (c1 + c2 + c3 + c4 + c5 + c6) + 250 := by
  have hu : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun _ => List.length_ofFn
  have hop : (BitCodec.encode opk?).length ≤ 33 := by
    cases opk? with
    | none => decide
    | some u =>
        change 1 + (BitCodec.encode u).length ≤ 33
        rw [hu]
  change (((BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode spkId ++
    BitCodec.encode opk? ++ BitCodec.encode pqId ++ BitCodec.encode kct) ++
    BitCodec.encode eph ++ BitCodec.encode pqm ++ BitCodec.encode act)).length ≤ _
  simp only [List.length_append, encode_bytes_len, hu]
  omega

private theorem enc_dk_le {d1 d2 d3 : Bytes} {c1 c2 c3 : ℕ}
    (h1 : d1.length ≤ c1) (h2 : d2.length ≤ c2) (h3 : d3.length ≤ c3) :
    (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3).length ≤ 9 * (c1 + c2 + c3) + 3 := by
  simp only [List.length_append, encode_bytes_len]
  omega

private theorem enc_sendTags_le {S : Setup} (t : AuthQuery S)
    {ik ek kct eph pqm act : Bytes} (spkId : UInt32) (opk? : Option UInt32) (pqId : UInt32)
    {c1 c2 c3 c4 c5 c6 : ℕ}
    (h1 : ik.length ≤ c1) (h2 : ek.length ≤ c2) (h3 : kct.length ≤ c3)
    (h4 : eph.length ≤ c4) (h5 : pqm.length ≤ c5) (h6 : act.length ≤ c6) :
    let m : preKeyMsgT.denote := ((ik, ek, spkId, opk?, pqId, kct), eph, pqm, act)
    (BitCodec.encode ((authCodec S).rdec t (.inr (.inr (.inr (.inr (.inr (.inl m)))))))).length ≤
      9 * (c1 + c2 + c3 + c4 + c5 + c6) + 262 ∧
    ∀ {d1 d2 d3 rk ck : Bytes} {cd1 cd2 cd3 crk cck : ℕ},
      d1.length ≤ cd1 → d2.length ≤ cd2 → d3.length ≤ cd3 → rk.length ≤ crk → ck.length ≤ cck →
      (BitCodec.encode ((authCodec S).rdec t
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl ((d1, d2, d3), rk, ck, m)))))))))).length ≤
        9 * (c1 + c2 + c3 + c4 + c5 + c6 + cd1 + cd2 + cd3 + crk + cck) + 270 := by
  have hm := enc_pkm_le spkId opk? pqId h1 h2 h3 h4 h5 h6
  have h5 := encode_nat_le12 (k := 5) (by decide)
  have h6' := encode_nat_le12 (k := 6) (by decide)
  refine ⟨?_, fun {d1 d2 d3 rk ck cd1 cd2 cd3 crk cck} hd1 hd2 hd3 hrk hck => ?_⟩
  · change (BitCodec.encode (5 : ℕ) ++
      BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : PreKeyMsg)).length ≤ _
    simp only [List.length_append]
    omega
  · have hdk := enc_dk_le hd1 hd2 hd3
    change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++
      BitCodec.encode d3) ++ BitCodec.encode rk ++ BitCodec.encode ck ++
      BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : PreKeyMsg)).length ≤ _
    simp only [List.length_append, encode_bytes_len] at hdk ⊢
    omega

private theorem intRespOnOutW_noDh_and_len {S : Setup} {w M idx N0 n : ℕ}
    {t : AuthQuery S} {v : (authCodec S).R.denote}
    (hv : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal M idx N0 (authCodec S).R intRespOnOutW) v) :
    NoDhSecretsAuth v ∧
      (BitCodec.encode ((authCodec S).rdec t v)).length ≤ n + 8 * 2 ^ 23 + 2048 := by
  have hPair : ∀ {k c1 c2 : ℕ} {a b : Bytes}, k < 31 → a.length ≤ c1 → b.length ≤ c2 →
      9 * (c1 + c2) + 14 ≤ n + 8 * 2 ^ 23 + 2048 →
      (BitCodec.encode k ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ n + 8 * 2 ^ 23 + 2048 :=
    fun {k c1 c2 a b} hk ha hb hle => by
      have hk' := encode_nat_le12 hk
      have ha' := encode_bytes_len a
      have hb' := encode_bytes_len b
      simp only [List.length_append]
      omega
  rcases v with ⟨⟩ | ⟨a, b⟩ | pk | ⟨a, b⟩ | ⟨ik, spkId, spk, spkSig, opk?, pqId, pqPk, pqSig⟩ |
      ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ |
      ⟨⟨d1, d2, d3⟩, rk, ck, ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩⟩ |
      ⟨⟩ | ⟨⟨d1, d2, d3⟩, rk, ck, pt⟩ | ⟨d1, d2, d3⟩ | ⟨a, b⟩ | _
  · exact ⟨trivial, (encode_nat_le12 (k := 0) (by decide)).trans (by omega)⟩
  · exact ⟨trivial, hPair (k := 1) (by decide) (pbLen_const hv.1) (pbLen_const hv.2) (by omega)⟩
  · have h1 := encode_nat_le12 (k := 2) (by decide)
    have h2 : pk.length ≤ 14563 := pbLen_const (w := w) hv
    have h3 := encode_bytes_len pk
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length ≤ _
    simp only [List.length_append]
    omega
  · exact ⟨trivial, hPair (k := 3) (by decide) (pbLen_const hv.1) (pbLen_const hv.2) (by omega)⟩
  · obtain ⟨s1, -, s2, s3, sopk, -, s4, s5⟩ := hv
    have hu : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun _ => by simp [BitCodec.encode]
    have hop : (BitCodec.encode opk?).length ≤ 9 * 14563 + 50 := by
      cases opk? with
      | none => simp [BitCodec.encode]
      | some p =>
          have hp : p.2.length ≤ 14563 := pbLen_const sopk.2
          have hpe := encode_bytes_len p.2
          change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length ≤ _
          simp only [List.length_cons, List.length_append, hu]
          omega
    have h0 := encode_nat_le12 (k := 4) (by decide)
    have h1 : ik.length ≤ 14563 := pbLen_const s1
    have h2 : spk.length ≤ 14563 := pbLen_const s2
    have h3 : spkSig.length ≤ 14563 := pbLen_const s3
    have h4 : pqPk.length ≤ 29127 := pbLen_const s4
    have h5 : pqSig.length ≤ 14563 := pbLen_const s5
    have he1 := encode_bytes_len ik
    have he2 := encode_bytes_len spk
    have he3 := encode_bytes_len spkSig
    have he4 := encode_bytes_len pqPk
    have he5 := encode_bytes_len pqSig
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode spkId ++
      BitCodec.encode spk ++ BitCodec.encode spkSig ++ BitCodec.encode opk? ++
      BitCodec.encode pqId ++ BitCodec.encode pqPk ++ BitCodec.encode pqSig)).length ≤ _
    simp only [List.length_append, hu]
    omega
  · obtain ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩ := hv
    exact ⟨trivial, (enc_sendTags_le t spkId opk? pqId (pbLen_const s1) (pbLen_const s2)
      (pbLen_const s3) (pbLen_const s4) (pbLen_const s5) (pbLen_const s6)).1.trans (by omega)⟩
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩⟩ := hv
    exact ⟨trivial, ((enc_sendTags_le t spkId opk? pqId (pbLen_const s1) (pbLen_const s2)
      (pbLen_const s3) (pbLen_const s4) (pbLen_const s5) (pbLen_const s6)).2
      (pbLen_const hd1) (pbLen_const hd2) (pbLen_const hd3) (pbLen_const hrk) (pbLen_const hck)).trans
      (by omega)⟩
  · exact ⟨trivial, (encode_nat_le12 (k := 7) (by decide)).trans (by omega)⟩
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, hpt⟩ := hv
    have hdk := enc_dk_le (pbLen_const hd1) (pbLen_const hd2) (pbLen_const hd3)
    have h0 := encode_nat_le12 (k := 8) (by decide)
    have h4 : rk.length ≤ 32 := pbLen_const hrk
    have h5 : ck.length ≤ 14563 := pbLen_const hck
    have h6 : pt.length ≤ 932067 := pbLen_const hpt
    have he4 := encode_bytes_len rk
    have he5 := encode_bytes_len ck
    have he6 := encode_bytes_len pt
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++
      BitCodec.encode d3) ++ BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pt).length ≤ _
    simp only [List.length_append] at hdk ⊢
    omega
  · obtain ⟨hd1, hd2, hd3⟩ := hv
    have hdk := enc_dk_le (pbLen_const hd1) (pbLen_const hd2) (pbLen_const hd3)
    have h0 := encode_nat_le12 (k := 9) (by decide)
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (9 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3)).length ≤ _
    simp only [List.length_append] at hdk ⊢
    omega
  · exact ⟨trivial, hPair (k := 10) (by decide) (pbLen_const hv.1) (pbLen_const hv.2) (by omega)⟩
  · exact False.elim hv

private theorem encode_rdec_le_of_intRespSendOutH {S : Setup} {w idx N0 n : ℕ}
    (hn : authWireMin ≤ n) (t : AuthQuery S) {rv : (authCodec S).R.denote}
    (hr : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal (n / 18) idx N0 (authCodec S).R (intRespSendOutH S)) rv) :
    (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n := by
  have hMin : 400000 ≤ n := le_trans (by decide : 400000 ≤ authWireMin) hn
  rcases rv with ⟨⟩ | _ | _ | _ | _ | ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ |
      ⟨⟨d1, d2, d3⟩, rk, ck, ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩⟩ |
      _ | _ | _ | _ | _
  · exact (encode_nat_le12 (k := 0) (by decide)).trans (by omega)
  all_goals try exact False.elim hr
  · obtain ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩ := hr
    exact (enc_sendTags_le t spkId opk? pqId (pbLen_const s1) (pbLen_const s2) (pbLen_const s3)
      (pbLen_const s4) (pbLen_const s5) (show act.length ≤ 32 + 1 * (n / 18) from s6.1)).1.trans
      (by omega)
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩⟩ := hr
    exact ((enc_sendTags_le t spkId opk? pqId (pbLen_const s1) (pbLen_const s2) (pbLen_const s3)
      (pbLen_const s4) (pbLen_const s5) (show act.length ≤ 32 + 1 * (n / 18) from s6.1)).2
      (pbLen_const hd1) (pbLen_const hd2) (pbLen_const hd3) (pbLen_const hrk) (pbLen_const hck)).trans
      (by omega)

private abbrev env1 {a : PT} (s : RShp (embedTy a)) : REnv [embedTy a] := .cons s .nil

private def rawHmLift1 {a b : PT} (c : Comp pqxdhOps hmI [a] b) :
    Comp pqAtomicOps pqPrfHmacIface [embedTy a] (embedTy b) :=
  mapComp tlPrfHmac c

private abbrev intBasePrim {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5 :=
  letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
    letV (.snd (.var (.succ .zero))) fun x => step mst x

private abbrev intBaseHm {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqxdhOps hmI [.prod authM5StateTy arg] RSM5 :=
  liftPrimComp (C := hmacPrfOracle) (intBasePrim step)

private abbrev intBaseC {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqAtomicOps pqPrfHmacIface [embedTy (.prod authM5StateTy arg)] (embedTy RSM5) :=
  rawHmLift1 (intBaseHm step)

private abbrev intInitTailC :
    Comp pqAtomicOps pqPrfHmacIface [embedTy (.prod .unit (.prod authM5StateTy intArmStateTy)), .unit]
      (.prod .unit intShadowStTy) :=
  .ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) emptyRoBothAvlE) (.snd (.snd .v0))))

private abbrev intRoArmBodyC (cap : ℕ) :
    Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy intShadowStTy) :=
  .bind (roM5ShadowArmC aiPrfHmac false cap (.fst .v1) .v0)
    (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))

private abbrev intRoRootArmBodyC (cap : ℕ) :
    Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy intShadowStTy) :=
  .bind (roRootM5ShadowArmC aiPrfHmac false cap (.fst .v1) .v0)
    (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1)))))

/-! ### §2a. Fast-Eval Drivers & Bundled `IntBaseCert` / `IntRoCert` Certificates -/

section FastEvalCerts
attribute [local irreducible] checkWp1 checkWp2 checkShort checkHon1 checkHon2 checkFin evalCompR
  compLoopCaps compLitsLeBI

private theorem syncBodyC_noQ (cap : ℕ) :
    compQPred (I := pqPrfHmacIface) (fun _ => false) (syncBodyC (I := pqPrfHmacIface) cap) = true := by
  rw [compQPred_eq_fast pqPrfHmacIface (fun _ => rfl)]
  krfl

private theorem compLoopCaps_mapHm_fast {Γ : List PT} {t : PT} (c : Comp pqxdhOps hmI Γ t) :
    compLoopCaps pqPrfHmacIface (mapComp tlPrfHmac c) = compLoopCapsPqAcc hmI c [] :=
  (compLoopCaps_mapHm c).trans (compLoopCapsPq_eq_acc hmI c)

private theorem compLoopCapsPqAcc_liftPrim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) (acc : List ℕ) :
    compLoopCapsPqAcc hmI (liftPrimComp (C := hmacPrfOracle) c) acc =
      compLoopCapsPqAcc pqPrimIface c acc :=
  (compLoopCapsPq_eq_acc_aux hmI _ acc).symm.trans
    ((congrArg (· ++ acc) (compLoopCapsPq_liftPrim hmacPrfOracle c)).trans
      (compLoopCapsPq_eq_acc_aux pqPrimIface c acc))

private theorem compLitsLeBI_mapHm_fast (B : ℕ) {Γ : List PT} {t : PT} (c : Comp pqxdhOps hmI Γ t) :
    compLitsLeBI pqPrfHmacIface rfl B (mapComp tlPrfHmac c) =
      compLitsLeBPqFast hmI (psampLitsLeBFast B) B c :=
  (compLitsLeBI_mapHm B c).trans (compLitsLeBPq_eq_fast hmI (psampLitsLeB_eq_fast B) B c)

private theorem compLitsLeBPqFast_liftPrim (B : ℕ) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitsLeBPqFast hmI (psampLitsLeBFast B) B (liftPrimComp (C := hmacPrfOracle) c) =
      compLitsLeBPqFast pqPrimIface (psampLitsLeBFast B) B c :=
  (compLitsLeBPq_eq_fast hmI (psampLitsLeB_eq_fast B) B _).symm.trans
    ((compLitsLeBPq_liftPrim hmacPrfOracle B c).trans
      (compLitsLeBPq_eq_fast pqPrimIface (psampLitsLeB_eq_fast B) B c))

private theorem lits_of_eq_fast {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    (h : compLitsLeBAtFast pqPrfHmacIface rfl 4096 c = true) :
    compLitsLeBI pqPrfHmacIface rfl 4096 c = true :=
  (compLitsLeBI_eq_fast pqPrfHmacIface rfl 4096 c).trans h

private theorem caps_of_eq_acc {F : AuthKindFuels} {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    {ts : List FuelTag}
    (h : compLoopCapsAtAcc pqPrfHmacIface c [] = ts.map (fuelTagRaw F)) :
    CapsOk F (compLoopCaps pqPrfHmacIface c) ts :=
  capsOk_of_rawEq ((compLoopCaps_eq_acc pqPrfHmacIface c).trans h)

private inductive HmQMode
  | dom
  | short
  | hon

private noncomputable def evalHmM (m : HmQMode) {Γ : List PT} {t : PT} (c : Comp pqxdhOps hmI Γ t)
    (ts : List FuelTag) (ε : FEnv Γ) : Option (LShp t × WorkP × List FuelTag) :=
  evalLegCompFast hmI legSmpEval
    (match m with
    | .dom => fHmQryDom
    | .short => fHmQryShort
    | .hon => fHmQryHon) true c ts ε

private noncomputable def evalPrimM (m : HmQMode) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ts : List FuelTag) (ε : FEnv Γ) :
    Option (LShp t × WorkP × List FuelTag) :=
  evalLegCompFast pqPrimIface legSmpEval
    (match m with
    | .dom => fHmPrimQryDom
    | .short => fHmPrimQryShort
    | .hon => fPrimQryHon) true c ts ε

private theorem evalHmM_step (m : HmQMode) :
    (∀ {Γ : List PT} {a b : PT} (c : Comp pqxdhOps hmI Γ a) (k : Comp pqxdhOps hmI (a :: Γ) b) ts ε,
      evalHmM m (.bind c k) ts ε =
        optB (evalHmM m c ts ε) (fun rc =>
          optB (evalHmM m k rc.2.2 (rc.1, ε)) (fun rk =>
            some (rk.1, fWorkAdd rc.2.1 rk.2.1, rk.2.2)))) ∧
    (∀ {Γ : List PT} {t : PT} (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps hmI Γ t) ts ε,
      evalHmM m (.ite b c d) ts ε =
        optB (evalLegExprFast true b ts ε) (fun rb =>
          optB (evalHmM m c rb.2.2 ε) (fun rc =>
            optB (evalHmM m d rc.2.2 ε) (fun rd =>
              match rb.1 with
              | BoolAbs.bot => some (lBot t, rb.2.1, rd.2.2)
              | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
              | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
              | BoolAbs.top => some (lJoinF t rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2))))) ∧
    (∀ {Γ : List PT} {a t : PT} (e : Expr pqxdhOps Γ (.opt a)) (n : Comp pqxdhOps hmI Γ t)
        (s : Comp pqxdhOps hmI (a :: Γ) t) ts ε,
      evalHmM m (.caseOpt e n s) ts ε =
        optB (evalLegExprFast true e ts ε) (fun re =>
          optB (evalHmM m n re.2.2 ε) (fun rn =>
            optB (evalHmM m s rn.2.2 (re.1.2, ε)) (fun rs =>
              match re.1.1 with
              | .bot => some (lBot t, re.2.1, rs.2.2)
              | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
              | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
              | .any => some (lJoinF t rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))))) ∧
    (∀ {Γ : List PT} {a b t : PT} (e : Expr pqxdhOps Γ (.sum a b)) (l : Comp pqxdhOps hmI (a :: Γ) t)
        (r : Comp pqxdhOps hmI (b :: Γ) t) ts ε,
      evalHmM m (.caseSum e l r) ts ε =
        optB (evalLegExprFast true e ts ε) (fun re =>
          optB (evalHmM m l re.2.2 (re.1.2.1, ε)) (fun rl =>
            optB (evalHmM m r rl.2.2 (re.1.2.2, ε)) (fun rr =>
              match re.1.1 with
              | .bot => some (lBot t, re.2.1, rr.2.2)
              | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
              | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
              | .any => some (lJoinF t rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))))) ∧
    (∀ {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) ts ε,
      evalHmM m (liftPrimComp (C := hmacPrfOracle) c) ts ε = evalPrimM m c ts ε) ∧
    (∀ {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) ts ε,
      evalHmM m (.ret e) ts ε = evalLegExprFast true e ts ε) := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun c ts ε => ?_, fun _ _ _ => rfl⟩
  cases m with
  | dom => exact evalLegCompFast_liftPrimComp hmacPrfOracle legSmpEval fHmQryDom true c ts ε
  | short => exact evalLegCompFast_liftPrimComp hmacPrfOracle legSmpEval fHmQryShort true c ts ε
  | hon => exact evalLegCompFast_liftPrimComp hmacPrfOracle legSmpEval fHmQryHon true c ts ε

private structure IntBaseCert (F : AuthKindFuels) (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (argShp : RShp (embedTy arg)) (ts : List FuelTag) (c0 : ℕ) : Prop where
  dom : checkWp2 intRespOnOutW (intM5StShp false nNext) c0 0 0 0
    (evalCompR pqPrfHmacIface pqHmHooksDom true ts (.cons (intM5StShp false n0N, argShp) .nil)
      (intBaseC step)) = true
  short : checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true ts
    (.cons (intM5StShp false n0N, argShp) .nil) (intBaseC step)) = true
  hon : checkHon2 (respBaseOutH S) (intM5StShp true nNext)
    (evalCompR pqPrfHmacIface pqHmHooksHonest true ts (.cons (intM5StShp true n0N, argShp) .nil)
      (intBaseC step)) = true
  caps : CapsOk F (compLoopCaps pqPrfHmacIface (intBaseC step)) ts
  lits : compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC step) = true
  c0_le : c0 ≤ 6200000000
  tags : ∀ {N0 : ℕ}, 1 ≤ N0 → TagsSmall N0 ts

private theorem mkIntBaseCert (F : AuthKindFuels) (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (argShp : RShp (embedTy arg)) (ts : List FuelTag) (c0 : ℕ)
    (hD : checkWp2L (lOfR authRespTy intRespOnOutW) (lOfR authM5StateTy (intM5StShp false nNext))
      c0 0 0 0 (evalLegCompFast pqPrimIface legSmpEval fHmPrimQryDom true (intBasePrim step)
        ts (lOfR (.prod authM5StateTy arg) (intM5StShp false n0N, argShp), ())) = true)
    (hS : checkShortL (evalLegCompFast pqPrimIface legSmpEval fHmPrimQryShort true (intBasePrim step)
        ts (lOfR (.prod authM5StateTy arg) (intM5StShp false n0N, argShp), ())) = true)
    (hH : checkHon2L (lOfR authRespTy (respBaseOutH S)) (lOfR authM5StateTy (intM5StShp true nNext))
        (evalLegCompFast pqPrimIface legSmpEval fPrimQryHon true (intBasePrim step)
          ts (lOfR (.prod authM5StateTy arg) (intM5StShp true n0N, argShp), ())) = true)
    (hC : compLoopCapsPqAcc pqPrimIface (intBasePrim step) [] = ts.map (fuelTagRaw F))
    (hL : compLitsLeBPqFast pqPrimIface (psampLitsLeBFast 4096) 4096 (intBasePrim step) = true)
    (hc0 : c0 ≤ 6200000000) (hT : ∀ {N0 : ℕ}, 1 ≤ N0 → TagsSmall N0 ts) :
    IntBaseCert F S step argShp ts c0 :=
  { dom :=
      (congrArg (checkWp2 intRespOnOutW (intM5StShp false nNext) c0 0 0 0)
        (evalCompR_mapHm_fast_dom (intBaseHm step) ts (intM5StShp false n0N, argShp))).trans
        ((checkWp2_map_toR _ _ _ _ _ _ _).trans
          ((congrArg (checkWp2L (lOfR authRespTy intRespOnOutW)
              (lOfR authM5StateTy (intM5StShp false nNext)) c0 0 0 0)
            (evalLegCompFast_liftPrimComp hmacPrfOracle legSmpEval fHmQryDom true
              (intBasePrim step) ts _)).trans hD))
    short :=
      (congrArg checkShort
        (evalCompR_mapHm_fast_short (intBaseHm step) ts (intM5StShp false n0N, argShp))).trans
        ((checkShort_map_toR _).trans
          ((congrArg checkShortL
            (evalLegCompFast_liftPrimComp hmacPrfOracle legSmpEval fHmQryShort true
              (intBasePrim step) ts _)).trans hS))
    hon :=
      (congrArg (checkHon2 (respBaseOutH S) (intM5StShp true nNext))
        (evalCompR_mapHm_fast_hon (intBaseHm step) ts (intM5StShp true n0N, argShp))).trans
        ((checkHon2_map_toR _ _ _).trans
          ((congrArg (checkHon2L (lOfR authRespTy (respBaseOutH S))
              (lOfR authM5StateTy (intM5StShp true nNext)))
            (evalLegCompFast_liftPrimComp hmacPrfOracle legSmpEval fHmQryHon true
              (intBasePrim step) ts _)).trans hH))
    caps := capsOk_of_rawEq ((compLoopCaps_mapHm_fast _).trans ((compLoopCapsPqAcc_liftPrim _ []).trans hC))
    lits := (compLitsLeBI_mapHm_fast 4096 _).trans ((compLitsLeBPqFast_liftPrim 4096 _).trans hL)
    c0_le := hc0
    tags := hT }

private theorem intBaseCert_initPrin (F : AuthKindFuels) (S : Setup) :
    IntBaseCert F S (fun mst u => m5InitPrin1KeyB false F.K_on mst u) n0N [o1] 20000000 :=
  mkIntBaseCert F S (fun mst u => m5InitPrin1KeyB false F.K_on mst u) n0N [o1] 20000000
    (by krfl) (by krfl) (by krfl) (by krfl) (by krfl)
    (by decide) (fun h => tagsSmall_std h [o1] (by simp))

private theorem intBaseCert_corrupt (F : AuthKindFuels) (S : Setup) :
    IntBaseCert F S (fun mst u => m5CorruptB false F.K_on mst u) n0N [o1, o1] 1000000 :=
  mkIntBaseCert F S (fun mst u => m5CorruptB false F.K_on mst u) n0N [o1, o1] 1000000
    (by krfl) (by krfl) (by krfl) (by krfl) (by krfl)
    (by decide) (fun h => tagsSmall_std h [o1, o1] (by simp))

private theorem intBaseCert_genSpk (F : AuthKindFuels) (S : Setup) :
    IntBaseCert F S (fun mst x => m5GenSpkB false F.K_on mst x) (n0N, n0N) [o1, o1] 85000000 :=
  mkIntBaseCert F S (fun mst x => m5GenSpkB false F.K_on mst x) (n0N, n0N) [o1, o1] 85000000
    (by krfl) (by krfl) (by krfl) (by krfl) (by krfl)
    (by decide) (fun h => tagsSmall_std h [o1, o1] (by simp))

private theorem intBaseCert_genOpk (F : AuthKindFuels) (S : Setup) :
    IntBaseCert F S (fun mst x => m5GenOpkB false F.K_on mst x) (n0N, (n0N, n0N)) [o1] 20000000 :=
  mkIntBaseCert F S (fun mst x => m5GenOpkB false F.K_on mst x) (n0N, (n0N, n0N)) [o1] 20000000
    (by krfl) (by krfl) (by krfl) (by krfl) (by krfl)
    (by decide) (fun h => tagsSmall_std h [o1] (by simp))

private theorem intBaseCert_register (F : AuthKindFuels) (S : Setup) :
    IntBaseCert F S (fun mst sk => m5RegisterB false mst sk) bMaxM [] 80000000 :=
  mkIntBaseCert F S (fun mst sk => m5RegisterB false mst sk) bMaxM [] 80000000
    (by krfl) (by krfl) (by krfl) (by krfl) (by krfl)
    (by decide) (fun _ => trivial)

private theorem intBaseCerts (F : AuthKindFuels) (S : Setup) :
    IntBaseCert F S (fun mst u => m5InitPrin1KeyB false F.K_on mst u) n0N [o1] 20000000 ∧
    IntBaseCert F S (fun mst u => m5CorruptB false F.K_on mst u) n0N [o1, o1] 1000000 ∧
    IntBaseCert F S (fun mst x => m5GenSpkB false F.K_on mst x) (n0N, n0N) [o1, o1] 85000000 ∧
    IntBaseCert F S (fun mst x => m5GenOpkB false F.K_on mst x) (n0N, (n0N, n0N)) [o1] 20000000 ∧
    IntBaseCert F S (fun mst sk => m5RegisterB false mst sk) bMaxM [] 80000000 :=
  ⟨intBaseCert_initPrin F S, intBaseCert_corrupt F S, intBaseCert_genSpk F S,
   intBaseCert_genOpk F S, intBaseCert_register F S⟩

private structure IntRoCert (F : AuthKindFuels) (S : Setup) {a : Ty pqAtomicSig}
    (argS : RShp a) (body : Comp pqAtomicOps pqPrfHmacIface [a, intShadowStTy, (authCodec S).Q]
      (.prod authRespAtomicTy intShadowStTy)) : Prop where
  dom : checkWp2 respOffOutW ((intM5StShp false nNext, roBothAvlShpW nNext), intArmShp false nNext)
    600000 0 0 15000000
    (evalCompR pqPrfHmacIface pqHmHooksDom true [cK, cK]
      (.cons argS (.cons ((intM5StShp false n0N, roBothAvlShpW n0N), intArmShp false n0N)
        (.cons (authQueryOffShpC S) .nil))) body) = true
  hon : checkHon2 (respBaseOutH S) ((intM5StShp true nNext, roBothAvlShpW nNext), intArmShp true nNext)
    (evalCompR pqPrfHmacIface pqHmHooksHonest true [cK, cK]
      (.cons argS (.cons ((intM5StShp true n0N, roBothAvlShpW n0N), intArmShp true n0N)
        (.cons (authQueryOffShpC S) .nil))) body) = true
  caps : CapsOk F (compLoopCaps pqPrfHmacIface body) [cK, cK]
  lits : compLitsLeBI pqPrfHmacIface rfl 4096 body = true

private theorem intRoCert_arm_dom (F : AuthKindFuels) (S : Setup) :
    checkWp2 respOffOutW ((intM5StShp false nNext, roBothAvlShpW nNext), intArmShp false nNext)
      600000 0 0 15000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true [cK, cK]
        (.cons bMaxM (.cons ((intM5StShp false n0N, roBothAvlShpW n0N), intArmShp false n0N)
          (.cons (authQueryOffShpC S) .nil))) (intRoArmBodyC F.K_cap)) = true :=
  checkWp2_at_of_fast pqPrfHmacIface pqHmHooksDom authAtomicSmpEval (fun _ _ => rfl)
    (intRoArmBodyC F.K_cap) [cK, cK] _ _ _ 600000 0 0 15000000 (by krfl)

private theorem intRoCert_arm_hon (F : AuthKindFuels) (S : Setup) :
    checkHon2 (respBaseOutH S) ((intM5StShp true nNext, roBothAvlShpW nNext), intArmShp true nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [cK, cK]
        (.cons bMaxM (.cons ((intM5StShp true n0N, roBothAvlShpW n0N), intArmShp true n0N)
          (.cons (authQueryOffShpC S) .nil))) (intRoArmBodyC F.K_cap)) = true :=
  checkHon2_at_of_fast pqPrfHmacIface pqHmHooksHonest authAtomicSmpEval (fun _ _ => rfl)
    (intRoArmBodyC F.K_cap) [cK, cK] _ _ _ (by krfl)

private theorem intRoCert_root_dom (F : AuthKindFuels) (S : Setup) :
    checkWp2 respOffOutW ((intM5StShp false nNext, roBothAvlShpW nNext), intArmShp false nNext)
      600000 0 0 15000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true [cK, cK]
        (.cons (bMaxM, bMaxM) (.cons ((intM5StShp false n0N, roBothAvlShpW n0N), intArmShp false n0N)
          (.cons (authQueryOffShpC S) .nil))) (intRoRootArmBodyC F.K_cap)) = true :=
  checkWp2_at_of_fast pqPrfHmacIface pqHmHooksDom authAtomicSmpEval (fun _ _ => rfl)
    (intRoRootArmBodyC F.K_cap) [cK, cK] _ _ _ 600000 0 0 15000000 (by krfl)

private theorem intRoCert_root_hon (F : AuthKindFuels) (S : Setup) :
    checkHon2 (respBaseOutH S) ((intM5StShp true nNext, roBothAvlShpW nNext), intArmShp true nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [cK, cK]
        (.cons (bMaxM, bMaxM) (.cons ((intM5StShp true n0N, roBothAvlShpW n0N), intArmShp true n0N)
          (.cons (authQueryOffShpC S) .nil))) (intRoRootArmBodyC F.K_cap)) = true :=
  checkHon2_at_of_fast pqPrfHmacIface pqHmHooksHonest authAtomicSmpEval (fun _ _ => rfl)
    (intRoRootArmBodyC F.K_cap) [cK, cK] _ _ _ (by krfl)

private theorem intRoCerts (F : AuthKindFuels) (S : Setup) :
    IntRoCert F S bMaxM (intRoArmBodyC F.K_cap) ∧
    IntRoCert F S (bMaxM, bMaxM) (intRoRootArmBodyC F.K_cap) :=
  ⟨{ dom := intRoCert_arm_dom F S
     hon := intRoCert_arm_hon F S
     caps := caps_of_eq_acc (intRoArmBodyC F.K_cap) (by krfl)
     lits := lits_of_eq_fast (intRoArmBodyC F.K_cap) (by krfl) },
   { dom := intRoCert_root_dom F S
     hon := intRoCert_root_hon F S
     caps := caps_of_eq_acc (intRoRootArmBodyC F.K_cap) (by krfl)
     lits := lits_of_eq_fast (intRoRootArmBodyC F.K_cap) (by krfl) }⟩

private theorem eval_intMisc_initLeg_dom (S : Setup) (b : QueryBudget) :
    checkWp1 ((), (intM5StShp false n0N, intArmShp false n0N)) 100 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true [] (.cons () .nil)
        (rawHmLift1 (m5IntInitLegC S b))) = true :=
  checkWp1_mapHm_dom (m5IntInitLegC S b) [] () _ 100 0 0 0 (by krfl)

private theorem eval_intMisc_initLeg_hon (S : Setup) (b : QueryBudget) :
    checkHon1 ((), (intM5StShp true n0N, intArmShp true n0N))
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [] (.cons () .nil)
        (rawHmLift1 (m5IntInitLegC S b))) = true :=
  checkHon1_mapHm_hon (m5IntInitLegC S b) [] () _ (by krfl)

private theorem eval_intMisc_initTail_dom :
    checkWp1 ((), ((intM5StShp false n0N, roBothAvlShpW n0N), intArmShp false n0N)) 700000 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true []
        (.cons ((), (intM5StShp false n0N, intArmShp false n0N)) (.cons () .nil)) intInitTailC) = true :=
  checkWp1_at_of_fast pqPrfHmacIface pqHmHooksDom authAtomicSmpEval (fun _ _ => rfl)
    intInitTailC [] _ _ 700000 0 0 0 (by krfl)

private theorem eval_intMisc_initTail_hon :
    checkHon1 ((), ((intM5StShp true n0N, roBothAvlShpW n0N), intArmShp true n0N))
      (evalCompR pqPrfHmacIface pqHmHooksHonest true []
        (.cons ((), (intM5StShp true n0N, intArmShp true n0N)) (.cons () .nil)) intInitTailC) = true :=
  checkHon1_at_of_fast pqPrfHmacIface pqHmHooksHonest authAtomicSmpEval (fun _ _ => rfl)
    intInitTailC [] _ _ (by krfl)

private theorem eval_intMisc_fin (F : AuthKindFuels) :
    checkFin 0 400000000 10000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true tsFin (.cons (intArmShp false n0N) .nil)
        (rawHmLift1 (m5IntFinishLegC F.K_on))) = true :=
  checkFin_mapHm_dom (m5IntFinishLegC F.K_on) tsFin _ 0 400000000 10000000 (by krfl)

private theorem eval_intMisc_sync_fast (F : AuthKindFuels) (qry) :
    checkWp1A (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalAtCompFast pqPrfHmacIface authAtomicSmpEval qry true (syncBodyC (I := pqPrfHmacIface) F.K_cap) tsSync
        (fAtEnvOfREnv (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil))) = true := by krfl

private theorem eval_intMisc_sync_dom (F : AuthKindFuels) :
    checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) F.K_cap)) = true :=
  checkWp1_at_of_fast pqPrfHmacIface pqHmHooksDom authAtomicSmpEval (fun _ _ => rfl)
    (syncBodyC (I := pqPrfHmacIface) F.K_cap) tsSync _ _ 1000000 0 0 25000000 (eval_intMisc_sync_fast F _)

private theorem eval_intMisc_sync_hon (F : AuthKindFuels) :
    checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface pqHmHooksHonest true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) F.K_cap)) = true :=
  checkWp1_at_of_fast pqPrfHmacIface pqHmHooksHonest authAtomicSmpEval (fun _ _ => rfl)
    (syncBodyC (I := pqPrfHmacIface) F.K_cap) tsSync _ _ 1000000 0 0 25000000 (eval_intMisc_sync_fast F _)

private theorem eval_intMisc (S : Setup) (b : QueryBudget) (F : AuthKindFuels) :
    checkWp1 ((), (intM5StShp false n0N, intArmShp false n0N)) 100 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true [] (.cons () .nil)
        (rawHmLift1 (m5IntInitLegC S b))) = true ∧
    checkHon1 ((), (intM5StShp true n0N, intArmShp true n0N))
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [] (.cons () .nil)
        (rawHmLift1 (m5IntInitLegC S b))) = true ∧
    checkWp1 ((), ((intM5StShp false n0N, roBothAvlShpW n0N), intArmShp false n0N)) 700000 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true []
        (.cons ((), (intM5StShp false n0N, intArmShp false n0N)) (.cons () .nil)) intInitTailC) = true ∧
    checkHon1 ((), ((intM5StShp true n0N, roBothAvlShpW n0N), intArmShp true n0N))
      (evalCompR pqPrfHmacIface pqHmHooksHonest true []
        (.cons ((), (intM5StShp true n0N, intArmShp true n0N)) (.cons () .nil)) intInitTailC) = true ∧
    checkFin 0 400000000 10000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true tsFin (.cons (intArmShp false n0N) .nil)
        (rawHmLift1 (m5IntFinishLegC F.K_on))) = true ∧
    checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) F.K_cap)) = true ∧
    checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface pqHmHooksHonest true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) F.K_cap)) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 intInitTailC = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (syncBodyC (I := pqPrfHmacIface) F.K_cap) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (rawHmLift1 (m5IntFinishLegC F.K_on)) = true ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (syncBodyC (I := pqPrfHmacIface) F.K_cap)) tsSync ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntFinishLegC F.K_on))) tsFin :=
  ⟨eval_intMisc_initLeg_dom S b,
   eval_intMisc_initLeg_hon S b,
   eval_intMisc_initTail_dom,
   eval_intMisc_initTail_hon,
   eval_intMisc_fin F,
   eval_intMisc_sync_dom F,
   eval_intMisc_sync_hon F,
   lits_of_eq_fast intInitTailC (by krfl),
   lits_of_eq_fast (syncBodyC (I := pqPrfHmacIface) F.K_cap) (by krfl),
   (compLitsLeBI_mapHm_fast 4096 (m5IntFinishLegC F.K_on)).trans (by krfl),
   caps_of_eq_acc (syncBodyC (I := pqPrfHmacIface) F.K_cap) (by krfl),
   capsOk_of_rawEq ((compLoopCaps_mapHm_fast (m5IntFinishLegC F.K_on)).trans (by krfl))⟩

private theorem evalHmM_to_fast {a b : PT} (m : HmQMode) (c : Comp pqxdhOps hmI [a] b)
    (ts : List FuelTag) (P : Option (LShp b × WorkP × List FuelTag) → Bool) (s : RShp (embedTy a))
    (hEq : RShp (embedTy a) = LShp a)
    (h : P (evalHmM m c ts (cast hEq s, ())) = true) :
    P (evalLegCompFast hmI legSmpEval
      (match m with
      | .dom => fHmQryDom
      | .short => fHmQryShort
      | .hon => fHmQryHon) true c ts (lOfR a s, ())) = true := by
  rw [lOfR_id s hEq]
  cases m with
  | dom => exact h
  | short => exact h
  | hon => exact h

private abbrev IntSendDomP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkWp1 (t := embedTy RSIntArmH)
    (((intRespOnOutW, intM5StShp false nNext), intArmShp false nNext), intIdealShp false nNext)
    6180000000 150000000 250000 0
    (evalCompR pqPrfHmacIface pqHmHooksDom true tsSend
      (env1 ((((intM5StShp false n0N, intArmShp false n0N), sendShW), intIdealShp false n0N)))
      (rawHmLift1 (m5IntSendHC S F opk))) = true

private abbrev IntSendShortP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true tsSend
    (env1 ((((intM5StShp false n0N, intArmShp false n0N), sendShW), intIdealShp false n0N)))
    (rawHmLift1 (m5IntSendHC S F opk))) = true

private abbrev IntSendHonP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkHon1 (t := embedTy RSIntArmH)
    (((intRespSendOutH S, intM5StShp true nNext), intArmShp true nNext), intIdealShp true nNext)
    (evalCompR pqPrfHmacIface pqHmHooksHonest true tsSend
      (env1 ((((intM5StShp true n0N, intArmShp true n0N), sendShH), intIdealShp true n0N)))
      (rawHmLift1 (m5IntSendHC S F opk))) = true

private abbrev IntSendLitsP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  compLitsLeBI pqPrfHmacIface rfl 4096 (rawHmLift1 (m5IntSendHC S F opk)) = true

private abbrev IntSendCapsP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  CapsOk F (compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntSendHC S F opk))) tsSend

private theorem evalHmM_let0 {Γ : List PT} {a b : PT} (m : HmQMode)
    {e : Expr pqxdhOps Γ a} {k : Comp pqxdhOps hmI (a :: Γ) b}
    {ts : List FuelTag} {ε : FEnv Γ} (ra : LShp a)
    (he : evalLegExprFast true e ts ε = some (ra, WorkP.zero, ts))
    {rhs : Option (LShp b × WorkP × List FuelTag)}
    (hk : evalHmM m k ts (ra, ε) = rhs) :
    evalHmM m (.bind (.ret e) k) ts ε = rhs := by
  change optB (evalLegExprFast true e ts ε) (fun ra =>
    optB (evalHmM m k ra.2.2 (ra.1, ε)) (fun rk => some (rk.1, fWorkAdd ra.2.1 rk.2.1, rk.2.2))) = rhs
  rw [he]; dsimp only [optB]; rw [hk]
  rcases rhs with _ | ⟨x, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩, ts'⟩
  · rfl
  · change some (x, WorkP.mk (0 + w1) (0 + w2) (0 + w3) (0 + w4) (0 + w5)
      (0 + w6) (0 + w7) (0 + w8) (0 + w9), ts') = _
    simp only [Nat.zero_add]

private theorem optB_congr {α β : Type} {o1 o2 : Option α} {f1 f2 : α → Option β}
    (ho : o1 = o2) (hf : ∀ a, f1 a = f2 a) : optB o1 f1 = optB o2 f2 := by
  subst ho; cases o1 with | none => rfl | some a => exact hf a

private abbrev intSendCtx5 : List PT :=
  [preKeyBundleTy, idealShadowTy, sendQTy, intArmStateTy, authM5StateTy,
   .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]

private theorem eval_intSend_strip (m : HmQMode) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (ts : List FuelTag) (mstS : LShp authM5StateTy) (armS : LShp intArmStateTy)
    (xS : LShp sendQTy) (shS : LShp idealShadowTy) :
    evalHmM m (m5IntSendHC S F opk) ts ((((mstS, armS), xS), shS), ()) =
      let ε5 : FEnv intSendCtx5 := (xS.2.2.1, shS, xS, armS, mstS, (((mstS, armS), xS), shS), ())
      optB (evalLegExprFast true
          (if opk then .not (isSomeE (pkbOpkB? (v (Γ := intSendCtx5) (Δ := intSendCtx5) .zero)))
           else isSomeE (pkbOpkB? (v (Γ := intSendCtx5) (Δ := intSendCtx5) .zero))) ts ε5) fun rb =>
        optB (evalHmM m (.ret (.pair (.pair (.pair aNone
            (v (Γ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]) (Δ := intSendCtx5) .zero))
            (bumpSendCountIfSE (v (Γ := [intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]) (Δ := intSendCtx5) .zero)))
            (v (Γ := [idealShadowTy, sendQTy, intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]) (Δ := intSendCtx5) .zero))) rb.2.2 ε5) fun rc =>
          optB (optB (evalPrimM m (prepareAuthM5SendHC false S F.K_on F.K_ro opk (.bool false)
              (Γ₁ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy])
              (Γ₂ := [sendQTy, intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy])
              (Δ := intSendCtx5) .zero .zero) rc.2.2 ε5) fun rp =>
            optB (optB (evalLegExprFast true (.var .zero : Expr pqxdhOps (.opt preparedM5SendTy :: intSendCtx5) (.opt preparedM5SendTy)) rp.2.2 (rp.1, ε5)) fun re =>
              optB (evalHmM m (.ret (.pair (.pair (.pair aNone
                  (v (Γ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]) (Δ := .opt preparedM5SendTy :: intSendCtx5) .zero))
                  (bumpSendCountIfSE (v (Γ := [intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]) (Δ := .opt preparedM5SendTy :: intSendCtx5) .zero)))
                  (v (Γ := [idealShadowTy, sendQTy, intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]) (Δ := .opt preparedM5SendTy :: intSendCtx5) .zero))) re.2.2 (rp.1, ε5)) fun rn =>
                optB (optB (evalLegExprFast true (v (Γ := [intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy]) (Δ := preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5) .zero) rn.2.2 (re.1.2, rp.1, ε5)) fun rsum1 =>
                  optB (evalHmM m (.bind (m5IntASendTailHC F.K_on
                      (Γ₁ := preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5)
                      (Γ₂ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy])
                      (Γ₃ := armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5)
                      (Γ₄ := [idealShadowTy, sendQTy, intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy])
                      (Δ := armAStTy :: preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5) .zero .zero .zero .zero)
                      (.ret (.pair (.pair (.fst (.fst (.var .zero))) (.inl (.snd (.fst (.var .zero))))) (.snd (.var .zero)))))
                    rsum1.2.2 (rsum1.1.2.1, re.1.2, rp.1, ε5)) fun rl1 =>
                    optB (optB (evalLegExprFast true (.var .zero : Expr pqxdhOps ((.sum armSStTy armBStTy) :: preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5) (.sum armSStTy armBStTy)) rl1.2.2 (rsum1.1.2.2, re.1.2, rp.1, ε5)) fun rsum2 =>
                      optB (evalHmM m (.bind (m5IntSSendTailHC
                          (Γ₁ := preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5)
                          (Γ₂ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy])
                          (Γ₃ := armSStTy :: (.sum armSStTy armBStTy) :: preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5)
                          (Γ₄ := [idealShadowTy, sendQTy, intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy])
                          (Δ := armSStTy :: (.sum armSStTy armBStTy) :: preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5) .zero .zero .zero .zero)
                          (.ret (.pair (.pair (.fst (.fst (.var .zero))) (.inr (.inl (.snd (.fst (.var .zero)))))) (.snd (.var .zero)))))
                        rsum2.2.2 (rsum2.1.2.1, rsum1.1.2.2, re.1.2, rp.1, ε5)) fun rl2 =>
                        optB (optB (evalPrimM m (m5IntBSendTailHC
                            (Γ₁ := preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5)
                            (Γ₂ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy])
                            (Γ₃ := armBStTy :: (.sum armSStTy armBStTy) :: preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5)
                            (Γ₄ := [idealShadowTy, sendQTy, intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy])
                            (Δ := armBStTy :: (.sum armSStTy armBStTy) :: preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5) .zero .zero .zero .zero)
                          rl2.2.2 (rsum2.1.2.2, rsum1.1.2.2, re.1.2, rp.1, ε5)) fun rbTail =>
                          optB (evalHmM m (Γ := (.prod (.prod RSM5 armBStTy) idealShadowTy) :: armBStTy :: (.sum armSStTy armBStTy) :: preparedM5SendTy :: .opt preparedM5SendTy :: intSendCtx5)
                              (.ret (.pair (.pair (.fst (.fst (.var .zero))) (.inr (.inr (.snd (.fst (.var .zero)))))) (.snd (.var .zero))))
                            rbTail.2.2 (rbTail.1, rsum2.1.2.2, rsum1.1.2.2, re.1.2, rp.1, ε5)) fun rbOut =>
                            some (rbOut.1, fWorkAdd rbTail.2.1 rbOut.2.1, rbOut.2.2)) fun rr2 =>
                          match rsum2.1.1 with
                          | .bot => some (lBot _, rsum2.2.1, rr2.2.2)
                          | .inl => some (rl2.1, fWorkAdd rsum2.2.1 rl2.2.1, rr2.2.2)
                          | .inr => some (rr2.1, fWorkAdd rsum2.2.1 rr2.2.1, rr2.2.2)
                          | .any => some (lJoinF _ rl2.1 rr2.1, fWorkAdd rsum2.2.1 (fWorkJoin rl2.2.1 rr2.2.1), rr2.2.2)) fun rr1 =>
                      match rsum1.1.1 with
                      | .bot => some (lBot _, rsum1.2.1, rr1.2.2)
                      | .inl => some (rl1.1, fWorkAdd rsum1.2.1 rl1.2.1, rr1.2.2)
                      | .inr => some (rr1.1, fWorkAdd rsum1.2.1 rr1.2.1, rr1.2.2)
                      | .any => some (lJoinF _ rl1.1 rr1.1, fWorkAdd rsum1.2.1 (fWorkJoin rl1.2.1 rr1.2.1), rr1.2.2)) fun rs =>
                  match re.1.1 with
                  | .bot => some (lBot _, re.2.1, rs.2.2)
                  | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
                  | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
                  | .any => some (lJoinF _ rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2)) fun rk =>
              some (rk.1, fWorkAdd rp.2.1 rk.2.1, rk.2.2)) fun rd =>
            match rb.1 with
            | BoolAbs.bot => some (lBot _, rb.2.1, rd.2.2)
            | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
            | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
            | BoolAbs.top => some (lJoinF _ rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2) := by
  unfold m5IntSendHC
  dsimp only [letV, bindV, caseOptV, caseSumV]
  refine evalHmM_let0 m mstS rfl <| evalHmM_let0 m armS rfl <| evalHmM_let0 m xS rfl <|
    evalHmM_let0 m shS rfl <| evalHmM_let0 m xS.2.2.1 rfl <| ?_
  rw [(evalHmM_step m).2.1]
  refine optB_congr rfl fun rb => optB_congr rfl fun rc => optB_congr ?_ fun rd => rfl
  rw [(evalHmM_step m).1]
  refine optB_congr ((evalHmM_step m).2.2.2.2.1 _ _ _) fun rp => optB_congr ?_ fun rk => rfl
  rw [(evalHmM_step m).2.2.1]
  refine optB_congr rfl fun re => optB_congr rfl fun rn => optB_congr ?_ fun rs => rfl
  rw [(evalHmM_step m).2.2.2.1]
  refine optB_congr rfl fun rsum1 => optB_congr rfl fun rl1 => optB_congr ?_ fun rr1 => rfl
  rw [(evalHmM_step m).2.2.2.1]
  refine optB_congr rfl fun rsum2 => optB_congr rfl fun rl2 => optB_congr ?_ fun rr2 => rfl
  rw [(evalHmM_step m).1]
  exact optB_congr ((evalHmM_step m).2.2.2.2.1 _ _ _) fun _ => rfl

private abbrev intRecvCtx4 : List PT :=
  [idealShadowTy, recvQTy, intArmStateTy, authM5StateTy,
   .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy]

private theorem eval_intRecv_strip (m : HmQMode) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (ts : List FuelTag) (mstS : LShp authM5StateTy) (armS : LShp intArmStateTy)
    (xS : LShp recvQTy) (shS : LShp idealShadowTy) :
    evalHmM m (m5IntRecvHC S F opk) ts ((((mstS, armS), xS), shS), ()) =
      let ε4 : FEnv intRecvCtx4 := (shS, xS, armS, mstS, (((mstS, armS), xS), shS), ())
      optB (evalPrimM m (prepareAuthM5RecvHC false S F.K_on opk
          (Γ₁ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy])
          (Γ₂ := [recvQTy, intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy])
          (Γ₃ := intRecvCtx4)
          (Δ := intRecvCtx4) .zero .zero .zero) ts ε4) fun rp =>
        optB (optB (evalLegExprFast true (.var .zero : Expr pqxdhOps (.opt preparedM5RecvTy :: intRecvCtx4) (.opt preparedM5RecvTy)) rp.2.2 (rp.1, ε4)) fun re =>
          optB (evalHmM m (.ret (.pair (.pair aNone
              (v (Γ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy]) (Δ := .opt preparedM5RecvTy :: intRecvCtx4) .zero))
              (v (Γ := [intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy]) (Δ := .opt preparedM5RecvTy :: intRecvCtx4) .zero))) re.2.2 (rp.1, ε4)) fun rn =>
            optB (optB (optB (evalLegExprFast true (v (Γ := [intArmStateTy, authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy]) (Δ := preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero) rn.2.2 (re.1.2, rp.1, ε4)) fun rsum1 =>
              optB (optB (evalPrimM m (m5IntARecvSchedC F.K_on F.K_ro
                  (Γ₁ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy])
                  (Γ₂ := preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                  (Γ₃ := armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                  (Δ := armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero .zero .zero)
                rsum1.2.2 (rsum1.1.2.1, re.1.2, rp.1, ε4)) fun rA =>
                optB (evalHmM m (Γ := (.prod m5RecvSchedResTy armAStTy) :: armAStTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                    (.ret (.pair (.fst (.var .zero)) (.inl (.snd (.var .zero)))))
                  rA.2.2 (rA.1, rsum1.1.2.1, re.1.2, rp.1, ε4)) fun rAOut =>
                  some (rAOut.1, fWorkAdd rA.2.1 rAOut.2.1, rAOut.2.2)) fun rl1 =>
                optB (optB (evalLegExprFast true (.var .zero : Expr pqxdhOps ((.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) (.sum armSStTy armBStTy)) rl1.2.2 (rsum1.1.2.2, re.1.2, rp.1, ε4)) fun rsum2 =>
                  optB (optB (evalPrimM m (m5IntSRecvSchedC F.K_on F.K_ro
                      (Γ₁ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy])
                      (Γ₂ := preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                      (Γ₃ := armSStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                      (Δ := armSStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero .zero .zero)
                    rsum2.2.2 (rsum2.1.2.1, rsum1.1.2.2, re.1.2, rp.1, ε4)) fun rS =>
                    optB (evalHmM m (Γ := (.prod m5RecvSchedResTy armSStTy) :: armSStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                        (.ret (.pair (.fst (.var .zero)) (.inr (.inl (.snd (.var .zero))))))
                      rS.2.2 (rS.1, rsum2.1.2.1, rsum1.1.2.2, re.1.2, rp.1, ε4)) fun rSOut =>
                      some (rSOut.1, fWorkAdd rS.2.1 rSOut.2.1, rSOut.2.2)) fun rl2 =>
                    optB (optB (optB (evalPrimM m (m5IntBRecvPreC F.K_on F.K_ro
                        (Γ₁ := [authM5StateTy, .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy])
                        (Γ₂ := preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                        (Γ₃ := armBStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                        (Δ := armBStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero .zero .zero)
                      rl2.2.2 (rsum2.1.2.2, rsum1.1.2.2, re.1.2, rp.1, ε4)) fun rBPre =>
                      optB (evalHmM m
                          (Γ := (.prod m5RecvSchedResTy (.prod (.list (_root_.SignalPqxdh.LegacyCosted.B 32)) (.opt mkKeyTy))) :: armBStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                          (caseOptV (.snd (.snd (.var .zero)))
                            (.ret (.pair (.fst (.var .zero))
                              (armBMk (armBJmk (v (Γ := armBStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero))
                                (.fst (.snd (.var .zero)))
                                (armBBornMk (v (Γ := armBStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero))
                                (armBTargetMk? (v (Γ := armBStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero))
                                (armBForged (v (Γ := armBStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero)))))
                            fun mkK =>
                              bindV (m5IntBTagChalC F.K_on
                                (.zero : Var (armBStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) armBStTy)
                                (v mkK)
                                (pmrAd (v (Γ := preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero))
                                (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmAeadCt (pmrMsg (v (Γ := preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero)))) fun bSt' =>
                              .ret (.pair (.fst (v (Γ := (.prod m5RecvSchedResTy (.prod (.list (_root_.SignalPqxdh.LegacyCosted.B 32)) (.opt mkKeyTy))) :: armBStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero)) (v bSt')))
                        rBPre.2.2 (rBPre.1, rsum2.1.2.2, rsum1.1.2.2, re.1.2, rp.1, ε4)) fun rBPost =>
                        some (rBPost.1, fWorkAdd rBPre.2.1 rBPost.2.1, rBPost.2.2)) fun rB =>
                      optB (evalHmM m (Γ := (.prod m5RecvSchedResTy armBStTy) :: armBStTy :: (.sum armSStTy armBStTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                          (.ret (.pair (.fst (.var .zero)) (.inr (.inr (.snd (.var .zero))))))
                        rB.2.2 (rB.1, rsum2.1.2.2, rsum1.1.2.2, re.1.2, rp.1, ε4)) fun rBOut =>
                        some (rBOut.1, fWorkAdd rB.2.1 rBOut.2.1, rBOut.2.2)) fun rr2 =>
                      match rsum2.1.1 with
                      | .bot => some (lBot _, rsum2.2.1, rr2.2.2)
                      | .inl => some (rl2.1, fWorkAdd rsum2.2.1 rl2.2.1, rr2.2.2)
                      | .inr => some (rr2.1, fWorkAdd rsum2.2.1 rr2.2.1, rr2.2.2)
                      | .any => some (lJoinF _ rl2.1 rr2.1, fWorkAdd rsum2.2.1 (fWorkJoin rl2.2.1 rr2.2.1), rr2.2.2)) fun rr1 =>
                  match rsum1.1.1 with
                  | .bot => some (lBot _, rsum1.2.1, rr1.2.2)
                  | .inl => some (rl1.1, fWorkAdd rsum1.2.1 rl1.2.1, rr1.2.2)
                  | .inr => some (rr1.1, fWorkAdd rsum1.2.1 rr1.2.1, rr1.2.2)
                  | .any => some (lJoinF _ rl1.1 rr1.1, fWorkAdd rsum1.2.1 (fWorkJoin rl1.2.1 rr1.2.1), rr1.2.2)) fun rSched =>
              optB (optB (evalLegExprFast true (pmrTag (v (Γ := preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) (Δ := (.prod m5RecvSchedResTy intArmStateTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero)) rSched.2.2 (rSched.1, re.1.2, rp.1, ε4)) fun rTag =>
                optB (optB (evalPrimM m (finishAuthM5RecvKC false S F.K_on
                    (Γ₁ := recvFinishTagTy :: (.prod m5RecvSchedResTy intArmStateTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                    (Δ := recvFinishTagTy :: (.prod m5RecvSchedResTy intArmStateTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                    .zero (.fst (v (Γ := (.prod m5RecvSchedResTy intArmStateTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero)))
                  rTag.2.2 (rTag.1, rSched.1, re.1.2, rp.1, ε4)) fun rFin =>
                  optB (evalHmM m (Γ := RSM5 :: recvFinishTagTy :: (.prod m5RecvSchedResTy intArmStateTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4)
                      (.ret (.pair (.var .zero) (.snd (v (Γ := (.prod m5RecvSchedResTy intArmStateTy) :: preparedM5RecvTy :: .opt preparedM5RecvTy :: intRecvCtx4) .zero))))
                    rFin.2.2 (rFin.1, rTag.1, rSched.1, re.1.2, rp.1, ε4)) fun rOut =>
                    some (rOut.1, fWorkAdd rFin.2.1 rOut.2.1, rOut.2.2)) fun rk2 =>
                  some (rk2.1, fWorkAdd rTag.2.1 rk2.2.1, rk2.2.2)) fun rk3 =>
                some (rk3.1, fWorkAdd rSched.2.1 rk3.2.1, rk3.2.2)) fun rs =>
              match re.1.1 with
              | .bot => some (lBot _, re.2.1, rs.2.2)
              | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
              | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
              | .any => some (lJoinF _ rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2)) fun rk =>
          some (rk.1, fWorkAdd rp.2.1 rk.2.1, rk.2.2) := by
  unfold m5IntRecvHC
  dsimp only [letV, bindV, caseOptV, caseSumV]
  refine evalHmM_let0 m mstS rfl <| evalHmM_let0 m armS rfl <| evalHmM_let0 m xS rfl <|
    evalHmM_let0 m shS rfl <| ?_
  rw [(evalHmM_step m).1]
  refine optB_congr ((evalHmM_step m).2.2.2.2.1 _ _ _) fun rp => optB_congr ?_ fun rk => rfl
  rw [(evalHmM_step m).2.2.1]
  refine optB_congr rfl fun re => optB_congr rfl fun rn => optB_congr ?_ fun rs => rfl
  rw [(evalHmM_step m).1]
  refine optB_congr ?_ fun rSched => optB_congr ?_ fun rk3 => rfl
  · rw [(evalHmM_step m).2.2.2.1]
    refine optB_congr rfl fun rsum1 => optB_congr ?_ fun rl1 => optB_congr ?_ fun rr1 => rfl
    · rw [(evalHmM_step m).1]
      exact optB_congr ((evalHmM_step m).2.2.2.2.1 _ _ _) fun _ => rfl
    · rw [(evalHmM_step m).2.2.2.1]
      refine optB_congr rfl fun rsum2 => optB_congr ?_ fun rl2 => optB_congr ?_ fun rr2 => rfl
      · rw [(evalHmM_step m).1]
        exact optB_congr ((evalHmM_step m).2.2.2.2.1 _ _ _) fun _ => rfl
      · rw [(evalHmM_step m).1]
        refine optB_congr ?_ fun rB => rfl
        unfold m5IntBRecvSchedC
        dsimp only [bindV]
        rw [(evalHmM_step m).1]
        exact optB_congr ((evalHmM_step m).2.2.2.2.1 _ _ _) fun _ => rfl
  · dsimp only [letC]
    rw [(evalHmM_step m).1]
    refine optB_congr rfl fun rTag => optB_congr ?_ fun rk2 => rfl
    rw [(evalHmM_step m).1]
    exact optB_congr ((evalHmM_step m).2.2.2.2.1 _ _ _) fun _ => rfl

private theorem eval_intSend_dom_f (S : Setup) (F : AuthKindFuels) : IntSendDomP S F false :=
  checkWp1_mapHm_dom (m5IntSendHC S F false) tsSend _ _ _ _ _ _
    (evalHmM_to_fast .dom _ _ _ _ rfl (by rw [eval_intSend_strip]; krfl))

private theorem eval_intSend_dom_t (S : Setup) (F : AuthKindFuels) : IntSendDomP S F true :=
  checkWp1_mapHm_dom (m5IntSendHC S F true) tsSend _ _ _ _ _ _
    (evalHmM_to_fast .dom _ _ _ _ rfl (by rw [eval_intSend_strip]; krfl))

private theorem eval_intSend_short_f (S : Setup) (F : AuthKindFuels) : IntSendShortP S F false :=
  checkShort_mapHm_short (m5IntSendHC S F false) tsSend _
    (evalHmM_to_fast .short _ _ _ _ rfl (by rw [eval_intSend_strip]; krfl))

private theorem eval_intSend_short_t (S : Setup) (F : AuthKindFuels) : IntSendShortP S F true :=
  checkShort_mapHm_short (m5IntSendHC S F true) tsSend _
    (evalHmM_to_fast .short _ _ _ _ rfl (by rw [eval_intSend_strip]; krfl))

private theorem eval_intSend_hon_f (S : Setup) (F : AuthKindFuels) : IntSendHonP S F false :=
  checkHon1_mapHm_hon (m5IntSendHC S F false) tsSend _ _
    (evalHmM_to_fast .hon _ _ _ _ rfl (by rw [eval_intSend_strip]; krfl))

private theorem eval_intSend_hon_t (S : Setup) (F : AuthKindFuels) : IntSendHonP S F true :=
  checkHon1_mapHm_hon (m5IntSendHC S F true) tsSend _ _
    (evalHmM_to_fast .hon _ _ _ _ rfl (by rw [eval_intSend_strip]; krfl))

private theorem eval_intSend_lits_f (S : Setup) (F : AuthKindFuels) : IntSendLitsP S F false :=
  (compLitsLeBI_mapHm_fast 4096 (m5IntSendHC S F false)).trans (by krfl)

private theorem eval_intSend_lits_t (S : Setup) (F : AuthKindFuels) : IntSendLitsP S F true :=
  (compLitsLeBI_mapHm_fast 4096 (m5IntSendHC S F true)).trans (by krfl)

private theorem eval_intSend_caps_f (S : Setup) (F : AuthKindFuels) : IntSendCapsP S F false := by
  have hEq : compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntSendHC S F false)) =
      [F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh,
       F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on,
       F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_ro, F.K_ro,
       F.K_on, F.K_on, F.K_on, F.K_on] :=
    (compLoopCaps_mapHm_fast (m5IntSendHC S F false)).trans (by krfl)
  rw [IntSendCapsP, hEq]
  have h1 : F.K_on ≤ o1.eval F := by dsimp only [o1, FuelTag.eval]; clear * -; omega
  have hm : min F.K_on S.N_dh ≤ o1.eval F := by dsimp only [o1, FuelTag.eval]; clear * -; omega
  have hr : F.K_ro ≤ r1.eval F := by dsimp only [r1, FuelTag.eval]; clear * -; omega
  exact ⟨h1, h1, hm, hm, h1, hm, h1, hm, h1, hm, hm, h1, h1, hm, hm, hm, hr, hr, h1, h1, h1, h1, trivial⟩

private theorem eval_intSend_caps_t (S : Setup) (F : AuthKindFuels) : IntSendCapsP S F true := by
  have hEq : compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntSendHC S F true)) =
      [F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh,
       F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on,
       F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_ro, F.K_ro,
       F.K_on, F.K_on, F.K_on, F.K_on] :=
    (compLoopCaps_mapHm_fast (m5IntSendHC S F true)).trans (by krfl)
  rw [IntSendCapsP, hEq]
  have h1 : F.K_on ≤ o1.eval F := by dsimp only [o1, FuelTag.eval]; clear * -; omega
  have hm : min F.K_on S.N_dh ≤ o1.eval F := by dsimp only [o1, FuelTag.eval]; clear * -; omega
  have hr : F.K_ro ≤ r1.eval F := by dsimp only [r1, FuelTag.eval]; clear * -; omega
  exact ⟨h1, h1, hm, hm, h1, hm, h1, hm, h1, hm, hm, h1, h1, hm, hm, hm, hr, hr, h1, h1, h1, h1, trivial⟩

private theorem eval_intSend_all (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    IntSendDomP S F opk ∧ IntSendShortP S F opk ∧ IntSendHonP S F opk ∧
    IntSendLitsP S F opk ∧ IntSendCapsP S F opk :=
  match opk with
  | false => ⟨eval_intSend_dom_f S F, eval_intSend_short_f S F, eval_intSend_hon_f S F,
      eval_intSend_lits_f S F, eval_intSend_caps_f S F⟩
  | true => ⟨eval_intSend_dom_t S F, eval_intSend_short_t S F, eval_intSend_hon_t S F,
      eval_intSend_lits_t S F, eval_intSend_caps_t S F⟩

private abbrev IntRecvDomP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkWp1 (t := embedTy RSIntArm) ((intRespOnOutW, intM5StShp false nNext), intArmShp false nNext)
    3300000000 900000000 250000 0
    (evalCompR pqPrfHmacIface pqHmHooksDom true (tsRecv opk)
      (env1 ((((intM5StShp false n0N, intArmShp false n0N), recvShW), intIdealShp false n0N)))
      (rawHmLift1 (m5IntRecvHC S F opk))) = true

private abbrev IntRecvShortP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true (tsRecv opk)
    (env1 ((((intM5StShp false n0N, intArmShp false n0N), recvShLen32), intIdealShp false n0N)))
    (rawHmLift1 (m5IntRecvHC S F opk))) = true

private abbrev IntRecvHon1P (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkHon1 (t := embedTy RSIntArm) ((respRecvOutH S, intM5StShp true nNext), intArmShp true nNext)
    (evalCompR pqPrfHmacIface pqHmHooksHonest true (tsRecv opk)
      (env1 ((((intM5StShp true n0N, intArmShp true n0N), recvShH), intIdealShp true n0N)))
      (rawHmLift1 (m5IntRecvHC S F opk))) = true

private abbrev IntRecvHon2P (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkHon1 (t := embedTy RSIntArm)
    ((RShp.join authRespAtomicTy intRespOnOutW (respRecvOutH S), intM5StShp true nNext), intArmShp true nNext)
    (evalCompR pqPrfHmacIface pqHmHooksHonest true (tsRecv opk)
      (env1 ((((intM5StShp true n0N, intArmShp true n0N), recvShW), intIdealShp true n0N)))
      (rawHmLift1 (m5IntRecvHC S F opk))) = true

private abbrev IntRecvHon3P (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  checkHon1 (t := embedTy RSIntArm)
    ((respRecvShortKemOutH S, intM5StShp true nNext), intArmShp true nNext)
    (evalCompR pqPrfHmacIface pqHmHooksHonest true (tsRecv opk)
      (env1 ((((intM5StShp true n0N, intArmShp true n0N), recvShShortH), intIdealShp true n0N)))
      (rawHmLift1 (m5IntRecvHC S F opk))) = true

private abbrev IntRecvLitsP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  compLitsLeBI pqPrfHmacIface rfl 4096 (rawHmLift1 (m5IntRecvHC S F opk)) = true

private abbrev IntRecvCapsP (S : Setup) (F : AuthKindFuels) (opk : Bool) : Prop :=
  CapsOk F (compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntRecvHC S F opk))) (tsRecv opk)

private theorem eval_intRecv_dom_f (S : Setup) (F : AuthKindFuels) : IntRecvDomP S F false :=
  checkWp1_mapHm_dom (m5IntRecvHC S F false) (tsRecv false) _ _ _ _ _ _
    (evalHmM_to_fast .dom _ _ _ _ rfl (by rw [eval_intRecv_strip]; krfl))

private theorem eval_intRecv_dom_t (S : Setup) (F : AuthKindFuels) : IntRecvDomP S F true :=
  checkWp1_mapHm_dom (m5IntRecvHC S F true) (tsRecv true) _ _ _ _ _ _
    (evalHmM_to_fast .dom _ _ _ _ rfl (by rw [eval_intRecv_strip]; krfl))

private theorem eval_intRecv_short_f (S : Setup) (F : AuthKindFuels) : IntRecvShortP S F false :=
  checkShort_mapHm_short (m5IntRecvHC S F false) (tsRecv false) _
    (evalHmM_to_fast .short _ _ _ _ rfl (by rw [eval_intRecv_strip]; krfl))

private theorem eval_intRecv_short_t (S : Setup) (F : AuthKindFuels) : IntRecvShortP S F true :=
  checkShort_mapHm_short (m5IntRecvHC S F true) (tsRecv true) _
    (evalHmM_to_fast .short _ _ _ _ rfl (by rw [eval_intRecv_strip]; krfl))

private theorem eval_intRecv_hon1_f (S : Setup) (F : AuthKindFuels) : IntRecvHon1P S F false :=
  checkHon1_mapHm_hon (m5IntRecvHC S F false) (tsRecv false) _ _
    (evalHmM_to_fast .hon _ _ _ _ rfl (by rw [eval_intRecv_strip]; krfl))

private theorem eval_intRecv_hon1_t (S : Setup) (F : AuthKindFuels) : IntRecvHon1P S F true :=
  checkHon1_mapHm_hon (m5IntRecvHC S F true) (tsRecv true) _ _
    (evalHmM_to_fast .hon _ _ _ _ rfl (by rw [eval_intRecv_strip]; krfl))

private theorem eval_intRecv_hon2_f (S : Setup) (F : AuthKindFuels) : IntRecvHon2P S F false :=
  checkHon1_mapHm_hon (m5IntRecvHC S F false) (tsRecv false) _ _
    (evalHmM_to_fast .hon _ _ _ _ rfl (by rw [eval_intRecv_strip]; krfl))

private theorem eval_intRecv_hon2_t (S : Setup) (F : AuthKindFuels) : IntRecvHon2P S F true :=
  checkHon1_mapHm_hon (m5IntRecvHC S F true) (tsRecv true) _ _
    (evalHmM_to_fast .hon _ _ _ _ rfl (by rw [eval_intRecv_strip]; krfl))

private theorem eval_intRecv_hon3_f (S : Setup) (F : AuthKindFuels) : IntRecvHon3P S F false :=
  checkHon1_mapHm_hon (m5IntRecvHC S F false) (tsRecv false) _ _
    (evalHmM_to_fast .hon _ _ _ _ rfl (by rw [eval_intRecv_strip]; krfl))

private theorem eval_intRecv_hon3_t (S : Setup) (F : AuthKindFuels) : IntRecvHon3P S F true :=
  checkHon1_mapHm_hon (m5IntRecvHC S F true) (tsRecv true) _ _
    (evalHmM_to_fast .hon _ _ _ _ rfl (by rw [eval_intRecv_strip]; krfl))

private theorem eval_intRecv_lits_f (S : Setup) (F : AuthKindFuels) : IntRecvLitsP S F false :=
  (compLitsLeBI_mapHm_fast 4096 (m5IntRecvHC S F false)).trans (by krfl)

private theorem eval_intRecv_lits_t (S : Setup) (F : AuthKindFuels) : IntRecvLitsP S F true :=
  (compLitsLeBI_mapHm_fast 4096 (m5IntRecvHC S F true)).trans (by krfl)

private theorem eval_intRecv_caps_f (S : Setup) (F : AuthKindFuels) : IntRecvCapsP S F false := by
  have hEq : compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntRecvHC S F false)) =
      ([F.K_on, min F.K_on S.N_dh] ++ List.replicate 4 F.K_on ++
       [min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_ro, F.K_ro] ++ List.replicate 6 F.K_on ++
       [F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_on, F.K_on] ++
       List.replicate 4 (min F.K_on S.N_dh)) :=
    (compLoopCaps_mapHm_fast (m5IntRecvHC S F false)).trans (by krfl)
  rw [IntRecvCapsP, hEq]
  have h1 : F.K_on ≤ o1.eval F := by dsimp only [o1, FuelTag.eval]; clear * -; omega
  have hm : min F.K_on S.N_dh ≤ o1.eval F := by dsimp only [o1, FuelTag.eval]; clear * -; omega
  have hr : F.K_ro ≤ r1.eval F := by dsimp only [r1, FuelTag.eval]; clear * -; omega
  exact ⟨h1, hm, h1, h1, h1, h1, hm, hm, hr, hr, h1, h1, h1, h1, h1, h1,
    hr, hr, hr, h1, hr, hr, hr, h1, h1, h1, hm, hm, hm, hm, trivial⟩

private theorem eval_intRecv_caps_t (S : Setup) (F : AuthKindFuels) : IntRecvCapsP S F true := by
  have hEq : compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntRecvHC S F true)) =
      ([F.K_on, min F.K_on S.N_dh] ++ List.replicate 5 F.K_on ++
       [min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_ro, F.K_ro] ++ List.replicate 6 F.K_on ++
       [F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_on, F.K_on] ++
       List.replicate 4 (min F.K_on S.N_dh)) :=
    (compLoopCaps_mapHm_fast (m5IntRecvHC S F true)).trans (by krfl)
  rw [IntRecvCapsP, hEq]
  have h1 : F.K_on ≤ o1.eval F := by dsimp only [o1, FuelTag.eval]; clear * -; omega
  have hm : min F.K_on S.N_dh ≤ o1.eval F := by dsimp only [o1, FuelTag.eval]; clear * -; omega
  have hr : F.K_ro ≤ r1.eval F := by dsimp only [r1, FuelTag.eval]; clear * -; omega
  exact ⟨h1, hm, h1, h1, h1, h1, h1, hm, hm, hr, hr, h1, h1, h1, h1, h1, h1,
    hr, hr, hr, h1, hr, hr, hr, h1, h1, h1, hm, hm, hm, hm, trivial⟩

private theorem eval_intRecv_all (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    IntRecvDomP S F opk ∧ IntRecvShortP S F opk ∧ IntRecvHon1P S F opk ∧
    IntRecvHon2P S F opk ∧ IntRecvHon3P S F opk ∧ IntRecvLitsP S F opk ∧
    IntRecvCapsP S F opk :=
  match opk with
  | false => ⟨eval_intRecv_dom_f S F, eval_intRecv_short_f S F, eval_intRecv_hon1_f S F,
      eval_intRecv_hon2_f S F, eval_intRecv_hon3_f S F, eval_intRecv_lits_f S F,
      eval_intRecv_caps_f S F⟩
  | true => ⟨eval_intRecv_dom_t S F, eval_intRecv_short_t S F, eval_intRecv_hon1_t S F,
      eval_intRecv_hon2_t S F, eval_intRecv_hon3_t S F, eval_intRecv_lits_t S F,
      eval_intRecv_caps_t S F⟩

private theorem lits_intInitLeg (S : Setup) (b : QueryBudget) :
    CompNatLitsOk pqPrfHmacIface (intN0 b 0) (AuthAtomicSmpOk (intN0 b 0))
      (rawHmLift1 (m5IntInitLegC S b)) := by
  have hN : 3 * b.q_total ≤ intN0 b 0 := by
    unfold intN0
    omega
  have hA : intArmMA S b ≤ b.q_total := Nat.min_le_left _ _
  have hS : intArmMS S b ≤ b.q_total := Nat.min_le_left _ _
  have hB : intArmMB S b ≤ b.q_total := Nat.min_le_left _ _
  dsimp only [rawHmLift1, m5IntInitLegC, bindV, letV, letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v, sampleChal, natLt, armAMk, armSMk, armBMk,
    emptyMuE, muMk, mapComp, mapExpr, mapSampCast, CompNatLitsOk, PqAuthRegimeExpr.ExprNatLitsOk,
    AuthAtomicSmpOk]
  refine ⟨⟨by
      dsimp only [AuthAtomicSmpOk]
      omega, trivial⟩, ⟨trivial, trivial⟩,
    ⟨⟨⟨trivial, by omega⟩, ⟨trivial, trivial, trivial, by omega, trivial, trivial, trivial, trivial⟩,
      ⟨⟨trivial, by omega⟩, ⟨⟨trivial, by omega⟩, by omega, trivial, trivial⟩,
       ⟨⟨⟨trivial, by omega⟩, by omega⟩, trivial, trivial, trivial, trivial⟩⟩⟩,
     ⟨trivial, ?_, trivial⟩⟩⟩
  exact compNatLitsOk_of_leBI pqPrfHmacIface rfl (intN0_ge32 b 0)
    (.ret (mapExpr (emptyAuthM5StateE (Γ := [.bool, .nat, .unit]) (.var .zero)))) (by krfl)

private theorem tagsSmall_int {N0 : ℕ} (hN : 1 ≤ N0) (opk : Bool) :
    TagsSmall N0 tsSend ∧ TagsSmall N0 (tsRecv opk) ∧ TagsSmall N0 tsFin ∧
    TagsSmall N0 tsSync ∧ TagsSmall N0 [cK, cK] := by
  refine ⟨tagsSmall_std hN tsSend (by simp [tsSend]), ?_, tagsSmall_std hN tsFin (by simp [tsFin]),
    tagsSmall_std hN tsSync (by simp [tsSync]), tagsSmall_std hN [cK, cK] (by simp)⟩
  cases opk with
  | false => exact tagsSmall_std hN _ (by simp [tsRecv])
  | true => exact tagsSmall_std hN _ (by simp [tsRecv])

end FastEvalCerts

private theorem compQPred_prfHmacInRange_of_queriesIn :
    ∀ {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t),
      QueriesIn (PrfHmacTagInRange tightWidths) c →
      compQPred (prfHmacTagInRangeB tightWidths) c = true
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g _, h => by
      dsimp only [compQPred, prfHmacTagInRangeB]
      dsimp only [QueriesIn, PrfHmacTagInRange, CanonComp.AuthPTagInRange] at h
      rcases g with (t0 | t0) | _
      · cases t0 with
        | sigSign _ | sigVerify _ | hkdfDerive96 _ => exact decide_eq_true h
        | _ => rfl
      · cases t0 with
        | deriveMsgKeys _ | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
            exact decide_eq_true h
        | _ => rfl
      · exact decide_eq_true h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      simp only [compQPred, Bool.and_eq_true]
      exact ⟨compQPred_prfHmacInRange_of_queriesIn c h.1,
        compQPred_prfHmacInRange_of_queriesIn k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      compQPred_prfHmacInRange_of_queriesIn b h

private theorem int_inRange_all (S : Setup) (b : QueryBudget) :
    compQPred (prfHmacTagInRangeB tightWidths) (prfHmacM5_1KeyKindProgH S b).init = true ∧
    compQPred (prfHmacTagInRangeB tightWidths) (prfHmacM5_1KeyKindProgH S b).handle = true ∧
    compQPred (prfHmacTagInRangeB tightWidths) (prfHmacM5_1KeyKindProgH S b).finish = true :=
  let h := intM5H_inRange S b
  ⟨compQPred_prfHmacInRange_of_queriesIn _ h.init,
   compQPred_prfHmacInRange_of_queriesIn _ h.handle,
   compQPred_prfHmacInRange_of_queriesIn _ h.finish⟩

private theorem int_ops_phases (S : Setup) (b : QueryBudget) :
    CompOps (fun o => pqAuthMFOpB o = true)
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)).init ∧
    CompOps (fun o => pqAuthMFOpB o = true)
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)).handle ∧
    CompOps (fun o => pqAuthMFOpB o = true)
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)).finish := by
  have h := intM5H_pqAuthMFOpB S b
  rw [← redOpsB_canonPrfHmacR_pqAuthMFOpB tightWidths] at h
  simp only [redOpsB, Bool.and_eq_true] at h
  exact ⟨compOps_of_compOpsB _ _ h.1, compOps_of_compOpsB _ _ h.2.1, compOps_of_compOpsB _ _ h.2.2⟩

private theorem int_domShort_canon {t : AuthPTag} {x : t.dom.denote}
    (h : AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) (.inl t) x) :
    AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) (.inl (canonAuthPTag tightWidths t))
      (canonDomCast tightWidths t x) := by
  rcases t with t0 | t0
  · cases t0 with
    | _ => trivial
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => exact h
    | _ => trivial

private theorem intOnWorkBound (S : Setup) (b : QueryBudget) (n : ℕ) (hq : 1 ≤ b.q_total)
    {c0 cOn cRo cCap : ℕ} (h0 : c0 ≤ 6200000000) (hOn : cOn ≤ 950000000)
    (hRo : cRo ≤ 300000) (hCap : cCap ≤ 25000000) :
    let F := FK S b
    c0 + cOn * F.K_on + cRo * F.K_ro + cCap * (2 * bits F.K_cap + 2) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (8800 * (authM5IntSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)) := by
  intro F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hBits : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have h1 := Nat.mul_le_mul_right F.K_on hOn
  have h2 := Nat.mul_le_mul_right F.K_ro hRo
  have h3 := Nat.mul_le_mul_right (2 * bits F.K_cap + 2) hCap
  have h4 := Nat.mul_le_mul_left 950000000 hKon
  have h5 := Nat.mul_le_mul_left 300000 hKro
  have h6 : 25000000 * (2 * bits F.K_cap + 2) ≤ 50000000 * b.q_total + 200000000 := by
    clear * - hBits
    omega
  refine le_min (by
    clear * - hq h0 h1 h2 h3 h4 h5 h6
    omega) ?_
  have hSp : (authM5IntSplitNums S b).cOn =
      625500 + 155100 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := rfl
  rw [hSp]
  clear * - h0 h1 h2 h3
  omega

private theorem intOffWorkBound (S : Setup) (b : QueryBudget) (n : ℕ) (hq : 1 ≤ b.q_total)
    {c0 cCap : ℕ} (h0 : c0 ≤ 600000) (hCap : cCap ≤ 15000000) :
    let F := FK S b
    c0 + cCap * (2 * bits F.K_cap + 2) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10000 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000) := by
  intro F
  have hBits : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have h3 := Nat.mul_le_mul_right (2 * bits F.K_cap + 2) hCap
  have h6 : 15000000 * (2 * bits F.K_cap + 2) ≤ 30000000 * b.q_total + 120000000 := by
    clear * - hBits
    omega
  have hSp : (authM5IntSplitNums S b).cOff = 4420 * bits F.K_cap + 1750 := rfl
  rw [hSp]
  exact le_min
    (by
      clear * - hq h0 h3 h6
      omega)
    (by
      clear * - h0 h3
      omega)

end RegimeCerts

/-! ## §3. Unified `pqPrfHmacIface` Lifters, Early-Exit Lemmas, & Phase Reachability -/

section PhaseReach

private theorem compNatLitsOk_hm_of_leBI {N0 : ℕ} (hN : 4096 ≤ N0)
    {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    (h : compLitsLeBI pqPrfHmacIface rfl 4096 c = true) :
    CompNatLitsOk pqPrfHmacIface N0 (AuthAtomicSmpOk N0) c :=
  compNatLitsOk_of_leBI pqPrfHmacIface rfl hN c h

private theorem pullEnv_cons4 {a b c : Ty pqAtomicSig} {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ ⦃u⦄, Var (a :: b :: c :: Γ) u → Var Δ u) (ρ' : Env Δ)
    (x : a.denote) (y : b.denote) (z : c.denote) (ρ : Env Γ)
    (h0 : ρ'.get (ξ .zero) = x) (h1 : ρ'.get (ξ (.succ .zero)) = y)
    (h2 : ρ'.get (ξ (.succ (.succ .zero))) = z)
    (h3 : ∀ {u} (w : Var Γ u), ρ'.get (ξ (.succ (.succ (.succ w)))) = ρ.get w) :
    pullEnv ρ' ξ = .cons x (.cons y (.cons z ρ)) :=
  pullEnv_of_get ρ' ξ (.cons x (.cons y (.cons z ρ))) fun _ v => by
    cases v with
    | zero => exact h0
    | succ v =>
        cases v with
        | zero => exact h1
        | succ v =>
            cases v with
            | zero => exact h2
            | succ w => exact h3 w

private theorem compOkAt_intBaseArm {S : Setup} {w : ℕ} {A : AnsPred pqPrfHmacIface}
    {Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqPrfHmacIface} {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} (av : (embedTy arg).denote) (s : intShadowStHTy.denote) (ρ : Env Γ)
    {P1 : (embedTy RSM5).denote → Prop} {Pout : (authRespAtomicTy.prod intShadowStHTy).denote → Prop}
    {cap : ℕ} (hCore : CompOkAt pqPrfHmacIface w A Q W (intBaseC step) (.cons (s.1.1.1, av) .nil) P1 cap)
    (hF : EnvFitsW w sEnc (.cons av (.cons s ρ)))
    (hRet : ∀ y, P1 y → Pout (y.1, ((y.2, s.1.1.2), s.1.2), s.2)) :
    CompOkAt pqPrfHmacIface w A Q W (shadowArmC (sh := shA) (m5IntBaseArmC S step))
      (.cons av (.cons s ρ)) Pout cap := by
  have hInner : CompOkAt pqPrfHmacIface w A Q W (m5IntBaseArmC S step) (.cons av (.cons s.1 ρ))
      (fun u => Pout (u.1, u.2, s.2)) (cap + 0) :=
    compOkAt_bind ⟨hF.1, hF.2.1.1, hF.2.2⟩
      (compOkAt_liftM5Comp1_raw tlPrfHmac
        (liftPrimComp (letV (.fst (.var .zero)) fun mst =>
          letV (.snd (.var (.succ .zero))) fun x => step mst x))
        (.pair (.fst (.fst .v1)) .v0) (.cons av (.cons s.1 ρ))
        ⟨hF.1, hF.2.1.1, hF.2.2⟩ ⟨trivial, trivial⟩ rfl hCore)
      fun y _ hy => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩, trivial⟩ (hRet y hy) (by rfl)
  exact compOkAt_mono (compOkAt_shadowArmC (m5IntBaseArmC S step) av s.1 s.2 ρ hF hInner)
    (fun ⟨_, _, _⟩ ⟨h1, h2⟩ => by
      dsimp only at h2
      subst h2
      exact h1) (by omega)

private theorem sat_r4_tail {w M N0 : ℕ} {t1 t2 t3 t4 : Ty pqAtomicSig}
    {a1 : RShp t1} {a2 : RShp t2} {a3 : RShp t3} {a4 : RShp t4}
    {x : (Ty.prod t1 (.prod t2 (.prod t3 t4))).denote}
    (h : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (a1, (a2, (a3, a4)))) x) :
    AbsVal.Sat pqBaseAbs w t4 (RShp.toAbsVal M 0 N0 t4 a4) x.2.2.2 :=
  h.2.2.2

private theorem sat_intM5St_ro {w M N0 : ℕ} {isH : Bool} {mst : authM5AtomicTy.denote}
    (h : SatW w M N0 (intM5StShp isH nNext) mst) :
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

private theorem compOkAt_intSync {S : Setup} {b : QueryBudget} {w M N0 : ℕ} {F : AuthKindFuels}
    {A : AnsPred pqPrfHmacIface} {Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqPrfHmacIface} {H : RIfHooks pqPrfHmacIface}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0)
    (hSound : RIfHooksSound pqPrfHmacIface H w M N0 F A Q W (AuthAtomicSmpOk N0))
    (isH : Bool) (rS : RShp authRespAtomicTy)
    (hEval : checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface H true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) F.K_cap)) = true)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy)) (avlE : Expr pqAtomicOps Γ roBothAvlTy)
    (hF1 : exprFitsW w sEnc rmE ρ) (hF2 : exprFitsW w sEnc avlE ρ)
    (hX1 : exprWork W.f rmE ρ = 0) (hX2 : exprWork W.f avlE ρ = 0)
    (hRm : SatW w M N0 (rS, intM5StShp isH nNext) (rmE.eval ρ))
    (hAvl : SatW w M N0 (roBothAvlShpW n0N) (avlE.eval ρ)) :
    CompOkAt pqPrfHmacIface w A Q W
      (syncM5ShadowRespC (I := pqPrfHmacIface) F.K_cap rmE avlE) ρ
      (fun p => SatW w M N0 rS p.1 ∧
        SatW w M N0 (intM5StShp isH nNext, roBothAvlShpW nNext) p.2)
      (1000000 + 25000000 * (2 * bits F.K_cap + 2)) :=
  have ⟨hRo, hRt⟩ := sat_intM5St_ro hRm.2
  compOkAt_mono (compOkAt_syncM5ShadowResp (I := pqPrfHmacIface)
    (fun z hz hzs =>
      compOkAt_of_checkWp1 pqPrfHmacIface hWf hCtx hSound
        hEval (eval_intMisc S b F).2.2.2.2.2.2.2.2.2.2.1 (tagsSmall_int (by omega) true).2.2.2.1
        (compNatLitsOk_hm_of_leBI hN _ (eval_intMisc S b F).2.2.2.2.2.2.2.2.1)
        (.cons z .nil) ⟨hz, trivial⟩ ⟨hzs, trivial⟩
        (cap := 1000000 + 25000000 * (2 * bits F.K_cap + 2)) (fun _ h => h) (by
          clear * -
          omega))
    ρ hF rmE avlE hF1 hF2 hX1 hX2 hRo hRt hAvl)
    (fun _ ⟨h1, h2, h3⟩ => ⟨h1.symm ▸ hRm.1, h2.symm ▸ hRm.2, h3⟩) le_rfl

private theorem compOkAt_intSyncBind {S : Setup} {b : QueryBudget} {w M N0 : ℕ} {F : AuthKindFuels}
    {A : AnsPred pqPrfHmacIface} {Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqPrfHmacIface} {H : RIfHooks pqPrfHmacIface}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0)
    (hSound : RIfHooksSound pqPrfHmacIface H w M N0 F A Q W (AuthAtomicSmpOk N0))
    (isH : Bool) (rS : RShp authRespAtomicTy)
    (hEval : checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface H true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) F.K_cap)) = true)
    {a : Ty pqAtomicSig} (xv : a.denote) (s1 : intShadowStTy.denote) (s2 : shA.denote)
    (t : AuthQuery S)
    (pre : Comp pqAtomicOps pqPrfHmacIface (a :: intShadowStTy :: shA :: [(authCodec S).Q])
      (.prod (embedTy RSIntArm) shA)) {w1 : ℕ}
    (hF : EnvFitsW w sEnc (.cons xv (.cons (t := intShadowStHTy) (s1, s2) (.cons ((authCodec S).qenc t) .nil))))
    (hAvl : SatW w M N0 (roBothAvlShpW n0N) s1.1.2)
    (hPre : CompOkAt pqPrfHmacIface w A Q W pre
      (.cons xv (.cons s1 (.cons s2 (.cons ((authCodec S).qenc t) .nil))))
      (fun z => SatW w M N0 (t := embedTy RSIntArm) ((rS, intM5StShp isH nNext), intArmShp isH nNext) z.1 ∧
        SatW w M N0 (t := shA) (intIdealShp isH nNext) z.2) w1)
    {Pout : (authCodec S).R.denote × intShadowStHTy.denote → Prop}
    (hPost : ∀ u, SatW w M N0 rS u.1 ∧ SatW w M N0 (intSt isH nNext) u.2 → Pout u) :
    CompOkAt pqPrfHmacIface w A Q W
      (shadowBindC pre (.bind (syncM5ShadowRespC (I := pqPrfHmacIface) F.K_cap (.fst .v0) (.snd (.fst .v2)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))))
      (.cons xv (.cons (t := intShadowStHTy) (s1, s2) (.cons ((authCodec S).qenc t) .nil)))
      Pout (w1 + ((1000000 + 25000000 * (2 * bits F.K_cap + 2)) + 0)) := by
  refine compOkAt_mono ?_ hPost le_rfl
  exact compOkAt_shadowBindC (I := pqPrfHmacIface) pre _ xv s1 s2 (.cons ((authCodec S).qenc t) .nil)
    hF
    (P1 := fun tv sh' =>
      SatW w M N0 (t := embedTy RSIntArm) ((rS, intM5StShp isH nNext), intArmShp isH nNext) tv ∧
      SatW w M N0 (t := shA) (intIdealShp isH nNext) sh')
    (P2 := fun r st1 sh' => SatW w M N0 rS r ∧ SatW w M N0 (intSt isH nNext) (st1, sh'))
    hPre
    (fun tv _ hftv _ htv => compOkAt_bind ⟨hftv, hF.1, hF.2.1.1, hF.2.2⟩
      (compOkAt_intSync (S := S) (b := b) hWf hCtx hN hSound isH rS hEval
        (.cons tv (.cons xv (.cons s1 (.cons ((authCodec S).qenc t) .nil))))
        ⟨hftv, hF.1, hF.2.1.1, hF.2.2⟩ (.fst .v0) (.snd (.fst .v2))
        trivial trivial rfl rfl htv.1.1 hAvl)
      fun p _ hp => compOkAt_ret (cap := 0) ⟨trivial, ⟨trivial, trivial⟩⟩
        ⟨hp.1, ⟨hp.2, htv.1.2⟩, htv.2⟩ (by rfl))

private theorem compOkAt_intSendArm {S : Setup} {b : QueryBudget} {w M N0 : ℕ} {F : AuthKindFuels}
    {A : AnsPred pqPrfHmacIface} {Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqPrfHmacIface} {H : RIfHooks pqPrfHmacIface}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0)
    (hSound : RIfHooksSound pqPrfHmacIface H w M N0 F A Q W (AuthAtomicSmpOk N0))
    (isH : Bool) (rS : RShp authRespAtomicTy)
    (hEval : checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface H true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) F.K_cap)) = true)
    (opk : Bool) (xv : authSendQAtomicTy.denote) (s1 : intShadowStTy.denote) (s2 : shA.denote)
    (t : AuthQuery S) {w1 : ℕ}
    (hF : EnvFitsW w sEnc (.cons xv (.cons (t := intShadowStHTy) (s1, s2) (.cons ((authCodec S).qenc t) .nil))))
    (hAvl : SatW w M N0 (roBothAvlShpW n0N) s1.1.2)
    (hCore : CompOkAt pqPrfHmacIface w A Q W (rawHmLift1 (m5IntSendHC S F opk))
      (.cons (((s1.1.1, s1.2), xv), s2) .nil)
      (fun z => SatW w M N0 (t := embedTy RSIntArmH)
        (((rS, intM5StShp isH nNext), intArmShp isH nNext), intIdealShp isH nNext) z) w1)
    {Pout : (authCodec S).R.denote × intShadowStHTy.denote → Prop}
    (hPost : ∀ u, SatW w M N0 rS u.1 ∧ SatW w M N0 (intSt isH nNext) u.2 → Pout u) :
    CompOkAt pqPrfHmacIface w A Q W (m5IntSendArmHC S F opk)
      (.cons xv (.cons (t := intShadowStHTy) (s1, s2) (.cons ((authCodec S).qenc t) .nil)))
      Pout (w1 + ((1000000 + 25000000 * (2 * bits F.K_cap + 2)) + 0)) :=
  compOkAt_intSyncBind (S := S) (b := b) hWf hCtx hN hSound isH rS hEval xv s1 s2 t _ hF hAvl
    (compOkAt_liftM5Comp1_raw tlPrfHmac (m5IntSendHC S F opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
      (.cons xv (.cons s1 (.cons s2 (.cons ((authCodec S).qenc t) .nil))))
      ⟨hF.1, hF.2.1.1, hF.2.1.2, hF.2.2⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hCore) hPost

private theorem compOkAt_intRecvArm {S : Setup} {b : QueryBudget} {w M N0 : ℕ} {F : AuthKindFuels}
    {A : AnsPred pqPrfHmacIface} {Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqPrfHmacIface} {H : RIfHooks pqPrfHmacIface}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0)
    (hSound : RIfHooksSound pqPrfHmacIface H w M N0 F A Q W (AuthAtomicSmpOk N0))
    (isH : Bool) (rS : RShp authRespAtomicTy)
    (hEval : checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface H true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) F.K_cap)) = true)
    (opk : Bool) (xv : authRecvQAtomicTy.denote) (s1 : intShadowStTy.denote) (s2 : shA.denote)
    (t : AuthQuery S) {w1 : ℕ}
    (hF : EnvFitsW w sEnc (.cons xv (.cons (t := intShadowStHTy) (s1, s2) (.cons ((authCodec S).qenc t) .nil))))
    (hAvl : SatW w M N0 (roBothAvlShpW n0N) s1.1.2)
    (hIdealN : SatW w M N0 (intIdealShp isH nNext) s2)
    (hCore : CompOkAt pqPrfHmacIface w A Q W (rawHmLift1 (m5IntRecvHC S F opk))
      (.cons (((s1.1.1, s1.2), xv), s2) .nil)
      (fun z => SatW w M N0 (t := embedTy RSIntArm) ((rS, intM5StShp isH nNext), intArmShp isH nNext) z) w1)
    {Pout : (authCodec S).R.denote × intShadowStHTy.denote → Prop}
    (hPost : ∀ u, SatW w M N0 rS u.1 ∧ SatW w M N0 (intSt isH nNext) u.2 → Pout u) :
    CompOkAt pqPrfHmacIface w A Q W (m5IntRecvArmHC S F opk)
      (.cons xv (.cons (t := intShadowStHTy) (s1, s2) (.cons ((authCodec S).qenc t) .nil)))
      Pout ((w1 + 0) + ((1000000 + 25000000 * (2 * bits F.K_cap + 2)) + 0)) :=
  compOkAt_intSyncBind (S := S) (b := b) hWf hCtx hN hSound isH rS hEval xv s1 s2 t _ hF hAvl
    (compOkAt_bind ⟨hF.1, hF.2.1.1, hF.2.1.2, hF.2.2⟩
      (compOkAt_liftM5Comp1_raw tlPrfHmac (m5IntRecvHC S F opk)
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
        (.cons xv (.cons s1 (.cons s2 (.cons ((authCodec S).qenc t) .nil))))
        ⟨hF.1, hF.2.1.1, hF.2.1.2, hF.2.2⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hCore)
      fun _ _ hy => compOkAt_ret (e := .pair .v0 .v3) ⟨trivial, trivial⟩ ⟨hy, hIdealN⟩ (by rfl)) hPost

private inductive IntDispMode (S : Setup) (w : ℕ)
  | dom (P : (authCodec S).R.denote × intShadowStHTy.denote → Prop) (cap : ℕ)
  | short
  | hon (P : (authCodec S).R.denote × intShadowStHTy.denote → Prop)

private def IntDispMode.pred {S : Setup} {w : ℕ} :
    IntDispMode S w → ∀ {Γ : List (Ty pqAtomicSig)},
      Comp pqAtomicOps pqPrfHmacIface Γ (.prod (authCodec S).R intShadowStHTy) → Env Γ → Prop
  | .dom P cap, _, c, ρ => HmDomOk w c ρ P cap
  | .short, _, c, ρ => HmQFit c ρ
  | .hon P, _, c, ρ => ∀ v ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval c ρ), P v

private theorem prfHmacM5HandleHC_dispatch {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (s : intShadowStHTy.denote) (t : AuthQuery S)
    (hq : ((authGame S).encQ t).length ≤ n) (isH : Bool) (m : IntDispMode S w)
    (hBase : ∀ {arg : PT}
      {step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
      {argShp : RShp (embedTy arg)} {ts : List FuelTag} {c0b : ℕ},
      IntBaseCert (FK S b) S step argShp ts c0b → (authGame S).kind t = 0 →
      ∀ (av : (embedTy arg).denote), ValFitsW w sEnc (embedTy arg) av →
        SatW w (if isH then n / 18 else 0) (intN0 b k) argShp av →
        m.pred (shadowArmC (sh := shA) (m5IntBaseArmC S step))
          (.cons av (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hSend : ∀ (opk : Bool) (u' : Fin S.N_id) (iVal : ℕ) (bu : PreKeyBundleInput) (m0 m1 : Bytes),
      (authGame S).kind t = 0 →
      ((∃ i : Fin S.N_send_opk, i.val = iVal ∧ t = .sendOPK u' i bu m0 m1) ∨
       (∃ i : Fin S.N_send_no_opk, i.val = iVal ∧ t = .sendNoOPK u' i bu m0 m1)) →
      let xv : authSendQAtomicTy.denote := (u'.val, (iVal, (bundleV bu, (m0, m1))))
      ValFitsW w sEnc authSendQAtomicTy xv → SatW w 0 (intN0 b k) sendShW xv →
      m.pred (m5IntSendArmHC S (FK S b) opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hRecv : ∀ (opk : Bool) (k' : Fin S.N_id) (j : Fin S.N_recv) (oVal : ℕ) (msg : PreKeyMsg),
      (authGame S).kind t = 0 →
      ((∃ o : Fin S.N_opk, o.val = oVal ∧ t = .recvOPK k' j o msg) ∨
       (∃ l : Fin S.N_no_opk, l.val = oVal ∧ t = .recvNoOPK k' j l msg)) →
      let xv : authRecvQAtomicTy.denote := (k'.val, (j.val, (oVal, preKeyMsgV msg)))
      ValFitsW w sEnc authRecvQAtomicTy xv → SatW w 0 (intN0 b k) recvShW xv →
      m.pred (m5IntRecvArmHC S (FK S b) opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hRo : ∀ {a : Ty pqAtomicSig} {argS : RShp a}
      {body : Comp pqAtomicOps pqPrfHmacIface [a, intShadowStTy, (authCodec S).Q]
        (.prod authRespAtomicTy intShadowStTy)},
      IntRoCert (FK S b) S argS body → (authGame S).kind t = 1 →
      ∀ (av : a.denote), ValFitsW w sEnc a av →
        SatW w (if isH then n / 18 else 0) (intN0 b k) argS av →
        SatW w (if isH then n / 18 else 0) (intN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
        m.pred (shadowArmC (sh := shA) body) (.cons av (.cons s (.cons ((authCodec S).qenc t) .nil))))
    (hRev : t = .revealDhSecrets →
      m.pred (.ret (.pair aNoneAtomicE .v1))
        (.cons (t := .unit) () (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    m.pred (prfHmacM5_1KeyKindProgH S b).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  have hBC := intBaseCerts (FK S b) S
  have hRC := intRoCerts (FK S b) S
  have hFq := auth_q_fit hs hq
  have hOn := fun (hk0 : (authGame S).kind t = 0) =>
    authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 (intN0_ge32 b k) t hk0
      (hq.trans hs.2.2.1)
  have hqBase := fun
      (hNS : (∀ u i bu m0 m1, t ≠ .sendOPK u i bu m0 m1) ∧ (∀ u i bu m0 m1, t ≠ .sendNoOPK u i bu m0 m1))
      (hNR : (∀ k' j o m, t ≠ .recvOPK k' j o m) ∧ (∀ k' j l m, t ≠ .recvNoOPK k' j l m)) =>
    authQueryBaseShpH_sat (w := w) (M := n / 18) (idx := 0) hs.2.2.2.1 (intN0_ge32 b k) hs.2.2.1 t hNS hNR hq
  have hOff := fun (hk1 : (authGame S).kind t = 1) =>
    authQueryOffShpC_sat (w := w) (nQ := 2 ^ 20) (N0 := intN0 b k) (idx := 0)
      (M := if isH then n / 18 else 0) le_rfl t hk1 (hq.trans hs.2.2.1)
  have hBaseSat : ∀ {arg : PT}
      {step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
      {argShp : RShp (embedTy arg)} {ts : List FuelTag} {c0b : ℕ}
      (_ : IntBaseCert (FK S b) S step argShp ts c0b) (_ : (authGame S).kind t = 0)
      (av : (embedTy arg).denote), ValFitsW w sEnc (embedTy arg) av →
      (isH = false → SatW w 0 (intN0 b k) argShp av) →
      (isH = true → SatW w (n / 18) (intN0 b k) argShp av) →
      m.pred (shadowArmC (sh := shA) (m5IntBaseArmC S step))
        (.cons av (.cons s (.cons ((authCodec S).qenc t) .nil))) := fun hc hk0 av hFav hf ht => by
    cases isH with
    | false => exact hBase hc hk0 av hFav (hf rfl)
    | true => exact hBase hc hk0 av hFav (ht rfl)
  dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  have hGo : ∀ {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11},
      (∀ u, t = .initPrin u → m.pred a0 (.cons u.val (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      (∀ u, t = .corruptIK u → m.pred a1 (.cons u.val (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      (∀ u j, t = .genSPK u j → m.pred a2 (.cons (u.val, j.val) (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      (∀ u j o, t = .genOPK u j o →
        m.pred a3 (.cons (u.val, (j.val, o.val)) (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      (∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 →
        m.pred a4 (.cons (u.val, (i.val, (bundleV bu, (m0, m1)))) (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      (∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 →
        m.pred a5 (.cons (u.val, (i.val, (bundleV bu, (m0, m1)))) (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      (∀ k' j o msg, t = .recvOPK k' j o msg →
        m.pred a6 (.cons (k'.val, (j.val, (o.val, preKeyMsgV msg))) (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      (∀ k' j l msg, t = .recvNoOPK k' j l msg →
        m.pred a7 (.cons (k'.val, (j.val, (l.val, preKeyMsgV msg))) (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      (∀ sec, t = .roQuery sec → m.pred a8 (.cons sec (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      (∀ rk dh, t = .roRootQuery rk dh → m.pred a9 (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      (t = .revealDhSecrets → m.pred a10 (.cons (t := .unit) () (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      (∀ sk, t = .registerKey sk → m.pred a11 (.cons sk (.cons s (.cons ((authCodec S).qenc t) .nil)))) →
      m.pred (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
        (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    cases m with
    | dom P cap =>
        exact compOkAt_dispatchAuthQ (sTy := intShadowStHTy) (out := .prod (authCodec S).R intShadowStHTy)
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 s t P cap h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    | short =>
        exact compQFit_dispatchAuthQ (sTy := intShadowStHTy) (out := .prod (authCodec S).R intShadowStHTy)
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 s t h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    | hon P =>
        exact gsupp_dispatchAuthQ (sTy := intShadowStHTy) (out := .prod (authCodec S).R intShadowStHTy)
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 s t P h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine hGo
    (fun u ht => by
      subst ht
      exact hBaseSat hBC.1 rfl u.val hFq (fun _ => hOn rfl) (fun _ => hqBase ⟨by simp, by simp⟩ ⟨by simp, by simp⟩))
    (fun u ht => by
      subst ht
      exact hBaseSat hBC.2.1 rfl u.val hFq (fun _ => hOn rfl)
        (fun _ => hqBase ⟨by simp, by simp⟩ ⟨by simp, by simp⟩))
    (fun u j ht => by
      subst ht
      exact hBaseSat hBC.2.2.1 rfl (u.val, j.val) hFq (fun _ => hOn rfl)
        (fun _ => hqBase ⟨by simp, by simp⟩ ⟨by simp, by simp⟩))
    (fun u j o ht => by
      subst ht
      exact hBaseSat hBC.2.2.2.1 rfl (u.val, (j.val, o.val)) hFq (fun _ => hOn rfl)
        (fun _ => hqBase ⟨by simp, by simp⟩ ⟨by simp, by simp⟩))
    (fun u i bu m0 m1 ht => by
      subst ht
      exact hSend true u i.val bu m0 m1 rfl (Or.inl ⟨i, rfl, rfl⟩) hFq (hOn rfl))
    (fun u i bu m0 m1 ht => by
      subst ht
      exact hSend false u i.val bu m0 m1 rfl (Or.inr ⟨i, rfl, rfl⟩) hFq (hOn rfl))
    (fun k' j o msg ht => by
      subst ht
      exact hRecv true k' j o.val msg rfl (Or.inl ⟨o, rfl, rfl⟩) hFq (hOn rfl))
    (fun k' j l msg ht => by
      subst ht
      exact hRecv false k' j l.val msg rfl (Or.inr ⟨l, rfl, rfl⟩) hFq (hOn rfl))
    (fun sec ht => by
      subst ht
      exact hRo hRC.1 rfl sec hFq (hOff rfl) (hOff rfl))
    (fun rk dh ht => by
      subst ht
      exact hRo hRC.2 rfl (rk, dh) hFq (hOff rfl) (hOff rfl))
    hRev
    (fun sk ht => by
      subst ht
      exact hBaseSat hBC.2.2.2.2 rfl sk hFq (fun _ => hOn rfl)
        (fun _ => hqBase ⟨by simp, by simp⟩ ⟨by simp, by simp⟩))

private def IntReachW (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (c0 c1 : ℕ) (s : (canonAuIntM5R S b w hw0).σ.denote) : Prop :=
  SatW w 0 (intN0 b (c0 + c1)) (intSt false n0N) s

private def IntHonStH (S : Setup) (b : QueryBudget) (w n : ℕ) (hw0 : 0 < w)
    (s : (canonAuIntM5R S b w hw0).σ.denote) : Prop :=
  ∃ N1 : ℕ, SatW w (n / 18) N1 (intSt true n0N) s

private theorem gsupp_bind_step {A : AnsPred pqPrfHmacIface} {Γ : List (Ty pqAtomicSig)}
    {a b : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfHmacIface Γ a)
    (k : Comp pqAtomicOps pqPrfHmacIface (a :: Γ) b) (ρ : Env Γ) {y : b.denote}
    (hy : y ∈ gsupp pqPrfHmacIface A (wireEval (.bind c k) ρ)) :
    ∃ x ∈ gsupp pqPrfHmacIface A (wireEval c ρ), y ∈ gsupp pqPrfHmacIface A (wireEval k (.cons x ρ)) :=
  mem_gsupp_bind hy

private theorem gsupp_ret_eq {A : AnsPred pqPrfHmacIface} {Γ : List (Ty pqAtomicSig)}
    {a : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ a) (ρ : Env Γ) {y : a.denote}
    (hy : y ∈ gsupp pqPrfHmacIface A (wireEval (.ret e) ρ)) :
    y = e.eval ρ :=
  mem_gsupp_pure hy

private theorem caps_intInitLeg (S : Setup) (b : QueryBudget) (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntInitLegC S b))) [] := trivial

private theorem caps_intInitTail (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqPrfHmacIface intInitTailC) [] := trivial

/-! ### Phase 1 & 2: `init` & `finish` -/

section PhaseInitFinDom
attribute [local irreducible] wireEval gsupp checkWp1 checkWp2 checkShort checkHon1 checkHon2
  checkFin evalCompR compLoopCaps compLitsLeBI m5IntSendHC m5IntRecvHC

private theorem int_init_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 := pos64 hs.1.1
    compFitsW w sEnc (pqHmReSampAns w hw0) (canonAuIntM5R S b w hw0).init (.cons () .nil) ∧
    (∀ v ∈ gsupp (auHmJ w hw0) (pqHmReSampAns w hw0)
        (wireEval (canonAuIntM5R S b w hw0).init (.cons () .nil)),
      IntReachW S b w hw0 0 0 v.2) ∧
    exactX (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuIntM5R S b w hw0).init (.cons () .nil) ≤ 1000000000 := by
  intro hw0
  let F := FK S b
  have hCtx : RegimeCtx w 0 (intN0 b 0) F := int_ctx hs (Nat.zero_le _) (Nat.zero_le _)
  have hF0 : EnvFitsW w sEnc (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) := ⟨trivial, trivial⟩
  have hMisc := eval_intMisc S b F
  have hInitC : HmDomOk w (prfHmacM5InitC S b) (.cons (t := (.unit : Ty pqAtomicSig)) () .nil)
      (fun u => SatW w 0 (intN0 b 0) (t := (.prod .unit intShadowStTy))
        ((), ((intM5StShp false n0N, roBothAvlShpW n0N), intArmShp false n0N)) u) 1000000000 :=
    compOkAt_mono (compOkAt_bind hF0
      (compOkAt_of_checkWp1 pqPrfHmacIface rfl hCtx (pqHmHooksDom_sound_plus hs.1.2 (Nat.zero_le _))
        hMisc.1 (caps_intInitLeg S b F) trivial (lits_intInitLeg S b)
        (.cons () .nil) hF0 ⟨trivial, trivial⟩ (cap := 100) (fun _ h => h) (by omega))
      fun x hfx hx =>
        compOkAt_of_checkWp1 pqPrfHmacIface rfl hCtx (pqHmHooksDom_sound_plus hs.1.2 (Nat.zero_le _))
          hMisc.2.2.1 (caps_intInitTail F) trivial
          (compNatLitsOk_hm_of_leBI (intN0_ge4096 b 0) _ hMisc.2.2.2.2.2.2.2.1)
          (.cons x (.cons () .nil)) ⟨hfx, hF0⟩ ⟨hx, trivial, trivial⟩
          (cap := 700000) (fun _ h => h) (by omega)) (fun _ h => h) (by decide)
  have hRaw : HmDomOk w (prfHmacM5_1KeyKindProgH S b).init (.cons () .nil)
      (fun u => SatW w 0 (intN0 b 0) (intSt false n0N) u.2) 1000000000 :=
    compOkAt_mono
      (compOkAt_shadowInitC (prfHmacM5InitC S b) .nil (.cons () .nil)
        hF0 hInitC (fun _ _ => trivial) (fun _ => rfl))
      (fun u hu => ⟨hu.1.2, hu.2.symm ▸ ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩) le_rfl
  have hTr := compOkAt_reSampHm_transport hw0 _ (int_ops_phases S b).1
    (compOkAt_canonPrfHmacC_dom hs.1.1 hs.1.2 (fun _ _ => int_domShort_canon) (fun _ _ h => h)
      (prfHmacM5_1KeyKindProgH S b).init (int_inRange_all S b).1 hF0 hRaw)
  exact ⟨hTr.1, hTr.2.1, hTr.2.2.2⟩

private theorem int_init_hon {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 := pos64 hs.1.1
    ∀ v ∈ gsupp (auHmJ w hw0) HonestHmAnsR
        (wireEval (canonAuIntM5R S b w hw0).init (.cons () .nil)),
      IntHonStH S b w n hw0 v.2 := by
  intro hw0
  let F := FK S b
  refine gsupp_canonPrfHmacC_reSamp_honest hw0 _ (int_inRange_all S b).1 ?_
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hCtx : RegimeCtx w (n / 18) (intN0 b 0) F := int_ctx hs (by omega) (Nat.zero_le _)
  have hF0 : EnvFitsW w sEnc (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) := ⟨trivial, trivial⟩
  have hMisc := eval_intMisc S b F
  obtain ⟨_, hLeg⟩ := compOkAt_of_checkHon1 pqPrfHmacIface rfl hCtx pqHmHooksHonest_sound
    hMisc.2.1 (caps_intInitLeg S b F) trivial (lits_intInitLeg S b) (.cons () .nil) hF0 ⟨trivial, trivial⟩
    (fun _ h => h)
  intro v hv
  dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC, shadowInitC, prfHmacM5InitC] at hv
  obtain ⟨u, hu, huv⟩ := gsupp_bind_step _ _ _ hv
  cases gsupp_ret_eq _ _ huv
  obtain ⟨x, hx, hxu⟩ := gsupp_bind_step _ _ _ hu
  have hfx := compFitsW_val w sEnc _ _ _ hF0 hLeg.1 x hx
  obtain ⟨_, hTail⟩ := compOkAt_of_checkHon1 pqPrfHmacIface rfl hCtx pqHmHooksHonest_sound
    hMisc.2.2.2.1 (caps_intInitTail F) trivial
    (compNatLitsOk_hm_of_leBI (intN0_ge4096 b 0) _ hMisc.2.2.2.2.2.2.2.1)
    (.cons x (.cons () .nil)) ⟨hfx, hF0⟩ ⟨hLeg.2.1 x hx, trivial, trivial⟩ (fun _ h => h)
  exact ⟨intN0 b 0, (hTail.2.1 u hxu).2, ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩

private theorem int_fin_all {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : c0 + c1 ≤ b.q_total)
    (s : (canonAuIntM5R S b w (pos64 hs.1.1)).σ.denote) (bv : Bool)
    (hS : IntReachW S b w (pos64 hs.1.1) c0 c1 s) :
    let hw0 := pos64 hs.1.1
    compFitsW w sEnc (pqHmReSampAns w hw0) (canonAuIntM5R S b w hw0).finish (.cons s (.cons bv .nil)) ∧
    exactX (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuIntM5R S b w hw0).finish (.cons s (.cons bv .nil)) ≤ authM5IntXF b := by
  have hw0 := pos64 hs.1.1
  let F := FK S b
  let k := c0 + c1
  have hS : SatW w 0 (intN0 b k) (intSt false n0N) s := hS
  have hCtx : RegimeCtx w 0 (intN0 b k) F := int_ctx hs (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hFs : ValFitsW w sEnc intShadowStHTy s := valFitsW_of_sat_rshp hCtx (by krfl) hS
  have hF0 : EnvFitsW w sEnc (.cons (t := intShadowStHTy) s (.cons (t := (.bool : Ty pqAtomicSig)) bv .nil)) :=
    ⟨hFs, trivial, trivial⟩
  have hMisc := eval_intMisc S b F
  have hLeg : HmDomOk w
      (rawHmLift1 (m5IntFinishLegC F.K_on)) (.cons s.1.2 .nil) (fun _ => True) (authM5IntXF b) :=
    compOkAt_of_checkFin pqPrfHmacIface rfl hCtx (pqHmHooksDom_sound_plus hs.1.2 (Nat.zero_le _))
      hMisc.2.2.2.2.1 hMisc.2.2.2.2.2.2.2.2.2.2.2 (tagsSmall_int (intN0_ge1 b k) true).2.2.1
      (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hMisc.2.2.2.2.2.2.2.2.2.1)
      (.cons s.1.2 .nil) ⟨hFs.1.2, trivial⟩ ⟨hS.1.2, trivial⟩ (by
        have hKon : F.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
        unfold authM5IntXF
        rw [← hKon]
        have hmul : F.K_on * (F.K_on + 1) = F.K_on * F.K_on + F.K_on := by ring
        rw [hmul]
        omega)
  have hRaw : HmDomOk w
      (prfHmacM5_1KeyKindProgH S b).finish (.cons s (.cons bv .nil)) (fun _ => True) (authM5IntXF b) :=
    compOkAt_shadowFstC (prfHmacM5FinishC F) s.1 s.2 (.cons bv .nil) hF0
      (compOkAt_liftM5Comp1_raw tlPrfHmac (m5IntFinishLegC F.K_on) (.snd .v0)
        (.cons s.1 (.cons (t := .bool) bv .nil)) ⟨hFs.1, trivial, trivial⟩ trivial rfl hLeg)
  have hTr := compOkAt_reSampHm_transport hw0 _ (int_ops_phases S b).2.2
    (compOkAt_canonPrfHmacC_dom hs.1.1 hs.1.2 (fun _ _ => int_domShort_canon) (fun _ _ h => h)
      (prfHmacM5_1KeyKindProgH S b).finish (int_inRange_all S b).2.2 hF0 hRaw)
  exact ⟨hTr.1, hTr.2.2.2⟩

/-! ### Phase 3–5: Unified `handle` (`dom`, `short`, `hon`) & Early-Exit Helpers -/

private theorem intSt_capsOk_f : RShp.capsOk intShadowStHTy (intSt false n0N) = true := by krfl
private theorem intSt_capsOk_t : RShp.capsOk intShadowStHTy (intSt true n0N) = true := by krfl

private theorem int_handle_dom {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : c0 + c1 < b.q_total)
    (s : (canonAuIntM5R S b w (pos64 hs.1.1)).σ.denote) (t : AuthQuery S)
    (hq : ((authGame S).encQ t).length ≤ n)
    (hS : IntReachW S b w (pos64 hs.1.1) c0 c1 s) :
    let hw0 := pos64 hs.1.1
    compFitsW w sEnc (pqHmReSampAns w hw0) (canonAuIntM5R S b w hw0).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    (∀ v ∈ gsupp (auHmJ w hw0) (pqHmReSampAns w hw0)
        (wireEval (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      NoDhSecretsAuth v.1 ∧
      IntReachW S b w hw0 (c0 + if (authGame S).kind t = 0 then 1 else 0)
        (c1 + if (authGame S).kind t = 0 then 0 else 1) v.2 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
        (if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000)) ∧
    compQFit (I := auHmJ w hw0) (pqHmReSampAns w hw0) (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    exactX (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      (if (authGame S).kind t = 0 then
         min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
           (8800 * (authM5IntSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
       else
         min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
           (10000 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000)) := by
  have hw0 := pos64 hs.1.1
  let F := FK S b
  let k := c0 + c1
  have hS : SatW w 0 (intN0 b k) (intSt false n0N) s := hS
  have hAdd : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
      (c1 + if (authGame S).kind t = 0 then 0 else 1) = k + 1 := by
    dsimp only [k]
    clear * -
    split_ifs
    · omega
    · omega
  rcases s with ⟨s1, s2⟩
  have hqPos : 1 ≤ b.q_total := by
    clear * - hk
    omega
  have hCtx : RegimeCtx w 0 (intN0 b k) F := int_ctx hs (Nat.zero_le _) (by
    clear * - hk
    omega)
  have hFs : ValFitsW w sEnc intShadowStHTy (s1, s2) := valFitsW_of_sat_rshp hCtx intSt_capsOk_f hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hF0 : EnvFitsW w sEnc (.cons (t := intShadowStHTy) (s1, s2) (.cons ((authCodec S).qenc t) .nil)) :=
    ⟨hFs, hFq, trivial⟩
  let onCap := min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (8800 * (authM5IntSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
  let offCap := min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (10000 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000)
  let Pout : (authCodec S).R.denote × intShadowStHTy.denote → Prop := fun v =>
    NoDhSecretsAuth v.1 ∧
    SatW w 0 (intN0 b (k + 1)) (intSt false n0N) v.2 ∧
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
      (if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000)
  let capOut : ℕ := if (authGame S).kind t = 0 then onCap else offCap
  have hOnPost : ∀ u : (authCodec S).R.denote × intShadowStHTy.denote,
      (SatW w 0 (intN0 b k) intRespOnOutW u.1 ∧ SatW w 0 (intN0 b k) (intSt false nNext) u.2) →
      NoDhSecretsAuth u.1 ∧ SatW w 0 (intN0 b (k + 1)) (intSt false n0N) u.2 ∧
      (BitCodec.encode ((authCodec S).rdec t u.1)).length ≤ n + 8 * 2 ^ 23 + 2048 := fun u hu =>
    let ⟨hnd, hlen⟩ := intRespOnOutW_noDh_and_len (S := S) (n := n) (t := t) hu.1
    ⟨hnd, sat_intSt_next hu.2, hlen⟩
  have hIdealN := sat_rshp_le (t := shA) (s1 := intIdealShp false n0N) (s2 := intIdealShp false nNext)
    (by krfl) (show SatW w 0 (intN0 b k) (intIdealShp false n0N) s2 from hS.2)
  have hSound := pqHmHooksDom_sound_plus (N0 := intN0 b k) (F := F) hs.1.2 (Nat.zero_le _)
  have hSyncEval := (eval_intMisc S b F).2.2.2.2.2.1
  have hRaw : HmDomOk w
      (prfHmacM5_1KeyKindProgH S b).handle (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil)) Pout capOut :=
    prfHmacM5HandleHC_dispatch (k := k) hs (s1, s2) t hq false (.dom Pout capOut)
      (fun {arg step argShp ts c0b} hc hk0 av hFav hav => by
        simp only [IntDispMode.pred, Pout, capOut, hk0, ↓reduceIte]
        have hCore := compOkAt_of_checkWp2 pqPrfHmacIface rfl hCtx hSound hc.dom hc.caps
          (hc.tags (intN0_ge1 b k)) (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hc.lits)
          (.cons (s1.1.1, av) .nil) ⟨⟨hFs.1.1.1, hFav⟩, trivial⟩ ⟨⟨hS.1.1.1, hav⟩, trivial⟩
          (OutP := fun y => SatW w 0 (intN0 b k) intRespOnOutW y.1 ∧
            SatW w 0 (intN0 b k) (intM5StShp false nNext) y.2)
          (cap := c0b) (fun _ h1 h2 => ⟨h1, h2⟩) (by
            clear * -
            omega)
        exact compOkAt_mono
          (compOkAt_intBaseArm (S := S) _ av (s1, s2) (.cons ((authCodec S).qenc t) .nil) hCore
            ⟨hFav, hFs, hFq, trivial⟩ fun y hy => hOnPost (y.1, ((y.2, s1.1.2), s1.2), s2)
              ⟨hy.1, ⟨⟨hy.2, sat_rshp_to_next_noM (t := roBothAvlTy) (s1 := roBothAvlShpW n0N)
                  (s2 := roBothAvlShpW nNext) (by krfl) (by krfl) hS.1.1.2⟩,
                sat_rshp_le (t := intArmAtomicTy) (s1 := intArmShp false n0N) (s2 := intArmShp false nNext)
                  (by krfl) hS.1.2⟩, hIdealN⟩)
          (fun _ h => h)
          ((intOnWorkBound S b n hqPos (cOn := 0) (cRo := 0) (cCap := 0)
            hc.c0_le (by decide) (by decide) (by decide)).trans' (by
            clear * -
            omega)))
      (fun opk u' iVal bu m0 m1 hk0 _ hFxv hxv => by
        let xv : authSendQAtomicTy.denote := (u'.val, (iVal, (bundleV bu, (m0, m1))))
        simp only [IntDispMode.pred, Pout, capOut, hk0, ↓reduceIte]
        have hEv := eval_intSend_all S F opk
        have hSendC := compOkAt_of_checkWp1 pqPrfHmacIface rfl hCtx hSound
          hEv.1 hEv.2.2.2.2 (tagsSmall_int (intN0_ge1 b k) opk).1
          (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hEv.2.2.2.1)
          (.cons (((s1.1.1, s1.2), xv), s2) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
          ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
          (cap := 6180000000 + 150000000 * F.K_on + 250000 * F.K_ro) (fun _ h => h) (by
            clear * -
            omega)
        exact compOkAt_mono
          (compOkAt_intSendArm (S := S) (b := b) rfl hCtx (intN0_ge4096 b k) hSound false
            intRespOnOutW hSyncEval opk xv s1 s2 t ⟨hFxv, hFs, hFq, trivial⟩ hS.1.1.2 hSendC hOnPost)
          (fun _ h => h)
          ((intOnWorkBound S b n hqPos (c0 := 6181000000) (cOn := 150000000) (cRo := 250000)
            (cCap := 25000000) (by decide) (by decide) (by decide) (by decide)).trans' (by
            dsimp only [F]
            clear * -
            omega)))
      (fun opk k' j oVal msg hk0 _ hFxv hxv => by
        let xv : authRecvQAtomicTy.denote := (k'.val, (j.val, (oVal, preKeyMsgV msg)))
        simp only [IntDispMode.pred, Pout, capOut, hk0, ↓reduceIte]
        have hEv := eval_intRecv_all S F opk
        have hRecvC := compOkAt_of_checkWp1 pqPrfHmacIface rfl hCtx hSound
          hEv.1 hEv.2.2.2.2.2.2 (tagsSmall_int (intN0_ge1 b k) opk).2.1
          (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hEv.2.2.2.2.2.1)
          (.cons (((s1.1.1, s1.2), xv), s2) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
          ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
          (cap := 3300000000 + 900000000 * F.K_on + 250000 * F.K_ro) (fun _ h => h) (by
            clear * -
            omega)
        exact compOkAt_mono
          (compOkAt_intRecvArm (S := S) (b := b) rfl hCtx (intN0_ge4096 b k) hSound false
            intRespOnOutW hSyncEval opk xv s1 s2 t ⟨hFxv, hFs, hFq, trivial⟩ hS.1.1.2 hIdealN hRecvC hOnPost)
          (fun _ h => h)
          ((intOnWorkBound S b n hqPos (c0 := 3301000000) (cOn := 900000000) (cRo := 250000)
            (cCap := 25000000) (by decide) (by decide) (by decide) (by decide)).trans' (by
            dsimp only [F]
            clear * -
            omega)))
      (fun hc hk1 av hFv ha hqS => by
        simp only [IntDispMode.pred, Pout, capOut, hk1, Nat.one_ne_zero, ↓reduceIte]
        have hBody := compOkAt_of_checkWp2 pqPrfHmacIface rfl hCtx hSound hc.dom hc.caps
          (tagsSmall_int (intN0_ge1 b k) true).2.2.2.2
          (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hc.lits)
          (.cons av (.cons s1 (.cons ((authCodec S).qenc t) .nil))) ⟨hFv, hFs.1, hFq, trivial⟩
          ⟨ha, hS.1, hqS, trivial⟩
          (OutP := fun y => SatW w 0 (intN0 b k) respOffOutW y.1 ∧
            SatW w 0 (intN0 b k) ((intM5StShp false nNext, roBothAvlShpW nNext), intArmShp false nNext) y.2)
          (cap := 600000 + 15000000 * (2 * bits F.K_cap + 2)) (fun _ h1 h2 => ⟨h1, h2⟩) (by
            clear * -
            omega)
        exact compOkAt_mono
          (compOkAt_shadowArmC _ av s1 s2 (.cons ((authCodec S).qenc t) .nil) ⟨hFv, hFs, hFq, trivial⟩ hBody)
          (fun ⟨_, _, _⟩ ⟨⟨h1, h2⟩, hs2⟩ => by
            dsimp only at hs2
            subst hs2
            let ⟨hnd, hlen⟩ := respOffOutW_noDh_and_len (S := S) (q := t) h1
            exact ⟨hnd, sat_intSt_next ⟨h2, hIdealN⟩, hlen.trans (by decide)⟩)
          (intOffWorkBound S b n hqPos (by decide) (by decide)))
      (fun ht => by
        subst ht
        simp only [IntDispMode.pred, Pout, capOut, show (authGame S).kind .revealDhSecrets = 0 from rfl, ↓reduceIte]
        exact compOkAt_mono (compOkAt_ret ⟨trivial, trivial⟩
          ⟨trivial, AbsVal.sat_mono pqBaseAbs w intShadowStHTy _ _ (s1, s2)
              (RShp.toAbsVal_mono_N0 (N0 := intN0 b k) (N0' := intN0 b (k + 1))
                (by
                  unfold intN0
                  omega) intShadowStHTy (intSt false n0N)) hS,
            (encode_nat_le12 (k := 0) (by decide)).trans (by
              clear * -
              omega)⟩ (by rfl))
          (fun _ h => h) (Nat.zero_le _))
  have hTr := compOkAt_reSampHm_transport hw0 _ (int_ops_phases S b).2.1
    (compOkAt_canonPrfHmacC_dom hs.1.1 hs.1.2 (fun _ _ => int_domShort_canon) (fun _ _ h => h)
      (prfHmacM5_1KeyKindProgH S b).handle (int_inRange_all S b).2.1 hF0 hRaw)
  exact ⟨hTr.1, fun v hv =>
    let ⟨h1, h2, h3⟩ := hTr.2.1 v hv
    ⟨h1, by
      dsimp only [IntReachW]
      rw [hAdd]
      exact h2, h3⟩,
    hTr.2.2.1, hTr.2.2.2⟩

end PhaseInitFinDom

private theorem prim_earlyNone_letV {A : AnsPred pqPrfHmacIface}
    {Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hk : compQFit A Q (mapComp tlPrfHmac (liftPrimComp (k .zero))) (.cons ((mapExpr e).eval ρ) ρ) ∧
      wireEval (mapComp tlPrfHmac (liftPrimComp (k .zero))) (.cons ((mapExpr e).eval ρ) ρ) = pure y) :
    compQFit A Q (mapComp tlPrfHmac (liftPrimComp (letV e k))) ρ ∧
    wireEval (mapComp tlPrfHmac (liftPrimComp (letV e k))) ρ = pure y :=
  ⟨⟨trivial, fun _ hx => (mem_gsupp_pure hx).symm ▸ hk.1⟩,
   by
     change pure ((mapExpr e).eval ρ) >>= _ = pure y
     rw [pure_bind]
     exact hk.2⟩

private theorem prim_earlyNone_ite {A : AnsPred pqPrfHmacIface}
    {Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    {Γ : List PT} {t : PT} {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqPrimIface Γ t} {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (hb : (mapExpr b).eval ρ = true)
    (hc : compQFit A Q (mapComp tlPrfHmac (liftPrimComp c)) ρ ∧
      wireEval (mapComp tlPrfHmac (liftPrimComp c)) ρ = pure y) :
    compQFit A Q (mapComp tlPrfHmac (liftPrimComp (.ite b c d))) ρ ∧
    wireEval (mapComp tlPrfHmac (liftPrimComp (.ite b c d))) ρ = pure y :=
  ⟨by
     change (if (mapExpr b).eval ρ = true then _ else _)
     rw [hb]
     exact hc.1,
   by
     change (if (mapExpr b).eval ρ = true then _ else _) = _
     rw [hb]
     exact hc.2⟩

section IrredIntRecvNe32
attribute [local irreducible] prepareAuthM5RecvHC m5IntARecvSchedC m5IntSRecvSchedC m5IntBRecvSchedC

private theorem m5IntRecv_short_ne32 (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (s : intShadowStHTy.denote) (xv : authRecvQAtomicTy.denote)
    (hne : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32)) :
    HmQFit (rawHmLift1 (m5IntRecvHC S F opk)) (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil) := by
  have hFalse : ∀ (b1 b2 b3 : Bool) (h1 h2 e1 : Bytes),
      ¬(h1.length = 32 ∧ h2.length = 32 ∧ e1.length = 32) →
      (!(((((b1 && b2) && b3) && decide (h1.length = 32)) && decide (h2.length = 32)) &&
        decide (e1.length = 32))) = true := by
    intro b1 b2 b3 h1 h2 e1 h
    by_cases c1 : h1.length = 32
    · by_cases c2 : h2.length = 32
      · simp [decide_eq_false (show e1.length ≠ 32 from fun c3 => h ⟨c1, c2, c3⟩)]
      · simp [decide_eq_false c2]
    · simp [decide_eq_false c1]
  have hPrep : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
      (ρ : Env (embedCtx Δ)),
      ¬((ρ.get (embedVar (Ext.wk x))).2.2.2.1.1.length = 32 ∧
        (ρ.get (embedVar (Ext.wk x))).2.2.2.1.2.1.length = 32 ∧
        (ρ.get (embedVar (Ext.wk x))).2.2.2.2.1.length = 32) →
      ∀ {k : Comp pqAtomicOps pqPrfHmacIface (_ :: embedCtx Δ) (embedTy RSIntArm)},
        HmQFit k (.cons none ρ) →
        HmQFit (.bind (mapComp tlPrfHmac (liftPrimComp (prepareAuthM5RecvHC false S F.K_on opk mst x sh))) k) ρ := by
    intro Γ₁ Γ₂ Γ₃ Δ _ _ _ mst x sh ρ hne' k hk
    have hBoth : HmQFit (mapComp tlPrfHmac (liftPrimComp (prepareAuthM5RecvHC false S F.K_on opk mst x sh))) ρ ∧
        wireEval (mapComp tlPrfHmac (liftPrimComp (prepareAuthM5RecvHC false S F.K_on opk mst x sh))) ρ =
          pure none := by
      unfold prepareAuthM5RecvHC
      refine prim_earlyNone_letV (prim_earlyNone_letV ?_)
      simp only [Bool.false_eq_true, ↓reduceIte, id_eq]
      refine prim_earlyNone_letV (prim_earlyNone_letV (prim_earlyNone_letV ?_))
      exact prim_earlyNone_ite (hFalse _ _ _ _ _ _ hne') ⟨trivial, rfl⟩
    refine ⟨hBoth.1, fun p? hp? => ?_⟩
    have hpN : p? = none := mem_gsupp_pure
      (Eq.mp (congrArg (p? ∈ gsupp pqPrfHmacIface pqHmShortRawAns ·) hBoth.2) hp?)
    exact hpN.symm ▸ hk
  have hLet : ∀ {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
      {k : Var (a :: Γ) a → Comp pqxdhOps hmI (a :: Γ) b} {ρ : Env (embedCtx Γ)},
      HmQFit (mapComp tlPrfHmac (k .zero)) (.cons ((mapExpr e).eval ρ) ρ) →
      HmQFit (mapComp tlPrfHmac (letV e k)) ρ := fun hk =>
    ⟨trivial, fun _ hx => (mem_gsupp_pure hx).symm ▸ hk⟩
  have hCaseOptNone : ∀ {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
      {e : Expr pqAtomicOps Γ (.opt a)} {nC : Comp pqAtomicOps pqPrfHmacIface Γ b}
      {sC : Comp pqAtomicOps pqPrfHmacIface (a :: Γ) b} {ρ : Env Γ},
      HmQFit nC ρ → e.eval ρ = none → HmQFit (.caseOpt e nC sC) ρ := fun hn he => by
    dsimp only [HmQFit, compQFit] at hn ⊢
    rw [he]
    exact hn
  unfold rawHmLift1 m5IntRecvHC
  refine hLet (hLet (hLet (hLet ?_)))
  refine hPrep _ _ _ _ (by exact hne) ?_
  exact hCaseOptNone trivial rfl

end IrredIntRecvNe32

private theorem compQFit_shadowBindC {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfHmacIface (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    (hPre : HmQFit pre (.cons av (.cons sR (.cons sH ρ))))
    (hPost : ∀ z, HmQFit post (.cons z (.cons av (.cons sR ρ)))) :
    HmQFit (shadowBindC pre post)
      (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)) := by
  unfold shadowBindC
  refine ⟨trivial, fun _ h1 => ⟨trivial, fun _ h2 => ?_⟩⟩
  cases mem_gsupp_pure h1
  cases mem_gsupp_pure h2
  refine ⟨compQFit_compRename_eq _ (pullEnv_cons4 _ _ av sR sH ρ rfl rfl rfl fun _ => rfl) hPre,
    fun z _ => ⟨⟨trivial, fun _ ht1 => ?_⟩, fun _ _ => trivial⟩⟩
  cases mem_gsupp_pure ht1
  exact compQFit_compRename_eq _ (pullEnv_cons4 _ _ z.1 av sR ρ rfl rfl rfl fun _ => rfl) (hPost z.1)

private theorem compQFit_liftM5Comp1 {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps hmI [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    (hQ : HmQFit (rawHmLift1 c) (.cons (e.eval ρ) .nil)) :
    HmQFit (liftM5Comp1 tlPrfHmac c e) ρ := by
  unfold liftM5Comp1
  refine ⟨trivial, fun x hx => ?_⟩
  cases mem_gsupp_pure hx
  exact compQFit_compRename_eq
    (fun {u} (v : Var [embedTy a] u) =>
      match v with
      | .zero => .zero)
    (pullEnv_of_get _ _ (.cons (e.eval ρ) .nil) fun _ v => by
      cases v with
      | zero => rfl
      | succ u => nomatch u) hQ

private theorem gsupp_shadowBindC {A : AnsPred pqPrfHmacIface}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfHmacIface (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    {v : (Ty.prod r (.prod σR sh)).denote}
    (hv : v ∈ gsupp pqPrfHmacIface A
      (wireEval (shadowBindC pre post) (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)))) :
    ∃ z ∈ gsupp pqPrfHmacIface A (wireEval pre (.cons av (.cons sR (.cons sH ρ)))),
      ∃ q ∈ gsupp pqPrfHmacIface A (wireEval post (.cons z.1 (.cons av (.cons sR ρ)))),
        v = (q.1, (q.2, z.2)) := by
  unfold shadowBindC at hv
  dsimp only [wireEval] at hv
  obtain ⟨_, h1, hv⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure h1
  obtain ⟨_, h2, hv⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure h2
  obtain ⟨z, hz, hv⟩ := mem_gsupp_bind hv
  rw [compRename_eq_renameM, wireEval_renameM _ _ _ _ (fun _ w => (pullEnv_get _ _ w).symm),
    pullEnv_cons4 _ _ av sR sH ρ rfl rfl rfl fun _ => rfl] at hz
  obtain ⟨q, hq1, hq2⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure hq2
  obtain ⟨_, ht1, hq1⟩ := mem_gsupp_bind hq1
  cases mem_gsupp_pure ht1
  rw [compRename_eq_renameM, wireEval_renameM _ _ _ _ (fun _ w => (pullEnv_get _ _ w).symm),
    pullEnv_cons4 _ _ z.1 av sR ρ rfl rfl rfl fun _ => rfl] at hq1
  exact ⟨z, hz, q, hq1, rfl⟩

private theorem gsupp_liftM5Comp1 {A : AnsPred pqPrfHmacIface} {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps hmI [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {z : (embedTy b).denote}
    (hz : z ∈ gsupp pqPrfHmacIface A (wireEval (liftM5Comp1 tlPrfHmac c e) ρ)) :
    z ∈ gsupp pqPrfHmacIface A (wireEval (rawHmLift1 c) (.cons (e.eval ρ) .nil)) := by
  unfold liftM5Comp1 at hz
  dsimp only [wireEval] at hz
  obtain ⟨_, hx, hz⟩ := mem_gsupp_bind hz
  cases mem_gsupp_pure hx
  dsimp only [rawHmLift1]
  have h1 := wireEval_renameM (mapComp tlPrfHmac c)
    (fun {u} (v : Var [embedTy a] u) =>
      match v with
      | .zero => .zero)
    (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ)
    (fun _ w => by
      cases w with
      | zero => rfl
      | succ u => nomatch u)
  rw [compRename_eq_renameM] at hz
  exact h1 ▸ hz

private theorem gsupp_bind_ret {A : AnsPred pqPrfHmacIface} {Γ : List (Ty pqAtomicSig)}
    {a b : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfHmacIface Γ a)
    (e : Expr pqAtomicOps (a :: Γ) b) (ρ : Env Γ) {y : b.denote}
    (hy : y ∈ gsupp pqPrfHmacIface A (wireEval (.bind c (.ret e)) ρ)) :
    ∃ x ∈ gsupp pqPrfHmacIface A (wireEval c ρ), y = e.eval (.cons x ρ) := by
  dsimp only [wireEval] at hy
  obtain ⟨x, hx, he⟩ := mem_gsupp_bind hy
  exact ⟨x, hx, mem_gsupp_pure he⟩

section PhaseHandleShort
attribute [local irreducible] wireEval gsupp checkWp1 checkWp2 checkShort checkHon1 checkHon2
  checkFin evalCompR compLoopCaps compLitsLeBI m5IntSendHC m5IntRecvHC

private theorem int_handle_short {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : c0 + c1 < b.q_total)
    (s : (canonAuIntM5R S b w (pos64 hs.1.1)).σ.denote) (t : AuthQuery S)
    (hk0 : (authGame S).kind t = 0) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : IntReachW S b w (pos64 hs.1.1) c0 c1 s) :
    let hw0 := pos64 hs.1.1
    compQFit (I := auHmJ w hw0) (pqHmShortReSampAns w hw0) AuHmShortDom
      (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  have hw0 := pos64 hs.1.1
  let k := c0 + c1
  have hS : SatW w 0 (intN0 b k) (intSt false n0N) s := hS
  rcases s with ⟨s1, s2⟩
  refine compQFit_canonPrfHmacC_reSamp_short hw0 _ (int_inRange_all S b).2.1 ?_
  let F := FK S b
  have hCtx : RegimeCtx w 0 (intN0 b k) F := int_ctx hs (Nat.zero_le _) (by
    clear * - hk
    omega)
  have hFs : ValFitsW w sEnc intShadowStHTy (s1, s2) := valFitsW_of_sat_rshp hCtx intSt_capsOk_f hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hSyncQ : ∀ {a : Ty pqAtomicSig} (xv : a.denote) (z : (embedTy RSIntArm).denote),
      HmQFit
        (.bind (syncM5ShadowRespC (I := pqPrfHmacIface) F.K_cap (.fst .v0) (.snd (.fst .v2)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))
        (.cons z (.cons xv (.cons s1 (.cons ((authCodec S).qenc t) .nil)))) := fun _ _ =>
    ⟨compQFit_syncM5ShadowResp (I := pqPrfHmacIface) F.K_cap (syncBodyC_noQ F.K_cap) (.fst .v0) (.snd (.fst .v2)) _,
      fun _ _ => trivial⟩
  exact prfHmacM5HandleHC_dispatch (k := k) hs (s1, s2) t hq false .short
    (fun hc _ av hFav hav => by
      obtain ⟨_, hOK⟩ := compOkAt_of_checkShort pqPrfHmacIface rfl hCtx (pqHmHooksShort_sound (Nat.zero_le _))
        hc.short hc.caps (hc.tags (intN0_ge1 b k))
        (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hc.lits)
        (.cons (s1.1.1, av) .nil) ⟨⟨hFs.1.1.1, hFav⟩, trivial⟩ ⟨⟨hS.1.1.1, hav⟩, trivial⟩
      exact (compOkAt_intBaseArm (S := S) _ av (s1, s2) (.cons ((authCodec S).qenc t) .nil) hOK
        ⟨hFav, hFs, hFq, trivial⟩ (Pout := fun _ => True) fun _ _ => trivial).2.2.1)
    (fun opk u' iVal bu m0 m1 _ _ hFxv hxv =>
      let xv : authSendQAtomicTy.denote := (u'.val, (iVal, (bundleV bu, (m0, m1))))
      let hEv := eval_intSend_all S F opk
      compQFit_shadowBindC _ _ xv s1 s2 (.cons ((authCodec S).qenc t) .nil)
        (compQFit_liftM5Comp1 (m5IntSendHC S F opk) _ _
          (compOkAt_of_checkShort pqPrfHmacIface rfl hCtx (pqHmHooksShort_sound (Nat.zero_le _))
            hEv.2.1 hEv.2.2.2.2 (tagsSmall_int (intN0_ge1 b k) opk).1
            (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hEv.2.2.2.1)
            (.cons (((s1.1.1, s1.2), xv), s2) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
            ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩).choose_spec.2.2.1) (hSyncQ xv))
    (fun opk k' j oVal msg _ _ hFxv hxv => by
      let xv : authRecvQAtomicTy.denote := (k'.val, (j.val, (oVal, preKeyMsgV msg)))
      have hQ : HmQFit (rawHmLift1 (m5IntRecvHC S F opk)) (.cons (((s1.1.1, s1.2), xv), s2) .nil) := by
        by_cases h32 : xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32
        · have hEv := eval_intRecv_all S F opk
          have hxv32 : SatW w 0 (intN0 b k) recvShLen32 xv :=
            ⟨hxv.1, hxv.2.1, hxv.2.2.1,
             ⟨sat_pbDom (show xv.2.2.2.1.1.length ≤ 32 from h32.1.le),
              sat_pbDom (show xv.2.2.2.1.2.1.length ≤ 32 from h32.2.1.le),
              hxv.2.2.2.1.2.2.1, hxv.2.2.2.1.2.2.2.1, hxv.2.2.2.1.2.2.2.2.1, hxv.2.2.2.1.2.2.2.2.2⟩,
             sat_pbDom (show xv.2.2.2.2.1.length ≤ 32 from h32.2.2.le), hxv.2.2.2.2.2.1, hxv.2.2.2.2.2.2⟩
          exact (compOkAt_of_checkShort pqPrfHmacIface rfl hCtx (pqHmHooksShort_sound (Nat.zero_le _))
            hEv.2.1 hEv.2.2.2.2.2.2 (tagsSmall_int (intN0_ge1 b k) opk).2.1
            (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hEv.2.2.2.2.2.1)
            (.cons (((s1.1.1, s1.2), xv), s2) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
            ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv32⟩, hS.2⟩, trivial⟩).choose_spec.2.2.1
        · exact m5IntRecv_short_ne32 S F opk (s1, s2) xv h32
      exact compQFit_shadowBindC _ _ xv s1 s2 (.cons ((authCodec S).qenc t) .nil)
        ⟨compQFit_liftM5Comp1 (m5IntRecvHC S F opk) _ _ hQ, fun _ _ => trivial⟩ (hSyncQ xv))
    (fun _ hk1 _ _ _ _ => absurd (hk0.symm.trans hk1) (by decide))
    (fun _ => trivial)

end PhaseHandleShort

section IrredIntSendNe
attribute [local irreducible] prepareAuthM5SendHC m5IntASendTailHC m5IntSSendTailHC

private theorem m5IntSend_hon_ne {S : Setup} {w M N0 : ℕ} {F : AuthKindFuels} (opk : Bool)
    {s : intShadowStHTy.denote} {xv : authSendQAtomicTy.denote}
    (hne : xv.2.2.2.1.length ≠ xv.2.2.2.2.length) (hS : SatW w M N0 (intSt true n0N) s)
    {v : (embedTy RSIntArmH).denote}
    (hv : v ∈ gsupp pqPrfHmacIface HonestHmAnsR
      (wireEval (rawHmLift1 (m5IntSendHC S F opk)) (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil))) :
    v.1.1.1 = aNoneAtomicE.eval (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) ∧
    v.1.1.2 = s.1.1.1 ∧ v.2 = s.2 ∧ SatW w M N0 (intArmShp true nNext) v.1.2 := by
  have hLet : ∀ {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
      {k : Var (a :: Γ) a → Comp pqxdhOps hmI (a :: Γ) b}
      {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote},
      y ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval (mapComp tlPrfHmac (letV e k)) ρ) →
      ∃ x, x = (mapExpr e).eval ρ ∧
        y ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval (mapComp tlPrfHmac (k .zero)) (.cons x ρ)) :=
    fun h =>
      let ⟨x, hx, hy⟩ := mem_gsupp_bind h
      ⟨x, mem_gsupp_pure hx, hy⟩
  have hIte : ∀ {Γ : List PT} {b : PT} {cond : Expr pqxdhOps Γ .bool}
      {tC fC : Comp pqxdhOps hmI Γ b} {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote},
      y ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval (mapComp tlPrfHmac (.ite cond tC fC)) ρ) →
      y ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval (mapComp tlPrfHmac tC) ρ) ∨
      y ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval (mapComp tlPrfHmac fC) ρ) :=
    fun h => by
      dsimp only [mapComp, wireEval] at h
      split_ifs at h
      · exact Or.inl h
      · exact Or.inr h
  have hCaseOptNone : ∀ {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ (.opt a)}
      {nC : Comp pqxdhOps hmI Γ b} {sC : Comp pqxdhOps hmI (a :: Γ) b}
      {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote},
      y ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval (mapComp tlPrfHmac (.caseOpt e nC sC)) ρ) →
      (mapExpr e).eval ρ = none →
      y ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval (mapComp tlPrfHmac nC) ρ) :=
    fun h he => by
      dsimp only [mapComp, wireEval] at h
      rw [he] at h
      exact h
  have hPrep : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (idealFreshAead : Expr pqxdhOps Δ .bool)
      (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) (ρ : Env (embedCtx Δ)),
      (ρ.get (embedVar (Ext.wk x))).2.2.2.1.length ≠ (ρ.get (embedVar (Ext.wk x))).2.2.2.2.length →
      ∀ p?, p? ∈ gsupp pqPrfHmacIface HonestHmAnsR
        (wireEval (mapComp tlPrfHmac (liftPrimComp
          (prepareAuthM5SendHC false S F.K_on F.K_ro opk idealFreshAead mst x))) ρ) →
      p? = none :=
    fun idealFreshAead mst x ρ hne' p? hp? => by
      have hBoth : compQFit HonestHmAnsR (fun _ _ => True)
          (mapComp tlPrfHmac (liftPrimComp (prepareAuthM5SendHC false S F.K_on F.K_ro opk idealFreshAead mst x))) ρ ∧
          wireEval (mapComp tlPrfHmac (liftPrimComp
            (prepareAuthM5SendHC false S F.K_on F.K_ro opk idealFreshAead mst x))) ρ = pure none := by
        unfold prepareAuthM5SendHC
        refine prim_earlyNone_letV (prim_earlyNone_letV ?_)
        simp only [Bool.false_eq_true, ↓reduceIte, id_eq]
        refine prim_earlyNone_letV (prim_earlyNone_letV (prim_earlyNone_letV
          (prim_earlyNone_letV (prim_earlyNone_letV (prim_earlyNone_letV ?_)))))
        refine prim_earlyNone_ite ?_ ⟨trivial, rfl⟩
        change (!decide ((ρ.get (embedVar (Ext.wk x))).2.2.2.1.length =
          (ρ.get (embedVar (Ext.wk x))).2.2.2.2.length)) = true
        simp [decide_eq_false hne']
      exact mem_gsupp_pure (Eq.mp (congrArg (p? ∈ gsupp pqPrfHmacIface HonestHmAnsR ·) hBoth.2) hp?)
  dsimp only [rawHmLift1, m5IntSendHC] at hv
  obtain ⟨mst0, hmst, hv⟩ := hLet hv
  obtain ⟨arm0, harm, hv⟩ := hLet hv
  obtain ⟨x0, hx0, hv⟩ := hLet hv
  obtain ⟨sh0, hsh, hv⟩ := hLet hv
  obtain ⟨_, _, hv⟩ := hLet hv
  have hArmS : SatW w M N0 (t := intArmAtomicTy) (intArmShp true n0N) arm0 := harm.symm ▸ hS.1.2
  rcases hIte hv with ht | hf
  · have hret := mem_gsupp_pure ht
    subst hret
    exact ⟨rfl, hmst, hsh, sat_intArmH_bumpSendCount_var (.succ (.succ (.succ .zero))) _ hArmS⟩
  · obtain ⟨p?, hp?, hk⟩ := mem_gsupp_bind hf
    have hpN := hPrep _ _ _ _ (by
      dsimp only [Env.get, embedVar, Ext.wk]
      rw [hx0]
      exact hne) p? hp?
    have hn := hCaseOptNone hk hpN
    have hret := mem_gsupp_pure hn
    subst hret
    exact ⟨rfl, hmst, hsh, sat_intArmH_bumpSendCount_var (.succ (.succ (.succ (.succ .zero)))) _ hArmS⟩

end IrredIntSendNe

section PhaseHon
attribute [local irreducible] wireEval gsupp checkWp1 checkWp2 checkShort checkHon1 checkHon2
  checkFin evalCompR compLoopCaps compLitsLeBI m5IntSendHC m5IntRecvHC

private theorem int_sendArm_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    (s : intShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w (n / 18) (intN0 b k) (intSt true n0N) s)
    (opk : Bool) (u' : Fin S.N_id) (iVal : ℕ) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hEq : (∃ i : Fin S.N_send_opk, i.val = iVal ∧ t = .sendOPK u' i bu m0 m1) ∨
           (∃ i : Fin S.N_send_no_opk, i.val = iVal ∧ t = .sendNoOPK u' i bu m0 m1)) :
    ∀ v ∈ gsupp pqPrfHmacIface HonestHmAnsR
        (wireEval (m5IntSendArmHC S (FK S b) opk)
          (.cons (u'.val, (iVal, (bundleV bu, (m0, m1))))
            (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
      SatW w (n / 18) (intN0 b (k + 1)) (intSt true n0N) v.2 := by
  rcases s with ⟨s1, s2⟩
  let F := FK S b
  let xv : authSendQAtomicTy.denote := (u'.val, (iVal, (bundleV bu, (m0, m1))))
  change ∀ v ∈ gsupp pqPrfHmacIface HonestHmAnsR
      (wireEval (m5IntSendArmHC S F opk) (.cons xv (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil)))), _
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hCtx : RegimeCtx w (n / 18) (intN0 b k) F := int_ctx hs (by
    clear * - hn
    omega) (by
    clear * - hk
    omega)
  have hFs : ValFitsW w sEnc intShadowStHTy (s1, s2) := valFitsW_of_sat_rshp hCtx intSt_capsOk_t hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hFxv : ValFitsW w sEnc authSendQAtomicTy xv := by
    rcases hEq with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact hFq
    · exact hFq
  have hSyncEval := (eval_intMisc S b F).2.2.2.2.2.2.1
  by_cases hmEq : m0.length = m1.length
  · have hM : m0.length ≤ n / 18 := by
      rcases hEq with ⟨i, _, ht⟩ | ⟨i, _, ht⟩
      · exact (auth_sendQ_len_le hq).1 u' i bu m0 m1 ht hmEq
      · exact (auth_sendQ_len_le hq).2 u' i bu m0 m1 ht hmEq
    have hqH := authQuerySendShpH_sat (w := w) (M := n / 18) (idx := 0) hs.2.2.2.1 (intN0_ge32 b k) hn t
      (by
        rcases hEq with ⟨i, _, hte⟩ | ⟨i, _, hte⟩
        · exact Or.inl ⟨u', i, bu, m0, m1, hte, hM, hmEq.symm.le.trans hM⟩
        · exact Or.inr ⟨u', i, bu, m0, m1, hte, hM, hmEq.symm.le.trans hM⟩) hq
    have hxv : SatW w (n / 18) (intN0 b k) sendShH xv := by
      rcases hEq with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
      · exact hqH
      · exact hqH
    have hEv := eval_intSend_all S F opk
    obtain ⟨_, hSendC⟩ := compOkAt_of_checkHon1 pqPrfHmacIface rfl hCtx pqHmHooksHonest_sound
      hEv.2.2.1 hEv.2.2.2.2 (tagsSmall_int (intN0_ge1 b k) opk).1
      (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hEv.2.2.2.1)
      (.cons (((s1.1.1, s1.2), xv), s2) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩ (fun _ h => h)
    exact (compOkAt_intSendArm (S := S) (b := b) rfl hCtx (intN0_ge4096 b k) pqHmHooksHonest_sound true
      (intRespSendOutH S) hSyncEval opk xv s1 s2 t ⟨hFxv, hFs, hFq, trivial⟩ hS.1.1.2 hSendC
      fun _ ⟨h1, h2⟩ => ⟨encode_rdec_le_of_intRespSendOutH hs.2.1 t h1, sat_intSt_next h2⟩).2.1
  · intro v hv
    obtain ⟨z, hz, q, hq1, rfl⟩ := gsupp_shadowBindC _ _ xv s1 s2 (.cons ((authCodec S).qenc t) .nil) hv
    obtain ⟨p, hpg, rfl⟩ := gsupp_bind_ret _ _ _ hq1
    obtain ⟨hr1, hr2, hr3, hr4⟩ := m5IntSend_hon_ne (F := F) opk hmEq hS (gsupp_liftM5Comp1 _ _ _ hz)
    have hFz1 : ValFitsW w sEnc (embedTy RSIntArm) z.1 :=
      ⟨⟨by
        rw [hr1]
        trivial, hr2.symm ▸ hFs.1.1.1⟩, valFitsW_of_sat_rshp hCtx (by krfl) hr4⟩
    have hr1S : SatW w (n / 18) (intN0 b k) (t := authRespAtomicTy) (intRespSendOutH S) z.1.1.1 := by
      rw [hr1]
      trivial
    have hSync := compOkAt_intSync (S := S) (b := b) rfl hCtx (intN0_ge4096 b k) pqHmHooksHonest_sound
      true (intRespSendOutH S) hSyncEval
      (.cons z.1 (.cons xv (.cons s1 (.cons ((authCodec S).qenc t) .nil))))
      ⟨hFz1, hFxv, hFs.1, hFq, trivial⟩ (.fst .v0) (.snd (.fst .v2)) trivial trivial rfl rfl
      ⟨hr1S, hr2.symm ▸ sat_rshp_le (t := authM5AtomicTy) (s1 := intM5StShp true n0N)
        (s2 := intM5StShp true nNext) (by krfl) hS.1.1.1⟩ hS.1.1.2
    obtain ⟨hps1, hps2⟩ := hSync.2.1 p hpg
    exact ⟨encode_rdec_le_of_intRespSendOutH hs.2.1 t hps1,
      sat_intSt_next ⟨⟨hps2, hr4⟩, hr3.symm ▸ sat_rshp_le (t := shA) (s1 := intIdealShp true n0N)
        (s2 := intIdealShp true nNext) (by krfl) hS.2⟩⟩

private theorem int_recvArm_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    (s : intShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w (n / 18) (intN0 b k) (intSt true n0N) s)
    (opk : Bool) (k' : Fin S.N_id) (j : Fin S.N_recv) (oVal : ℕ) (msg : PreKeyMsg)
    (hEq : (∃ o : Fin S.N_opk, o.val = oVal ∧ t = .recvOPK k' j o msg) ∨
           (∃ l : Fin S.N_no_opk, l.val = oVal ∧ t = .recvNoOPK k' j l msg)) :
    ∀ u ∈ gsupp pqPrfHmacIface HonestHmAnsR
        (wireEval (m5IntRecvArmHC S (FK S b) opk)
          (.cons (k'.val, (j.val, (oVal, preKeyMsgV msg)))
            (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      (BitCodec.encode ((authCodec S).rdec t u.1)).length ≤ n ∧
      SatW w (n / 18) (intN0 b (k + 1)) (intSt true n0N) u.2 := by
  let F := FK S b
  let xv : authRecvQAtomicTy.denote := (k'.val, (j.val, (oVal, preKeyMsgV msg)))
  change ∀ u ∈ gsupp pqPrfHmacIface HonestHmAnsR
      (wireEval (m5IntRecvArmHC S F opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))), _
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hCtx0 : RegimeCtx w (n / 18) (intN0 b k) F := int_ctx hs (by
    clear * - hn
    omega) (by
    clear * - hk
    omega)
  have hFs : ValFitsW w sEnc intShadowStHTy s := valFitsW_of_sat_rshp hCtx0 (by krfl) hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hFxv : ValFitsW w sEnc authRecvQAtomicTy xv := by
    rcases hEq with ⟨o, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
    · exact hFq
    · exact hFq
  have hEv := eval_intRecv_all S F opk
  have hCore : ∀ {M : ℕ} (hM : M ≤ 2 ^ 17) (hSM : SatW w M (intN0 b k) (intSt true n0N) s)
      (inR : RShp authRecvQAtomicTy) (outR : RShp authRespAtomicTy),
      checkHon1 ((outR, intM5StShp true nNext), intArmShp true nNext)
        (evalCompR pqPrfHmacIface pqHmHooksHonest true (tsRecv opk)
          (env1 ((((intM5StShp true n0N, intArmShp true n0N), inR), intIdealShp true n0N)))
          (rawHmLift1 (m5IntRecvHC S F opk))) = true →
      SatW w M (intN0 b k) inR xv →
      ∀ u ∈ gsupp pqPrfHmacIface HonestHmAnsR
          (wireEval (m5IntRecvArmHC S F opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))),
        SatW w M (intN0 b k) outR u.1 ∧ SatW w M (intN0 b (k + 1)) (intSt true n0N) u.2 :=
    fun {M} hM hSM inR outR hCert hxv => by
      have hCtxM : RegimeCtx w M (intN0 b k) F := int_ctx hs hM (by
        clear * - hk
        omega)
      obtain ⟨_, hRecv⟩ := compOkAt_of_checkHon1 pqPrfHmacIface rfl hCtxM pqHmHooksHonest_sound
        hCert hEv.2.2.2.2.2.2 (tagsSmall_int (intN0_ge1 b k) opk).2.1
        (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hEv.2.2.2.2.2.1)
        (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
        ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
        ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxv⟩, hSM.2⟩, trivial⟩ (fun _ h => h)
      exact (compOkAt_intRecvArm (S := S) (b := b) rfl hCtxM (intN0_ge4096 b k) pqHmHooksHonest_sound
        true outR (eval_intMisc S b F).2.2.2.2.2.2.1 opk xv s.1 s.2 t ⟨hFxv, hFs, hFq, trivial⟩ hSM.1.1.2
        (sat_rshp_le (t := shA) (s1 := intIdealShp true n0N) (s2 := intIdealShp true nNext) (by krfl) hSM.2)
        hRecv fun _ ⟨h1, h2⟩ => ⟨h1, sat_intSt_next h2⟩).2.1
  have hSt : ∀ u ∈ gsupp pqPrfHmacIface HonestHmAnsR
      (wireEval (m5IntRecvArmHC S F opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      SatW w (n / 18) (intN0 b (k + 1)) (intSt true n0N) u.2 := by
    have hk0 : (authGame S).kind t = 0 := by
      rcases hEq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · rfl
      · rfl
    have hqOn := authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 (intN0_ge32 b k) t hk0
      (hq.trans hs.2.2.1)
    have hxv0 : SatW w 0 (intN0 b k) recvShW xv := by
      rcases hEq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact hqOn
      · exact hqOn
    exact imp_gsupp (hCore (by omega) hS recvShW _ hEv.2.2.2.1
      (sat_rshp_mono_noM (by krfl) le_rfl hxv0)) fun _ h => h.2
  refine gsupp_and ?_ hSt
  by_cases hkem : 165 ≤ msg.hdr.kemCt.length
  · let M := max (n / 18) msg.aeadCt.length
    have hMle : M ≤ 2 ^ 17 := by
      have hct : msg.aeadCt.length ≤ n / 9 := by
        rcases hEq with ⟨o, _, ht⟩ | ⟨l, _, ht⟩
        · exact (auth_recvQ_ct_le hq).1 k' j o msg ht
        · exact (auth_recvQ_ct_le hq).2 k' j l msg ht
      dsimp only [M]
      omega
    have hSM := AbsVal.sat_mono pqBaseAbs w _ _ _ s
      (rshp_toAbsVal_mono_M (le_max_left (n / 18) msg.aeadCt.length) _ _) hS
    have hqH := authQueryRecvShpH_sat (w := w) (M := M) (idx := 0) hs.2.2.2.1 (intN0_ge32 b k) hn t
      (by
        rcases hEq with ⟨o, _, hte⟩ | ⟨l, _, hte⟩
        · exact Or.inl ⟨k', j, o, msg, hte, le_max_right _ _⟩
        · exact Or.inr ⟨k', j, l, msg, hte, le_max_right _ _⟩) hq
    have hxv : SatW w M (intN0 b k) recvShH xv := by
      rcases hEq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact hqH
      · exact hqH
    exact imp_gsupp (hCore hMle hSM recvShH (respRecvOutH S) hEv.2.2.1 hxv)
      fun _ h => encode_rdec_le_of_respRecvOutH hs.2.1 hq hkem
        (by
          rcases hEq with ⟨o, _, hte⟩ | ⟨l, _, hte⟩
          · exact Or.inl ⟨o, hte⟩
          · exact Or.inr ⟨l, hte⟩) h.1
  · have hqH := authQueryRecvShortKemShpH_sat (w := w) (M := n / 18) (idx := 0) hs.2.2.2.1
      (intN0_ge32 b k) hn t
      (by
        rcases hEq with ⟨o, _, hte⟩ | ⟨l, _, hte⟩
        · exact Or.inl ⟨k', j, o, msg, hte, by omega⟩
        · exact Or.inr ⟨k', j, l, msg, hte, by omega⟩) hq
    have hxv : SatW w (n / 18) (intN0 b k) recvShShortH xv := by
      rcases hEq with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact hqH
      · exact hqH
    exact imp_gsupp (hCore (by omega) hS recvShShortH (respRecvShortKemOutH S) hEv.2.2.2.2.1 hxv)
      fun u h => encode_rdec_le_of_respFitR hs.2.1 t hq u.1 (respRecvShortKemOutH_to_respFitR (q := t) h.1)

private theorem int_handle_hon {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : c0 + c1 < b.q_total)
    (s : (canonAuIntM5R S b w (pos64 hs.1.1)).σ.denote) (t : AuthQuery S)
    (hq : ((authGame S).encQ t).length ≤ n)
    (hR : IntReachW S b w (pos64 hs.1.1) c0 c1 s)
    (hHon : IntHonStH S b w n (pos64 hs.1.1) s) :
    let hw0 := pos64 hs.1.1
    ∀ v ∈ gsupp (auHmJ w hw0) HonestHmAnsR
        (wireEval (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
      IntHonStH S b w n hw0 v.2 := by
  have hw0 := pos64 hs.1.1
  let k := c0 + c1
  obtain ⟨_, hSH⟩ := hHon
  have hS : SatW w (n / 18) (intN0 b k) (intSt true n0N) s :=
    sat_replace_N0_of_natLeB intShadowStHTy (intSt false n0N) (intSt true n0N) (by krfl) s hR hSH
  suffices ∀ v ∈ gsupp (auHmJ w hw0) HonestHmAnsR
      (wireEval (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
      SatW w (n / 18) (intN0 b (k + 1)) (intSt true n0N) v.2 from
    fun v hv =>
      let ⟨h1, h2⟩ := this v hv
      ⟨h1, intN0 b (k + 1), h2⟩
  let F := FK S b
  refine gsupp_canonPrfHmacC_reSamp_honest hw0 _ (int_inRange_all S b).2.1 ?_
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hCtx : RegimeCtx w (n / 18) (intN0 b k) F := int_ctx hs (by
    clear * - hn
    omega) (by
    clear * - hk
    omega)
  have hFs : ValFitsW w sEnc intShadowStHTy s := valFitsW_of_sat_rshp hCtx (by krfl) hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  let Ph : (authCodec S).R.denote × intShadowStHTy.denote → Prop := fun v =>
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
    SatW w (n / 18) (intN0 b (k + 1)) (intSt true n0N) v.2
  have hPost : ∀ v : (authCodec S).R.denote × intShadowStHTy.denote,
      (SatW w (n / 18) (intN0 b k) (respBaseOutH S) v.1 ∧
       SatW w (n / 18) (intN0 b k) (intSt true nNext) v.2) → Ph v :=
    fun v hy => ⟨encode_rdec_le_of_respFitR hs.2.1 t hq v.1 (respBaseOutH_to_respFitR hy.1),
      sat_intSt_next hy.2⟩
  have hIdealN := sat_rshp_le (t := shA) (s1 := intIdealShp true n0N) (s2 := intIdealShp true nNext)
    (by krfl) hS.2
  exact prfHmacM5HandleHC_dispatch (k := k) hs s t hq true (.hon Ph)
    (fun hc _ av hFav hav => by
      obtain ⟨_, hOK⟩ := compOkAt_of_checkHon2 pqPrfHmacIface rfl hCtx pqHmHooksHonest_sound
        hc.hon hc.caps (hc.tags (intN0_ge1 b k))
        (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hc.lits)
        (.cons (s.1.1.1, av) .nil) ⟨⟨hFs.1.1.1, hFav⟩, trivial⟩ ⟨⟨hS.1.1.1, hav⟩, trivial⟩
        (OutP := fun y => SatW w (n / 18) (intN0 b k) (respBaseOutH S) y.1 ∧
          SatW w (n / 18) (intN0 b k) (intM5StShp true nNext) y.2)
        (fun _ h1 h2 => ⟨h1, h2⟩)
      exact (compOkAt_intBaseArm (S := S) _ av s (.cons ((authCodec S).qenc t) .nil) hOK
        ⟨hFav, hFs, hFq, trivial⟩ fun _ hy => hPost _
          ⟨hy.1, ⟨⟨hy.2, sat_rshp_to_next_noM (t := roBothAvlTy) (s1 := roBothAvlShpW n0N)
              (s2 := roBothAvlShpW nNext) (by krfl) (by krfl) hS.1.1.2⟩,
            sat_rshp_le (t := intArmAtomicTy) (s1 := intArmShp true n0N) (s2 := intArmShp true nNext)
              (by krfl) hS.1.2⟩, hIdealN⟩).2.1)
    (fun opk u' iVal bu m0 m1 _ hEq _ _ => int_sendArm_hon hs hk s t hq hS opk u' iVal bu m0 m1 hEq)
    (fun opk k' j oVal msg _ hEq _ _ => int_recvArm_hon hs hk s t hq hS opk k' j oVal msg hEq)
    (fun hc _ av hFv ha hqS => by
      obtain ⟨_, hBody⟩ := compOkAt_of_checkHon2 pqPrfHmacIface rfl hCtx pqHmHooksHonest_sound
        hc.hon hc.caps (tagsSmall_int (intN0_ge1 b k) true).2.2.2.2
        (compNatLitsOk_hm_of_leBI (intN0_ge4096 b k) _ hc.lits)
        (.cons av (.cons s.1 (.cons ((authCodec S).qenc t) .nil))) ⟨hFv, hFs.1, hFq, trivial⟩
        ⟨ha, hS.1, hqS, trivial⟩
        (OutP := fun y => SatW w (n / 18) (intN0 b k) (respBaseOutH S) y.1 ∧
          SatW w (n / 18) (intN0 b k) ((intM5StShp true nNext, roBothAvlShpW nNext), intArmShp true nNext) y.2)
        (fun _ h1 h2 => ⟨h1, h2⟩)
      exact (compOkAt_mono
        (compOkAt_shadowArmC _ av s.1 s.2 (.cons ((authCodec S).qenc t) .nil) ⟨hFv, hFs, hFq, trivial⟩ hBody)
        (fun ⟨_, _, _⟩ ⟨hu, hs2⟩ => by
          dsimp only at hs2
          subst hs2
          exact hPost _ ⟨hu.1, hu.2, hIdealN⟩) le_rfl).2.1)
    (fun ht _ hv => by
      cases gsupp_ret_eq _ _ hv
      exact ⟨encode_rdec_le_of_respFitR hs.2.1 t hq _
          (by simp [ht, PqAuthRegimePrim.RespFitR, authRdec, projVal, aNoneAtomicE, Expr.eval]),
        AbsVal.sat_mono pqBaseAbs w _ _ _ s
          (RShp.toAbsVal_mono_N0 (N0 := intN0 b k) (N0' := intN0 b (k + 1))
            (by
              unfold intN0
              omega) _ _) hS⟩)

end PhaseHon

end PhaseReach

/-! ## §4. Unified `M5PrfCoreInst` Instance & Closed Exports (`Auth.int`) -/

section ClosedExports

attribute [local irreducible] prfHmacM5_1KeyKindProgH pqBaseSampFn pqAuthEMF
  pqECNatPrfHmacG authM5IntSplitNums

set_option linter.style.haveILetI false in
private noncomputable def auIntM5CoreInst (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    @M5PrfCoreInst _ _ (primSpec + prfHmacSpec) _ inferInstance inferInstance
      (auHmJ w (pos64 hs.1.1))
      (auHmWS w (pos64 hs.1.1)).domCodec (auHmWS w (pos64 hs.1.1)).pairCodec
      S b w n hs .unit := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  have hw0 : 0 < w := pos64 hw64
  let R := canonAuIntM5R S b w hw0
  let sp := authM5IntSplitNums S b
  let m0 := authKindCounts b 0
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  exact
    { e := (auHmWS w hw0).wireIso
      cIn := (intWire (authGame S)).cIn
      bridge := (intWire (authGame S)).bridge
      ansBud := pqChalAnsBudget
      InHon := UnitInHonest
      AnsHon := IntAnsHonest
      Ans := pqHmReSampAns w hw0
      ShortDom := AuHmShortDom
      EC := pqECNatPrfHmacG w hw0 authAnsCap
      R := R
      rc := canonAuIntM5NatRC S b hw64 n
      sp := sp
      xFin := authM5IntXF b
      tSOn := 26 * (n + 1) + 3400000000
      respOnMax := n + 8 * 2 ^ 23 + 2048
      tBOn := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10725 * sp.cOn + (4000000000 * (m0 + 1) + 150 * (n + 1)))
      tBOff := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10035 * sp.cOff + 30 * (n + 1) + 400000000)
      LX := unitLay
      hLX := layW_unit w
      hnX := rfl
      Reach := IntReachW S b w hw0
      HonSt := IntHonStH S b w n hw0
      hRC := rfl
      hGen := canonAuIntM5G_redGenOK1HT S b hw64 hw192
      hXBI := auHm_compXB_exactX w hw0 R.init
      hXBS := auHm_compXB_exactX w hw0 R.handle
      hXBF := auHm_compXB_exactX w hw0 R.finish
      hReq :=
        let ⟨⟨_, r1⟩, ⟨_, r2⟩, ⟨_, r3⟩⟩ := intM5H_phases_le S b hw64 hw0
        ⟨r1, r2, r3⟩
      hHpFin := fun c0 c1 hc0 hc1 => by
        have h := canonAuIntM5_hp_le_hm (n := n) S b hw0
          (q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2) hc0 hc1
        dsimp only [sp, R, pqCanon1Hp, hp2Kind, m5PrfDeltaInit, m5PrfDelta0, m5PrfDelta1] at h ⊢
        generalize (canonAuIntM5R S b w hw0).init.cost = ci at h ⊢
        generalize (canonAuIntM5R S b w hw0).finish.cost = cf at h ⊢
        generalize pqCanonHB w (authNIO n) = hb at h ⊢
        generalize pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n = hm at h ⊢
        omega
      htSOn_max := by
        have := authNIO_ge_n n
        unfold pqCanonTSMax
        omega
      hSerOn := fun t r _ hnoDh hrlen => by
        have h23 := authRSer_worstCase_ansCap23_le w (π := []) (by simp) t hnoDh hrlen
        clear * - h23
        omega
      hTBOn_delta := m5Prf_tB_on_le_delta0 b n _ sp
        ((Nat.min_le_right _ _).trans (by omega))
      hTBOff_delta := m5Prf_tB_off_le_delta1 b n _ sp
        ((Nat.min_le_right _ _).trans (by omega))
      hFuelOn := fun t h0 => (auIntM5_stepFuel_ge S b hw64 (hw0 := hw0) n t).1 h0
      hFuelOff := fun t h0 => (auIntM5_stepFuel_ge S b hw64 (hw0 := hw0) n t).2 h0
      hInitIn := fun u _ => by
        cases u
        have hbs : (intWire (authGame S)).cIn.encode () = [] := rfl
        have hall := int_init_all hs
        exact ⟨inOK_pqCanonHB_of_len_le hw0 hs.2.2.2.2 (by
            rw [hbs]
            exact Nat.zero_le _),
          by
            rw [hbs, unit_layEnc]
            rfl,
          by simp [unitLay, LayOK], trivial,
          by
            rw [hbs]
            simp only [unitLay, ndesSlopeTD, laySlope, layConst, List.length_nil]
            omega,
          hall.2.2, hall.1⟩
      hStepFits := fun _ _ s t _ _ hsum _ _ hlen hR => (int_handle_dom hs hsum s t hlen hR).1
      hStepOut := fun _ _ s t _ _ hsum _ _ hlen hR v hv => (int_handle_dom hs hsum s t hlen hR).2.1 v hv
      hStepTB := fun _ _ s t _ _ hsum _ _ hlen hR => by
        have hCostUnif := Nat.mul_le_mul_left 35
          (costAtS_le_cost R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
        have hxS := (int_handle_dom hs hsum s t hlen hR).2.2.2
        by_cases h0 : (authGame S).kind t = 0
        · have hc_on := canonAuIntM5_costAtS_on_le S b w hw0 s t
            ((authGame_kind_Zero_or_One S t).1.mp h0)
          simp only [h0, ↓reduceIte, sp, m0] at hxS ⊢
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            ((Nat.add_le_add hc_on (le_trans hxS (Nat.min_le_right _ _))).trans (by omega))
        · have hc_off := (canonAuIntM5R_handle_kind1_off S b w hw0 s t h0).2.2
          simp only [h0, ↓reduceIte, sp] at hxS ⊢
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            ((Nat.add_le_add hc_off (le_trans hxS (Nat.min_le_right _ _))).trans (by omega))
      hFinFits := fun _ _ s bv _ _ hsum hR => (int_fin_all hs hsum s bv hR).1
      hFinEx := fun _ _ s bv _ _ hsum hR => (int_fin_all hs hsum s bv hR).2
      hShortToAns := auHm_shortAnsAt_to_nativeAnsAG w hw0
      hAnsHonShort := intAnsHonest_shortAnsAt
      hInHonLen := fun u _ => by
        cases u
        exact Nat.zero_le _
      hInitQ0 := canonAuIntM5R_init_queries_zero S b w hw0
      hFinQ := fun _ _ s bv _ _ _ _ =>
        guardedQueriesWithin_mono (pqHmShortReSampAns w hw0) _ (fun _ => 1) _
          (canonAuIntM5R_finish_queries_le S b w hw0)
          (wireEval_queriesWithin (pqHmShortReSampAns w hw0) _ (fun _ => 1) (fun _ => 0) _ _
            ((canonAuIntM5R_init_finish_compQFit S b w hw0 _ _ fun g x h => (noVarHm_dom g x h).1).2 _))
      hStepQ0 := fun _ _ s t _ _ hlt h0 hlen hR =>
        guardedQueriesWithin_mono (pqHmShortReSampAns w hw0) _ (fun _ => 1) _
          (canonAuIntM5R_handle_queries_le S b (b.q_ro + b.q_roRoot) w hw0)
          (wireEval_queriesWithin (pqHmShortReSampAns w hw0) _ (fun _ => 1) (fun _ => 0) _ _
            (int_handle_short hs hlt s t h0 hlen hR))
      hStepQ1 := fun s t hk =>
        (canonAuIntM5R_handle_kind1_off S b w hw0 s t (by
          rw [hk]
          decide)).2.1
          (pqHmShortReSampAns w hw0) _ (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
      hInitReach := fun u _ v hv => by
        cases u
        exact (int_init_all hs).2.1 v hv
      hInitHon := fun u _ v hvW => by
        cases u
        exact int_init_hon hs v
          (supportWhere_subset_gsupp (I := auHmJ w hw0) HonestHmAnsR _ (fun _ _ _ h => h) _ hvW)
      hStepHon := fun _ _ s t _ _ hlt _ _ hlen hR hSH v hvW =>
        int_handle_hon hs hlt s t hlen hR hSH v
          (supportWhere_subset_gsupp (I := auHmJ w hw0) HonestHmAnsR _ (fun _ _ _ h => h) _ hvW) }

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` `KernelSim1` export** (zero residual hypotheses). -/
theorem auIntM5_kernel_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))
      (intWire (authGame S)) (authM5IntRed S b w n) w b.q_total A.1.run () := by
  have hw64 : 64 ≤ w := hs.1.1
  have hw0 : 0 < w := pos64 hw64
  let B_ws := pqPrfHmacWireSecW tightWidths
  let f := pqBaseSampFn w hw0
  letI := B_ws.domCodec
  letI := B_ws.pairCodec
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  rw [authM5IntRed_of_ge64 S b hw64 n]
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  unfold KernelSim1 Computational.Proofs.WordRAM.Form1.Pqxdh.Link.KernelSim1Aux
  have hK := (auIntM5CoreInst S b hs).kernel_eq hQ hQ0 hQ1 hFit () (Nat.zero_le _)
  dsimp only [M5PrfCoreInst.wire, M5PrfCoreInst.R0, auIntM5CoreInst, auHmJ,
    authM5IntTrans, authM5IntKs] at hK ⊢
  exact hK

private theorem auIntM5_dom_of_bounds (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A₀ : AnsPred (auHmJ w (pos64 hs.1.1)))
    (Q_dom₀ : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ₀ : ∀ g x, noVarHm g = true → Q_dom₀ g x)
    (hStepOn : ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w (pos64 hs.1.1)).σ.denote}
      {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n →
      IntReachW S b w (pos64 hs.1.1) c0 c1 s →
      compQFit A₀ Q_dom₀ (canonAuIntM5R S b w (pos64 hs.1.1)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (Ans' : AnsPred pqPrfHmacIface) (hAns₀ : ∀ g x y, Ans' g x y → A₀ g x y)
    (hAns : ∀ g x y, Ans' g x y → pqHmReSampAns w (pos64 hs.1.1) g x y)
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQdom : ∀ g x, Q_dom₀ g x → Q_dom g x)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ n) oa) :
    CanonDom1 (pqBaseSampFn w (pos64 hs.1.1)) Ans' Q_dom
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)) oa () := by
  have hw0 : 0 < w := pos64 hs.1.1
  have hIF := canonAuIntM5R_init_finish_compQFit S b w hw0 A₀ Q_dom₀ hQ₀
  refine canonDom1_of_eq_reSampR (pqBaseSampFn w hw0) rfl Ans' Q_dom
    (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))
    (canonAuIntM5R S b w hw0) HEq.rfl oa () Ans' HEq.rfl Q_dom HEq.rfl ?_
  exact wireRedR_queriesWithin_reach2 (I := auHmJ w hw0) Ans' Q_dom (canonAuIntM5R S b w hw0)
    (authGame S) (fun t => ((authGame S).encQ t).length ≤ n) (IntReachW S b w hw0) () b.q_total
    (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => (int_init_all hs).2.1 v (gsupp_mono_ans (I₁ := auHmJ w hw0) hAns _ hv))
    (fun _ _ s t hklt _ _ _ _ ht hR v hv =>
      ((int_handle_dom hs hklt s t ht hR).2.1 v (gsupp_mono_ans (I₁ := auHmJ w hw0) hAns _ hv)).2.1)
    (compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom _ _ (hIF.1 (.cons () .nil)))
    (fun _ _ t s hklt _ hc1 hk0 _ ht hR =>
      compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom _ _
        (by
          by_cases h0 : (authGame S).kind t = 0
          · exact hStepOn (hk0 h0) hc1 hklt h0 ht hR
          · exact (canonAuIntM5R_handle_kind1_off S b w hw0 s t h0).1 A₀ Q_dom₀))
    (fun _ _ s bv _ _ _ _ => compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom _ _ (hIF.2 (.cons s (.cons bv .nil))))
    oa hQ hQ0 hQ1 hFit

/-- **Closed Audit-M5 `Auth.int` `CanonDom1` export** (`AuthHmDomShort (2 ^ 17) ...`). -/
theorem auIntM5_dom_hmDomShort_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)) A.1.run () := by
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  exact auIntM5_dom_of_bounds S b hs (pqHmReSampAns w (pos64 hs.1.1))
    (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun g x h => (noVarHm_dom g x h).2)
    (fun _ _ hklt _ ht hR => (int_handle_dom hs hklt _ _ ht hR).2.2.1)
    (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
    (fun _ _ _ h => h) (fun _ _ _ h => h)
    (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ _ h => h) A.1.run hQ hQ0 hQ1 hFit

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` conjoined-guard `CanonDom1` export** (`AuthMkIntRes.AuHmShortDom`). -/
theorem auIntM5_dom_shortDom_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (fun g x' y =>
        (∃ a : (primSpec + prfHmacSpec).Range ((pqPrfHmacWireSecW tightWidths).toQ g x'),
          ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget
            ((pqPrfHmacWireSecW tightWidths).toQ g x') a ∧
          (pqPrfHmacWireSecW tightWidths).ansBack g x' a = y) ∧
        nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap) g x' y)
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes.AuHmShortDom
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)) oa () := by
  have hw0 : 0 < w := pos64 hs.1.1
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  obtain ⟨hQ, hQ0, hQ1, hFit⟩ := advGameBounded_to_kindBounds hAdv
  refine auIntM5_dom_of_bounds S b hs (pqHmShortReSampAns w hw0) AuHmShortDom
    (fun g x h => (noVarHm_dom g x h).1)
    (fun _ _ hklt h0 ht hR => int_handle_short hs hklt _ _ h0 ht hR) _
    (fun g x' y h => by
      rcases h with ⟨⟨a, ha, rfl⟩, hn⟩
      exact ⟨(shortAnsAt_wireIso_iff (auHmWS w hw0).wireIso pqChalAnsBudget ⟨g, x'⟩ a).mp ha, hn⟩)
    (fun _ _ _ h => h.2)
    AuHmShortDom
    (fun _ _ hx => hx)
    oa hQ hQ0 hQ1 hFit

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` `RAMHandleChainHaltsByKind` export** (zero residual hypotheses). -/
theorem auIntM5_chain_halts_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RAMHandleChainHaltsByKind (intWire (authGame S)) (authM5IntTrans S b hs.1.1 n) w RAMMacros.none
      2 b.q_total (authKindCounts b) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (pqCanonQKind S b (b.q_ro + b.q_roRoot)) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) n
      (authNIO n) (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) pqChalAnsBudget := by
  letI := (auHmWS w (pos64 hs.1.1)).domCodec
  letI := (auHmWS w (pos64 hs.1.1)).pairCodec
  have h := (auIntM5CoreInst S b hs).chain_halts_and_honestResp.1
  dsimp only [M5PrfCoreInst.wire, M5PrfCoreInst.R0, M5PrfCoreInst.ansBud, auIntM5CoreInst,
    authM5IntTrans, authM5IntKs] at h ⊢
  exact h

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` `RAMHandleChainHonestResp` export** (zero residual hypotheses). -/
theorem auIntM5_honestResp_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RAMHandleChainHonestResp (intWire (authGame S)) (authM5IntTrans S b hs.1.1 n) w RAMMacros.none
      2 b.q_total (authKindCounts b) n UnitInHonest IntAnsHonest := by
  letI := (auHmWS w (pos64 hs.1.1)).domCodec
  letI := (auHmWS w (pos64 hs.1.1)).pairCodec
  have h := (auIntM5CoreInst S b hs).chain_halts_and_honestResp.2
  dsimp only [M5PrfCoreInst.wire, M5PrfCoreInst.R0, M5PrfCoreInst.InHon, M5PrfCoreInst.AnsHon,
    auIntM5CoreInst, authM5IntTrans, authM5IntKs] at h ⊢
  exact h

end ClosedExports

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntSim
