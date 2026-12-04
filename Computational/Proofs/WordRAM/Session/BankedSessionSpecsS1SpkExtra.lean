/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Closed -- proof-setup: allow-public-import SessCoin1Spec, SessAdv1Spec, WCost, and SessionS1StaticBounds appear in exported closed S1 theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK -- proof-setup: allow-public-import Hop2Reach appears in exported explicit Hop-2 runtime-bounds definitions
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecs
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SessionAllPrimCap
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkHop2KemTrackSOK
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
import Computational.Proofs.WordRAM.Session.SpkHop2PrfInst
import Computational.Proofs.WordRAM.Session.SpkHop2PrgInst
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkHop2PureKit
import Computational.Proofs.WordRAM.Session.SpkHop2RecvExprSOK
import Computational.Proofs.WordRAM.Session.SpkHop2StepRecvBkSOK
import Computational.Proofs.WordRAM.Session.SpkHop2StepRecvTreeSOK
import Computational.Proofs.WordRAM.Session.SpkHop2StepSendPreSOK
import Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK
import Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK
import Computational.Proofs.WordRAM.Session.SpkLeakSendKem
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith

/-!
# Closed Slice `s1` `#28` (`hop2PrgRedK`) & `#29` (`hop2PrfRedK`) Extra-Word & Phase-Spec Dischargers (`BankedSessionSpecsS1SpkExtra`)

**Not trusted.** Discharges the `q`-free extra-word `WCost` bounds and closed Slice `s1` phase
specifications (`SessCoin1Spec` / `SessAdv1Spec`) for `#28` (`dynHop2PrgRedKTier1`) and `#29`
(`dynHop2PrfRedKTier1`) across all `j < spkSwapHybridCount` (`16`) and all `bPrim` with
`bPrim pq ≤ spkOpCapTight ℓ pq.1`:

1. **`§1` Query-Only `SiteD` (`wtSite`), `dynX_wt_le_div`, & `wCost_of_dynX_wt`**:
   * Evaluates pure expression/sampler work at `0` (`exprWork_zero`, `noQueriesC`), divides any
     `q`-free `dynX` certificate by `1024`, and turns `dynX A (wtSite wt)` directly into `WCost`.
2. **`§2` `SpkLiftCtx` / `Hop2LiftCtx` `wtSite` Transfer & `dynX` Combinators**:
   * Re-hosts `SpkLiftCtx` and `Hop2LiftCtx` onto `wtSite wt` whenever
     `∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x`, eliminating `q`-dependent pure scan terms (`0`
     queries) while dividing oracle-bearing sub-certificates by `1024`.
3. **`§3` Mode-Generic `q`-Free `ok_hop2StepTrackC_wt` (`wExS = 3 * n_red + 16 * ℓ + 730000000`)**:
   * Bounds all 5 arms of `hop2StepTrackC` (`tr`, `ch`, `dl`, `ij`, `cr`) uniformly across
     `coinOnlyIface` (`#28`) and `extractPtPrfBaseIface` (`#29`) with **zero `q` term** in `wExS`,
     so `wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1)`.
4. **`§4` Explicit `Hop2Reach`-Refined Runtime Bounds, Extra-Word Witnesses, & Closed S1 Specs**:
   * Exports `dynHop2PrgRedK_runtimeBounds_explicit` and `dynHop2PrfRedK_runtimeBounds_explicit`
     (`@[expose]`), `dynHop2PrgRedK_s1ExtraWords_of_cap` / `dynHop2PrgRedK_s1ExtraWords`,
     `dynHop2PrfRedK_s1ExtraWords_of_cap` / `dynHop2PrfRedK_s1ExtraWords`, and closed
     `dynHop2PrgRedK_s1Spec_closed_of_cap` / `dynHop2PrgRedK_s1Spec_closed` (`SessCoin1Spec`) and
     `dynHop2PrfRedK_s1Spec_closed_of_cap` / `dynHop2PrfRedK_s1Spec_closed` (`SessAdv1Spec`).
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (boolEq isSomeE orE otherE pGet posTy)
open CryptoVerification.E2E (Bytes spkHopBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (ptPrfAnsBudget sessionGameAnsBound)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp CostedReduction Env Expr GhostStT IdKey Iface Ops
  PK PlainT PtT Sig Ty U32 U64 Var anyML coinOnlyIface consumeFirstML e2eSessionCodec
  extractPtPrfBaseIface findML foldML iterM liftRen mapML recvResultT signalParsedT smQT smRT
  atomicPureOps atomicSessionOps atomicSig)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE
  e2eChallContainsE e2eCompContainsE e2eCorrAllowedE e2eCorrOKE e2eDeleteE e2eEpMgmtE e2eGsB
  e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSetWin
  e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eInTransitE e2eInWindowE e2eLeakE e2eRecComp
  e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecordE e2eSafeChE e2eSafeInjE e2eTrivialE
  ratchetKeyAdmissibleE recvResultAccE recvResultRejE smRCorrE smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 coinE2EIface
  drReceiveAtomicC liftCompCoins liftCryptoOpExpr liftCtx liftCurveOpExpr liftExpr liftOpExpr
  liftPureOpExpr liftTy renComp renExpr sessCurveOp sessGroupOp sessPtDecOp sessPureOp sessSpqrKemOp
  wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (chPreE2EC findHonestWireIdxE
  hop2HaltedStTy hop2InitBodyTrackC hop2InitPrfTrackC hop2SendAfterPreTrackC
  hop2StepTrackC hstBase hstMk hstSessionTr hstTr hstWires queries_hop2InitPrfTrackC
  queries_hop2StepTrackC sendPostE2EC trPreE2EC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (b64Take48ToB32E
  kemOnDeliverPostAtomicE kemTrackDeliverAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initV1BraidStAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemCoinsT kemSentEntryT
  kemTrackT listNthOptB nextKemCandC pSet sessionEmbed stepKemFailSendPairC stepPostKemSendE trE_c
  trE_cand trE_e trE_sendCtr trE_sentB trE_st trMk)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet sOpPure sOpSpqr)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (Hop2Mode auxBad auxCoins
  auxConsLazy auxIdx auxLazy auxMade auxMk auxSetBad compCoinToPrf dhTargetPtAtomicE dlPostE2EE
  dlPreE2EE draw256Coin drawBoolCoin finishHop2DHAtomicC hasSenderChainE2EE hop2AuxTy hop2BadAtE2EE
  hop2ChallTy hop2CommitE hop2DHC hop2DlArmC hop2EntryTy hop2FinishNoneC hop2FullStTy hop2IjArmC
  hop2InitAliceE2EE hop2InitGsE2EE hop2LazyC hop2LookupE hop2RecvC hop2RecvResTy hop2SendHalfResTy
  hop2SendHalfSomeC hop2UpdTy ijPostHop2E2EE ijPreE2EE needsDHE2EE pSetLocal prfOracleMode
  prgCoinMode sCurveOp sGroupOp sPtDecOp sPureOp sendHalfRealE2EE stAux stChall stGs stMk stS)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost)
open Computational.Proofs.WordRAM.Link.BankedChainStages (primCallWords)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (sessAllPrimCap_le_spkOpCapTight
  wtStageExtra)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec SessCoin1Spec
  sessPhaseTimeStd sessQueryMaxPtPrf)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (comp_renameM_queries_eq
  dynPatchInitOnlyRed_init_queries_eq dynX_wt_le_div exprWork_zero liftStaticC_queries_eq
  patchIdsInComp_queries_eq wCost_mono_rem wCost_of_dynX_wt wtSite)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Closed
  (mul_1024_primExtra_le_coinTight_XQ mul_1024_wtStageExtra_le_baseTight_XQ)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv
  appendEnv_get_wkBotVar defaultIdKey dynExtOps dynIdKeyE dynInTy elimDynComp elimDynComp_queries
  elimDynExpr elimDynExpr_eval instDynComp instDynComp_liftStaticC instDynExpr
  instDynExpr_liftStaticE liftStaticC liftStaticE noLIdsE pureOpLiftSession qFree_elimDynExpr_eq
  ren2)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1
  dynPatchInitOnlyRed elimDynInitOnlyRed mkInitOnlyDynRed noLIdsE_patchIdsInExpr patchIdPairBound
  patchIdPairExpr patchIdPairFst patchIdsInComp patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynHop2PrfRedKTier1_redOps_spqrSplit
  dynHop2PrgRedKTier1_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2PrfRedKTier1_runtimeBounds
  dynHop2PrfRedKTier1_size_and_costs dynHop2PrfRedKTier1_totalQueries_le
  dynHop2PrfRedKTier1_wOpSampNonPtEq_le dynHop2PrgRedKTier1_runtimeBounds
  dynHop2PrgRedKTier1_size_and_costs dynHop2PrgRedKTier1_wOpSampNonPtEq_le dynSessionRAMRedsTight
  dynSessionRAMRedsTight_regs_bounds)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (env_get_succ env_get_zero)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC isSamplePt
  liftSessBaseRed liftSessCoinBaseRed noSamp noSamplePt_sessCoinPt_liftC noSamplePt_sessPt_liftC
  ptStbl ptStblC sessBaseIface sessBaseReSampFn sessBaseReSampWireBij sessCoinBaseIface
  sessCoinBaseReSampFn sessCoinBaseReSampWireBij sessCoinPtIface sessPtIface sessTblC
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (GhostSnapTightW capShp
  ok_ghostStateSplit_tight ok_monoB ok_noOpE ok_op_sat ok_pairE ok_postQ ok_pureE ok_someE
  ok_trivE sat_capShp_of_encode_le shpEncCap)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (Hop2CoreInv Hop2GsCoreInv
  Hop2ModeCerts Hop2Reach Hop2TrCoreInv Hop2WiresCoreInv embedAtomicSmp embedAtomicSmp_empty_eq
  embedAtomicSmp_prf_eq embedAtomicSmp_wk1Comp fits_of_lt64 hop2AuxCoreInv_mono hop2CoreInv_mono
  hop2GsCoreInv_mono hop2PrfModeCerts hop2PrgModeCerts hop2TrCoreInv_mono hop2WiresCoreInv_mono
  hop2_fits_bundle ok_draw256_embed ok_hop2InitBodyTrackC_tight ok_hop2InitPrfTrackC
  ok_with_valFitsW valFitsW_smQT)
open Computational.Proofs.WordRAM.Session.SpkHop2KemTrackSOK (KemTrInv noPtEqC_stepKemFailSendPairC
  noPtEqE_findHonestWireIdxE noPtEqE_kemOnDeliverPostAtomicE ok_findHonestWireIdxE
  ok_kemOnDeliverPostAtomicE ok_stepKemFailSendPairC)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (noPtEqC_liftCompEmpty noPtEqC_renameM
  noPtEqE_liftExpr noPtEqE_renameM ok_checkRatchetKeyOnCurve ok_ptDh ok_ptIsZero ok_rootExpandPrg
  ok_signalMsgParse renComp_eq_renameM renExpr_eq_renameM spkPureOnlyE_renameM wk1Expr_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_consE ok_fstE ok_none
  ok_notE ok_renExpr ok_sndE ok_unit ok_var ok_wk1Expr)
open Computational.Proofs.WordRAM.Session.SpkHop2PrgInst (drSimFullCerts_inst hop2RecvExprCerts_inst
  hop2_wire4096_fit)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2BaseRuntimeBounds
  Hop2CoinRuntimeBounds Hop2LiftCtx PtEqTagWit hop2CoinLiftCtx hop2PtPrfLiftCtx mkPtEqRet noPtEqC
  oPtEq ptEqTagBase? ptEqTagCoin? unqueryPtEqC unqueryPtEqC_renameM_eq unqueryPtEqR)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (liftExpr_caseOpt liftExpr_ite
  liftExpr_letE liftExpr_pair ok_eval20 ok_iteE_plain ok_trivial20)
open Computational.Proofs.WordRAM.Session.SpkHop2RecvExprSOK (Hop2AuxCoreInv)
open Computational.Proofs.WordRAM.Session.SpkHop2StepRecvBkSOK (ok_dlPostE2EE ok_dlPreE2EE
  ok_ijPostHop2E2EE ok_ijPreE2EE)
open Computational.Proofs.WordRAM.Session.SpkHop2StepRecvTreeSOK (Hop2AuxMidInv Hop2OutPost
  Hop2RecvExprCerts hop2AuxCoreInv_succ_of_mid hop2AuxMidInv_of_core noPtEqE_wk1_liftExpr
  ok_auxConsLazy_mid ok_auxSetBad_inv ok_bind_sub ok_bind_sub_P ok_finishHop2DHAtomicC
  ok_hop2CommitE_mid ok_hop2FinishNoneC ok_hop2SendHalfSomeC ok_orE_sm ok_wk1Comp)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendPreSOK (isOpFreeE_e2eAcceptE
  isOpFreeE_e2eAfterCorrAllowedE isOpFreeE_e2eDeleteE isOpFreeE_e2eGsMk isOpFreeE_e2eRecordE
  ok_chPreE2EC ok_drCrArmC ok_sendPostE2EC ok_trPreE2EC)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK (DrSimFullCerts Hop2GsMidSendInv
  isOpFreeE ok_drSendC_sendPost)
open Computational.Proofs.WordRAM.Session.SpkLeakSendKem (ok_nextKemCandC)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx
  dropSamplePtC_renameM_eq elimDynComp_liftStaticC isPtEqOp liftC_renameM_eq liftE_of_qFree_local
  liftE_renameM_eq noPtEqE noSamp_liftC_local noSamp_liftE_local reSampC_renameM_eq
  sessBasePtPrfAnsPredTight sessBasePtPrfQueryCodeTight sessBasePtPrfTightDynKit
  sessBasePtPrf_gsuppFiniteAll_tight sessCoinBaseAnsPredTight sessCoinBaseQueryCodeTight
  sessCoinBaseTightDynKit sessCoinBase_gsuppFiniteAll_tight smRBits_length_le_spkSessRespCap
  spkFlatInputTy2048_dynInTy_bv256 spkFlatInputTy2048_dynInTy_hop2Chall spkOpCapTight
  spkOpDomSlope spkOpQConst spkPureOnlyE wk1Comp_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1SpkExtra

/-! ## §1. Query-Only `SiteD` (`wtSite`), `dynX` Division, & `WCost` Extraction -/

section WtSite



private theorem wtSite_f {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (wt : (wireSpec I).Domain → ℕ) : (wtSite (O := O) wt).f = fun _ _ => 0 := rfl

private theorem wtSite_s {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (wt : (wireSpec I).Domain → ℕ) : (wtSite (O := O) wt).s = fun _ _ => 0 := rfl

private theorem wtSite_q {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (wt : (wireSpec I).Domain → ℕ) (g : I.Tag) (x : (I.dom g).denote) :
    (wtSite (O := O) wt).q g x = wt ⟨g, x⟩ := rfl

private theorem dynX_bind {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {a b : Ty S}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    dynX A W (.bind c k) ρ =
      dynX A W c ρ + sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) := rfl

private theorem loopX_zero {α : Type} (K : ℕ) :
    ∀ xs : List α, loopX K xs (fun _ => 0) = 0 := by
  intro xs
  unfold loopX
  induction xs.take K with
  | nil => rfl
  | cons _ _ ih => dsimp only [List.map, List.sum_cons]; rw [ih]

private theorem foldrX_zero {α β : Type} (f : α → β → β) :
    ∀ (xs : List α) (z : β), foldrX f (fun _ _ => 0) xs z = 0
  | [], _ => rfl
  | _ :: xs, z => by dsimp only [foldrX]; rw [foldrX_zero f xs z]


/-- Syntactic check that `cm` contains zero `.query` nodes. -/
def noQueriesC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noQueriesC c && noQueriesC k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => noQueriesC b

private theorem sSup_eq_zero_of_forall_zero (S : Set ℕ) (h : ∀ v ∈ S, v = 0) :
    sSup S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact csSup_empty
  · exact le_antisymm (csSup_le hne fun v hv => (h v hv).le) (Nat.zero_le _)

theorem dynX_wtSite_eq_zero_of_noQueriesC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (wt : (wireSpec I).Domain → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      noQueriesC cm = true → dynX A (wtSite wt) cm ρ = 0
  | _, _, .ret e, ρ, _ => exprWork_zero e ρ
  | _, _, .sample _ e, ρ, _ => by dsimp only [dynX, wtSite_f, wtSite_s]; rw [exprWork_zero e ρ]
  | _, _, .query _ _, _, h => Bool.noConfusion h
  | _, _, .bind c k, ρ, h => by
      obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [dynX]
      rw [dynX_wtSite_eq_zero_of_noQueriesC A wt c ρ hc, Nat.zero_add]
      refine sSup_eq_zero_of_forall_zero _ ?_
      rintro _ ⟨x, _, rfl⟩
      exact dynX_wtSite_eq_zero_of_noQueriesC A wt k (.cons x ρ) hk
  | _, _, .ite b c d, ρ, h => by
      obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero b ρ, Nat.zero_add]
      split_ifs
      · exact dynX_wtSite_eq_zero_of_noQueriesC A wt c ρ hc
      · exact dynX_wtSite_eq_zero_of_noQueriesC A wt d ρ hd
  | _, _, .caseOpt e n s, ρ, h => by
      obtain ⟨hn, hs⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero e ρ, Nat.zero_add]
      cases e.eval ρ with
      | none => exact dynX_wtSite_eq_zero_of_noQueriesC A wt n ρ hn
      | some v => exact dynX_wtSite_eq_zero_of_noQueriesC A wt s (.cons v ρ) hs
  | _, _, .caseSum e l r, ρ, h => by
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero e ρ, Nat.zero_add]
      cases e.eval ρ with
      | inl v => exact dynX_wtSite_eq_zero_of_noQueriesC A wt l (.cons v ρ) hl
      | inr v => exact dynX_wtSite_eq_zero_of_noQueriesC A wt r (.cons v ρ) hr
  | _, _, .iter n e body, ρ, h => by
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero e ρ, Nat.zero_add]
      have hs : sSup {v | ∃ m < n, ∃ a ∈ gsupp I A
          (iterM (fun a => wireEval body (.cons a ρ)) m (e.eval ρ)),
          v = dynX A (wtSite wt) body (.cons a ρ)} = 0 := by
        refine sSup_eq_zero_of_forall_zero _ ?_
        rintro _ ⟨_, _, a, _, rfl⟩
        exact dynX_wtSite_eq_zero_of_noQueriesC A wt body (.cons a ρ) h
      rw [hs, Nat.mul_zero]
  | _, _, .findM K l p, ρ, h | _, _, .anyM K l p, ρ, h | _, _, .mapM K l p, ρ, h => by
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero l ρ, Nat.zero_add]
      have h0 : (fun x => dynX A (wtSite wt) p (.cons x ρ)) = fun _ => 0 :=
        funext fun x => dynX_wtSite_eq_zero_of_noQueriesC A wt p (.cons x ρ) h
      rw [h0]; exact loopX_zero K (l.eval ρ)
  | _, _, .consumeFirstM K l p mk, ρ, h => by
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero l ρ, Nat.zero_add]
      have h0 : (fun x => dynX A (wtSite wt) p (.cons x ρ) +
          exprWork (fun _ _ => 0) mk (.cons x ρ)) = fun _ => 0 :=
        funext fun x => by
          rw [dynX_wtSite_eq_zero_of_noQueriesC A wt p (.cons x ρ) h, exprWork_zero mk (.cons x ρ)]
      rw [h0]; exact loopX_zero K (l.eval ρ)
  | _, _, .foldM K l z f, ρ, h => by
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero l ρ, exprWork_zero z ρ, Nat.zero_add]
      have hs : sSup {v | ∃ m < K, ∃ x ∈ (l.eval ρ).take K, ∃ acc ∈ gsupp I A
          (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ)
            ((l.eval ρ).take m)),
          v = dynX A (wtSite wt) f (.cons x (.cons acc ρ))} = 0 := by
        refine sSup_eq_zero_of_forall_zero _ ?_
        rintro _ ⟨_, _, x, _, acc, _, rfl⟩
        exact dynX_wtSite_eq_zero_of_noQueriesC A wt f (.cons x (.cons acc ρ)) h
      rw [hs, Nat.mul_zero]


/-- `64 * spkHopBudgetN q qep ℓ ≥ 819,200,000 * (q + 1)` (`maxForwardJumps = 25000`). -/
theorem spkHopBudgetN_mul_64_ge (q qep ℓ : ℕ) :
    819200000 * (q + 1) ≤ 64 * spkHopBudgetN q qep ℓ := by
  have hmj : maxForwardJumps = 25000 := rfl
  have hmin : 12800000 * (q + 1) ≤ spkHopBudgetN q qep ℓ := by
    unfold spkHopBudgetN
    rw [hmj]
    refine le_min ?_ ?_
    · have h1 : 12800000 * (q + 1) = 2 ^ 9 * 25000 * (q + 1) := by ring
      omega
    · have h2 : 2 ^ 9 * 25000 ≤
          64 * (ℓ + 512) + 64 * (Nat.log 2 (q + 1) + 1) +
            64 * (Nat.log 2 qep + 1) + 2 ^ 9 * 25000 := Nat.le_add_left _ _
      calc 12800000 * (q + 1)
          = (q + 1) * (2 ^ 9 * 25000) := by ring
        _ ≤ _ := Nat.mul_le_mul_left (q + 1) h2
  calc 819200000 * (q + 1)
      = 64 * (12800000 * (q + 1)) := by ring
    _ ≤ 64 * spkHopBudgetN q qep ℓ := Nat.mul_le_mul_left 64 hmin

end WtSite

/-! ## §2. `SpkLiftCtx` / `Hop2LiftCtx` `wtSite` Re-Hosting & `dynX` Combinators -/

section LiftCtxWt

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Re-host `ctx : SpkLiftCtx` onto `wtSite wt` whenever `1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x`. -/
def spkLiftCtxWithWt (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x) :
    SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam :=
  { ctx with
    W := wtSite wt
    wf_le_nonPtEq := fun _ _ _ => Nat.zero_le _
    ws_le := fun _ _ => Nat.zero_le _
    samplePt_ok := fun hs =>
      ⟨(Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans
        ((hwt (.inr (.inl ⟨.base .pt, hs⟩)) ()).trans (ctx.samplePt_ok hs).1),
       (ctx.samplePt_ok hs).2⟩
    op_query_ok := fun o so hne hso h =>
      let ⟨hraw, hpost, hq, hans⟩ := ctx.op_query_ok o so hne hso h
      ⟨hraw, hpost,
       fun x => (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans
         ((hwt (.inl ⟨o, h⟩) x).trans (hq x)),
       hans⟩ }

/-- Re-host `hctx : Hop2LiftCtx` onto `wtSite wt` whenever `1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x`. -/
def hop2LiftCtxWithWt (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x) :
    Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam where
  base := spkLiftCtxWithWt hctx.base wt hwt
  hSomPtEq := hctx.hSomPtEq
  hRawPtEq := hctx.hRawPtEq
  hPostPtEq := hctx.hPostPtEq
  hWfPtEq := fun _ => Nat.zero_le _

private theorem hop2LiftCtxWithWt_ptEqTag
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x) :
    (hop2LiftCtxWithWt hctx wt hwt).ptEqTag? = hctx.ptEqTag? := by
  funext g
  rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
  cases o <;> rfl

private theorem hop2LiftCtxWithWt_liftUqC
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp hctx.base.I₀) Γ t) :
    (hop2LiftCtxWithWt hctx wt hwt).liftUqC cm = hctx.liftUqC cm := by
  dsimp only [Hop2LiftCtx.liftUqC]
  change unqueryPtEqC (hop2LiftCtxWithWt hctx wt hwt).ptEqTag? (hctx.base.liftReC cm) =
    unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC cm)
  rw [hop2LiftCtxWithWt_ptEqTag hctx wt hwt]; rfl

private theorem hop2LiftCtxWithWt_dynX
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp hctx.base.I₀) Γ t) (ρ : Env Γ) :
    dynX (hop2LiftCtxWithWt hctx wt hwt).base.A (hop2LiftCtxWithWt hctx wt hwt).base.W
      ((hop2LiftCtxWithWt hctx wt hwt).liftUqC cm) ρ =
    dynX hctx.base.A (wtSite wt) (hctx.liftUqC cm) ρ := by
  change dynX hctx.base.A (wtSite wt) ((hop2LiftCtxWithWt hctx wt hwt).liftUqC cm) ρ =
    dynX hctx.base.A (wtSite wt) (hctx.liftUqC cm) ρ
  rw [hop2LiftCtxWithWt_liftUqC hctx wt hwt]

private theorem hop2LiftCtxWithWt_dynX_le
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp hctx.base.I₀) Γ t} {ρ : Env Γ} {B : ℕ}
    (hd : dynX (hop2LiftCtxWithWt hctx wt hwt).base.A (hop2LiftCtxWithWt hctx wt hwt).base.W
      ((hop2LiftCtxWithWt hctx wt hwt).liftUqC cm) ρ ≤ B) :
    dynX hctx.base.A (wtSite wt) (hctx.liftUqC cm) ρ ≤ B :=
  (hop2LiftCtxWithWt_dynX hctx wt hwt cm ρ).symm.trans_le hd

theorem ctx_to_wt_div (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll ctx.J_rs ctx.A)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ctx.OK P cm Q B) :
    (spkLiftCtxWithWt ctx wt hwt).OK P cm Q (B / 1024) :=
  { fits := h.fits
    post := h.post
    dyn := fun ρ hp hρ =>
      (dynX_wt_le_div hfin (by decide : 0 < 1024) hwt (ctx.liftReC cm) ρ).trans
        (Nat.div_le_div_right (h.dyn ρ hp hρ)) }

theorem hctx_to_wt_div (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll hctx.base.J_rs hctx.base.A)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : hctx.OK P cm Q B) :
    (hop2LiftCtxWithWt hctx wt hwt).OK P cm Q (B / 1024) := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A (wtSite wt) P
    ((hop2LiftCtxWithWt hctx wt hwt).liftUqC cm) Q (B / 1024)
  rw [hop2LiftCtxWithWt_liftUqC hctx wt hwt]
  exact
    { fits := h.fits
      post := h.post
      dyn := fun ρ hp hρ =>
        (dynX_wt_le_div hfin (by decide : 0 < 1024) hwt (hctx.liftUqC cm) ρ).trans
          (Nat.div_le_div_right (h.dyn ρ hp hρ)) }

theorem ctx_to_wt_zero (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ctx.OK P cm Q B) (hnoQ : noQueriesC (ctx.liftReC cm) = true) :
    (spkLiftCtxWithWt ctx wt hwt).OK P cm Q 0 :=
  { fits := h.fits
    post := h.post
    dyn := fun ρ _ _ =>
      (dynX_wtSite_eq_zero_of_noQueriesC ctx.A wt (ctx.liftReC cm) ρ hnoQ).le }

theorem hctx_to_wt_zero (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : hctx.OK P cm Q B) (hnoQ : noQueriesC (hctx.liftUqC cm) = true) :
    (hop2LiftCtxWithWt hctx wt hwt).OK P cm Q 0 := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A (wtSite wt) P
    ((hop2LiftCtxWithWt hctx wt hwt).liftUqC cm) Q 0
  rw [hop2LiftCtxWithWt_liftUqC hctx wt hwt]
  exact
    { fits := h.fits
      post := h.post
      dyn := fun ρ _ _ =>
        (dynX_wtSite_eq_zero_of_noQueriesC hctx.base.A wt (hctx.liftUqC cm) ρ hnoQ).le }

theorem ctx_ret_qFree_wt_zero (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ctx.OK P (.ret e) Q B) (hq : qFree ctx.tbl e = true) :
    (spkLiftCtxWithWt ctx wt hwt).OK P (.ret e) Q 0 :=
  ctx_to_wt_zero ctx wt hwt h (by change noQueriesC (ctx.liftReE e) = true; rw [ctx.liftReE_of_qFree e hq]; rfl)

theorem ctx_ret_pure_wt_zero (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ctx.OK P (.ret e) Q B) (hno : noPtEqE e = true) (hpure : spkPureOnlyE e = true) :
    (spkLiftCtxWithWt ctx wt hwt).OK P (.ret e) Q 0 :=
  ctx_ret_qFree_wt_zero ctx wt hwt h (ctx.qFree_of_pure e hno hpure)

theorem hctx_ret_pure_wt_zero (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : hctx.base.OK P (.ret e) Q B) (hno : noPtEqE e = true) (hpure : spkPureOnlyE e = true) :
    (hop2LiftCtxWithWt hctx wt hwt).OK P (.ret e) Q 0 :=
  (hop2LiftCtxWithWt hctx wt hwt).of_noPtEqC hno (ctx_ret_pure_wt_zero hctx.base wt hwt h hno hpure)

theorem ctx_merge_ok_dyn (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {B₁ B₂ : ℕ}
    (h₁ : ctx.OK P cm Q B₁)
    (h₂ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      dynX ctx.A (wtSite wt) (ctx.liftReC cm) ρ ≤ B₂) :
    (spkLiftCtxWithWt ctx wt hwt).OK P cm Q B₂ :=
  ⟨h₁.fits, h₁.post, h₂⟩

theorem hctx_merge_ok_dyn (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {B₁ B₂ : ℕ}
    (h₁ : hctx.OK P cm Q B₁)
    (h₂ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      dynX hctx.base.A (wtSite wt) (hctx.liftUqC cm) ρ ≤ B₂) :
    (hop2LiftCtxWithWt hctx wt hwt).OK P cm Q B₂ := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A (wtSite wt) P
    ((hop2LiftCtxWithWt hctx wt hwt).liftUqC cm) Q B₂
  rw [hop2LiftCtxWithWt_liftUqC hctx wt hwt]
  exact ⟨h₁.fits, h₁.post, h₂⟩

omit [BitCodec Pt] [SampleableType Pt] in
theorem spkPureOnlyE_liftExpr_of_isOpFreeE :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      isOpFreeE e = true →
      spkPureOnlyE (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => Bool.noConfusion h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h =>
      spkPureOnlyE_liftExpr_of_isOpFreeE a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [liftExpr, spkPureOnlyE]
      rw [spkPureOnlyE_liftExpr_of_isOpFreeE a ha, spkPureOnlyE_liftExpr_of_isOpFreeE b hb]; rfl
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      obtain ⟨⟨ha, hb⟩, hc⟩ :=
        (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp
      dsimp only [liftExpr, spkPureOnlyE]
      rw [spkPureOnlyE_liftExpr_of_isOpFreeE a ha, spkPureOnlyE_liftExpr_of_isOpFreeE b hb,
        spkPureOnlyE_liftExpr_of_isOpFreeE c hc]; rfl

private theorem noQueriesC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      noQueriesC (cm.renameM ξ) = noQueriesC cm
  | _, _, _, .ret _, _ | _, _, _, .sample _ _, _ | _, _, _, .query _ _, _ => rfl
  | _, _, _, .bind c k, ξ => by
      dsimp only [Comp.renameM, noQueriesC]
      rw [noQueriesC_renameM c ξ, noQueriesC_renameM k (liftRen ξ)]
  | _, _, _, .ite _ c k, ξ => by
      dsimp only [Comp.renameM, noQueriesC]
      rw [noQueriesC_renameM c ξ, noQueriesC_renameM k ξ]
  | _, _, _, .caseOpt _ c k, ξ => by
      dsimp only [Comp.renameM, noQueriesC]
      rw [noQueriesC_renameM c ξ, noQueriesC_renameM k (liftRen ξ)]
  | _, _, _, .caseSum _ c k, ξ => by
      dsimp only [Comp.renameM, noQueriesC]
      rw [noQueriesC_renameM c (liftRen ξ), noQueriesC_renameM k (liftRen ξ)]
  | _, _, _, .iter _ _ b, ξ | _, _, _, .findM _ _ b, ξ | _, _, _, .anyM _ _ b, ξ
  | _, _, _, .mapM _ _ b, ξ | _, _, _, .consumeFirstM _ _ b _, ξ => by
      dsimp only [Comp.renameM, noQueriesC]; rw [noQueriesC_renameM b (liftRen ξ)]
  | _, _, _, .foldM _ _ _ b, ξ => by
      dsimp only [Comp.renameM, noQueriesC]; rw [noQueriesC_renameM b (liftRen (liftRen ξ))]

private theorem liftRe_congr_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true)
    (h₂ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true) :
    reSampC ctx.f (dropSamplePtC c₁ h₁) = reSampC ctx.f (dropSamplePtC c₂ h₂) := by
  subst heq; rfl

private theorem noSamp_of_eq_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true) :
    noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true := by
  subst heq; exact h₁

private theorem noSamp_wk_e_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∃ hno : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) = true,
      reSampC ctx.f (dropSamplePtC ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) hno) =
        (ctx.liftReE e).renameM ξ := by
  have heq := liftE_renameM_eq (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e ξ
  have h0 := noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (e.renameM ξ)
  refine ⟨noSamp_of_eq_s1 ctx heq h0, ?_⟩
  exact (liftRe_congr_s1 ctx heq _ _).symm.trans (ctx.liftReE_renameM e ξ)

theorem dynX_liftReE_of_qFree (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hq : qFree ctx.tbl e = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE e) ρ = 0 := by
  rw [ctx.liftReE_of_qFree e hq]
  exact exprWork_zero e ρ

theorem dynX_liftReE_letE_of_qFree_fst (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) b)
    (hqa : qFree ctx.tbl ea = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.letE ea eb)) ρ =
      dynX ctx.A (wtSite wt) (ctx.liftReE eb) (.cons (ea.eval ρ) ρ) := by
  by_cases hqb : qFree ctx.tbl eb = true
  · have hq : qFree ctx.tbl (.letE ea eb) = true := by dsimp only [qFree]; rw [hqa, hqb]; rfl
    rw [dynX_liftReE_of_qFree ctx wt (.letE ea eb) hq ρ,
      dynX_liftReE_of_qFree ctx wt eb hqb (.cons (ea.eval ρ) ρ)]
  · simp only [Bool.not_eq_true] at hqb
    have hq : qFree ctx.tbl (.letE ea eb) = false := by dsimp only [qFree]; rw [hqa, hqb]; rfl
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.letE ea eb) =
        .bind (liftE _ _ _ _ ea) (liftE _ _ _ _ eb) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    have hno := noSamp_of_eq_s1 ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.letE ea eb))
    have hre : ctx.liftReE (.letE ea eb) = .bind (ctx.liftReE ea) (ctx.liftReE eb) := by
      dsimp only [SpkLiftCtx.liftReE]; exact liftRe_congr_s1 ctx hl _ hno
    rw [hre, ctx.liftReE_of_qFree ea hqa]
    dsimp only [dynX, wtSite_f, wireEval]
    rw [exprWork_zero ea ρ, Nat.zero_add]
    have hgs : gsupp ctx.J_rs ctx.A (pure (ea.eval ρ)) = {ea.eval ρ} := by
      ext v; simp [gsupp]
    rw [hgs, Set.image_singleton, csSup_singleton]

theorem dynX_liftReE_caseOpt_of_qFree_branches
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (ee : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (en : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (es : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) t)
    (hqn : qFree ctx.tbl en = true) (hqs : qFree ctx.tbl es = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.caseOpt ee en es)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE ee) ρ := by
  by_cases hqe : qFree ctx.tbl ee = true
  · have hq : qFree ctx.tbl (.caseOpt ee en es) = true := by
      dsimp only [qFree]; rw [hqe, hqn, hqs]; rfl
    rw [dynX_liftReE_of_qFree ctx wt (.caseOpt ee en es) hq ρ]; exact Nat.zero_le _
  · simp only [Bool.not_eq_true] at hqe
    have hq : qFree ctx.tbl (.caseOpt ee en es) = false := by
      dsimp only [qFree]; rw [hqe]; rfl
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.opt a :: Γ) u := fun ⦃_⦄ v => .succ v
    let ξ_s : ∀ ⦃u⦄, Var (a :: Γ) u → Var (a :: .opt a :: Γ) u := liftRen ξ_wk
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.caseOpt ee en es) =
        .bind (liftE _ _ _ _ ee)
          (.caseOpt (.var .zero) ((liftE _ _ _ _ en).renameM ξ_wk)
            ((liftE _ _ _ _ es).renameM ξ_s)) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq_s1 ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.caseOpt ee en es))
    obtain ⟨_, hwkn⟩ := noSamp_wk_e_s1 ctx en ξ_wk
    obtain ⟨_, hwks⟩ := noSamp_wk_e_s1 ctx es ξ_s
    have hre : ctx.liftReE (.caseOpt ee en es) =
        .bind (ctx.liftReE ee)
          (.caseOpt (.var .zero) ((ctx.liftReE en).renameM ξ_wk)
            ((ctx.liftReE es).renameM ξ_s)) := by
      dsimp only [SpkLiftCtx.liftReE]
      rw [liftRe_congr_s1 ctx hl _ hno]; dsimp only [dropSamplePtC, reSampC]; rw [hwkn, hwks]; rfl
    rw [hre]
    have hnoK : noQueriesC
        (Comp.caseOpt (I := ctx.J_rs) (.var .zero) ((ctx.liftReE en).renameM ξ_wk)
          ((ctx.liftReE es).renameM ξ_s)) = true := by
      dsimp only [noQueriesC]
      rw [noQueriesC_renameM, noQueriesC_renameM, ctx.liftReE_of_qFree en hqn,
        ctx.liftReE_of_qFree es hqs]; rfl
    rw [dynX_bind]
    have hsup0 : sSup ((fun x => dynX ctx.A (wtSite wt)
        (.caseOpt (.var .zero) ((ctx.liftReE en).renameM ξ_wk) ((ctx.liftReE es).renameM ξ_s))
        (.cons x ρ)) '' gsupp ctx.J_rs ctx.A (wireEval (ctx.liftReE ee) ρ)) = 0 := by
      refine sSup_eq_zero_of_forall_zero _ ?_
      rintro _ ⟨x, _, rfl⟩
      exact dynX_wtSite_eq_zero_of_noQueriesC ctx.A wt _ (.cons x ρ) hnoK
    rw [hsup0, Nat.add_zero]

theorem dynX_liftReE_ite_of_qFree_branches
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (et ef : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hqt : qFree ctx.tbl et = true) (hqf : qFree ctx.tbl ef = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.ite eb et ef)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE eb) ρ := by
  by_cases hqb : qFree ctx.tbl eb = true
  · have hq : qFree ctx.tbl (.ite eb et ef) = true := by
      dsimp only [qFree]; rw [hqb, hqt, hqf]; rfl
    rw [dynX_liftReE_of_qFree ctx wt (.ite eb et ef) hq ρ]; exact Nat.zero_le _
  · simp only [Bool.not_eq_true] at hqb
    have hq : qFree ctx.tbl (.ite eb et ef) = false := by
      dsimp only [qFree]; rw [hqb]; rfl
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.ite eb et ef) =
        .bind (liftE _ _ _ _ eb)
          (.ite (.var .zero) ((liftE _ _ _ _ et).renameM ξ_wk)
            ((liftE _ _ _ _ ef).renameM ξ_wk)) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq_s1 ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.ite eb et ef))
    obtain ⟨_, hwkt⟩ := noSamp_wk_e_s1 ctx et ξ_wk
    obtain ⟨_, hwkf⟩ := noSamp_wk_e_s1 ctx ef ξ_wk
    have hre : ctx.liftReE (.ite eb et ef) =
        .bind (ctx.liftReE eb)
          (.ite (.var .zero) ((ctx.liftReE et).renameM ξ_wk)
            ((ctx.liftReE ef).renameM ξ_wk)) := by
      dsimp only [SpkLiftCtx.liftReE]
      rw [liftRe_congr_s1 ctx hl _ hno]; dsimp only [dropSamplePtC, reSampC]; rw [hwkt, hwkf]; rfl
    rw [hre]
    have hnoK : noQueriesC
        (Comp.ite (I := ctx.J_rs) (.var .zero) ((ctx.liftReE et).renameM ξ_wk)
          ((ctx.liftReE ef).renameM ξ_wk)) = true := by
      dsimp only [noQueriesC]
      rw [noQueriesC_renameM, noQueriesC_renameM, ctx.liftReE_of_qFree et hqt,
        ctx.liftReE_of_qFree ef hqf]; rfl
    rw [dynX_bind]
    have hsup0 : sSup ((fun x => dynX ctx.A (wtSite wt)
        (.ite (.var .zero) ((ctx.liftReE et).renameM ξ_wk) ((ctx.liftReE ef).renameM ξ_wk))
        (.cons x ρ)) '' gsupp ctx.J_rs ctx.A (wireEval (ctx.liftReE eb) ρ)) = 0 := by
      refine sSup_eq_zero_of_forall_zero _ ?_
      rintro _ ⟨x, _, rfl⟩
      exact dynX_wtSite_eq_zero_of_noQueriesC ctx.A wt _ (.cons x ρ) hnoK
    rw [hsup0, Nat.add_zero]

private theorem dynX_wtSite_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (wt : (wireSpec I).Domain → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      dynX A (wtSite wt) (cm.renameM ξ) ρ' = dynX A (wtSite wt) cm ρ
  | _, _, _, .ret e, ξ, _, ρ', _ => by
      dsimp only [Comp.renameM, dynX, wtSite_f]
      rw [exprWork_zero (e.renameM ξ) ρ', exprWork_zero e _]
  | _, _, _, .sample _ e, ξ, _, ρ', _ => by
      dsimp only [Comp.renameM, dynX, wtSite_f, wtSite_s]
      rw [exprWork_zero (e.renameM ξ) ρ', exprWork_zero e _]
  | _, _, _, .query g e, ξ, ρ, ρ', hξ => by
      dsimp only [Comp.renameM, dynX, wtSite_f, wtSite_q]
      rw [exprWork_zero (e.renameM ξ) ρ', exprWork_zero e ρ, Expr.renameM_eval e hξ]
  | _, _, _, .bind c k, ξ, ρ, ρ', hξ => by
      dsimp only [Comp.renameM, dynX]
      rw [dynX_wtSite_renameM A wt c ξ ρ ρ' hξ, wireEval_renameM c ξ ρ ρ' hξ]
      congr 2; ext v; simp only [Set.mem_image]
      exact ⟨fun ⟨x, hx, hv⟩ => ⟨x, hx,
        (dynX_wtSite_renameM A wt k (liftRen ξ) (.cons x ρ) (.cons x ρ')
          (fun _ u => by rcases u with _ | w' <;> [rfl; exact hξ w'])).symm.trans hv⟩,
        fun ⟨x, hx, hv⟩ => ⟨x, hx,
          (dynX_wtSite_renameM A wt k (liftRen ξ) (.cons x ρ) (.cons x ρ')
            (fun _ u => by rcases u with _ | w' <;> [rfl; exact hξ w'])).trans hv⟩⟩
  | _, _, _, .ite b c d, ξ, ρ, ρ', hξ => by
      dsimp only [Comp.renameM, dynX, wtSite_f]
      rw [exprWork_zero (b.renameM ξ) ρ', exprWork_zero b ρ, Expr.renameM_eval b hξ]
      split_ifs
      · exact congrArg (0 + ·) (dynX_wtSite_renameM A wt c ξ ρ ρ' hξ)
      · exact congrArg (0 + ·) (dynX_wtSite_renameM A wt d ξ ρ ρ' hξ)
  | _, _, _, .caseOpt e n s, ξ, ρ, ρ', hξ => by
      dsimp only [Comp.renameM, dynX, wtSite_f]
      rw [exprWork_zero (e.renameM ξ) ρ', exprWork_zero e ρ, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | none => exact congrArg (0 + ·) (dynX_wtSite_renameM A wt n ξ ρ ρ' hξ)
      | some v =>
          exact congrArg (0 + ·) (dynX_wtSite_renameM A wt s (liftRen ξ) (.cons v ρ) (.cons v ρ')
            (fun _ u => by rcases u with _ | w' <;> [rfl; exact hξ w']))
  | _, _, _, .caseSum e l r, ξ, ρ, ρ', hξ => by
      dsimp only [Comp.renameM, dynX, wtSite_f]
      rw [exprWork_zero (e.renameM ξ) ρ', exprWork_zero e ρ, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | inl v =>
          exact congrArg (0 + ·) (dynX_wtSite_renameM A wt l (liftRen ξ) (.cons v ρ) (.cons v ρ')
            (fun _ u => by rcases u with _ | w' <;> [rfl; exact hξ w']))
      | inr v =>
          exact congrArg (0 + ·) (dynX_wtSite_renameM A wt r (liftRen ξ) (.cons v ρ) (.cons v ρ')
            (fun _ u => by rcases u with _ | w' <;> [rfl; exact hξ w']))
  | _, _, _, .iter n e body, ξ, ρ, ρ', hξ => by
      dsimp only [Comp.renameM, dynX, wtSite_f]
      rw [exprWork_zero (e.renameM ξ) ρ', exprWork_zero e ρ, Expr.renameM_eval e hξ]
      have hsem : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ')
          (fun _ u => by rcases u with _ | w' <;> [rfl; exact hξ w'])
      have hdyn : ∀ a, dynX A (wtSite wt) (body.renameM (liftRen ξ)) (.cons a ρ') =
          dynX A (wtSite wt) body (.cons a ρ) :=
        fun a => dynX_wtSite_renameM A wt body (liftRen ξ) (.cons a ρ) (.cons a ρ')
          (fun _ u => by rcases u with _ | w' <;> [rfl; exact hξ w'])
      congr 2; congr 1; ext v; simp only [Set.mem_ofPred_eq, hsem, hdyn]
  | _, _, _, .findM K l p, ξ, ρ, ρ', hξ | _, _, _, .anyM K l p, ξ, ρ, ρ', hξ
  | _, _, _, .mapM K l p, ξ, ρ, ρ', hξ => by
      dsimp only [Comp.renameM, dynX, wtSite_f]
      rw [exprWork_zero (l.renameM ξ) ρ', exprWork_zero l ρ, Expr.renameM_eval l hξ]
      have hdyn : (fun x => dynX A (wtSite wt) (p.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => dynX A (wtSite wt) p (.cons x ρ)) :=
        funext fun x => dynX_wtSite_renameM A wt p (liftRen ξ) (.cons x ρ) (.cons x ρ')
          (fun _ u => by rcases u with _ | w' <;> [rfl; exact hξ w'])
      rw [hdyn]
  | _, _, _, .consumeFirstM K l p mk, ξ, ρ, ρ', hξ => by
      dsimp only [Comp.renameM, dynX, wtSite_f]
      rw [exprWork_zero (l.renameM ξ) ρ', exprWork_zero l ρ, Expr.renameM_eval l hξ]
      have hdyn : (fun x => dynX A (wtSite wt) (p.renameM (liftRen ξ)) (.cons x ρ') +
            exprWork (fun _ _ => 0) (mk.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => dynX A (wtSite wt) p (.cons x ρ) + exprWork (fun _ _ => 0) mk (.cons x ρ)) :=
        funext fun x => by
          rw [exprWork_zero, exprWork_zero,
            dynX_wtSite_renameM A wt p (liftRen ξ) (.cons x ρ) (.cons x ρ')
              (fun _ u => by rcases u with _ | w' <;> [rfl; exact hξ w'])]
      rw [hdyn]
  | _, _, _, .foldM K l z f, ξ, ρ, ρ', hξ => by
      dsimp only [Comp.renameM, dynX, wtSite_f]
      rw [exprWork_zero (l.renameM ξ) ρ', exprWork_zero l ρ,
        exprWork_zero (z.renameM ξ) ρ', exprWork_zero z ρ,
        Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
      have hsem : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
            (fun _ u => by rcases u with _ | (_ | w') <;> [rfl; rfl; exact hξ w'])
      have hdyn : ∀ x acc,
          dynX A (wtSite wt) (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ')) =
            dynX A (wtSite wt) f (.cons x (.cons acc ρ)) :=
        fun x acc => dynX_wtSite_renameM A wt f (liftRen (liftRen ξ))
          (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
          (fun _ u => by rcases u with _ | (_ | w') <;> [rfl; rfl; exact hξ w'])
      congr 2; congr 1; ext v; simp only [Set.mem_ofPred_eq, hsem, hdyn]

theorem dynX_liftReE_ite_of_qFree_cond_then
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (et ef : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hqb : qFree ctx.tbl eb = true) (hqt : qFree ctx.tbl et = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.ite eb et ef)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE ef) ρ := by
  by_cases hqf : qFree ctx.tbl ef = true
  · have hq : qFree ctx.tbl (.ite eb et ef) = true := by
      dsimp only [qFree]; rw [hqb, hqt, hqf]; rfl
    rw [dynX_liftReE_of_qFree ctx wt (.ite eb et ef) hq ρ]; exact Nat.zero_le _
  · simp only [Bool.not_eq_true] at hqf
    have hq : qFree ctx.tbl (.ite eb et ef) = false := by
      dsimp only [qFree]; rw [hqb, hqt, hqf]; rfl
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.ite eb et ef) =
        .bind (liftE _ _ _ _ eb)
          (.ite (.var .zero) ((liftE _ _ _ _ et).renameM ξ_wk)
            ((liftE _ _ _ _ ef).renameM ξ_wk)) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq_s1 ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.ite eb et ef))
    obtain ⟨_, hwkt⟩ := noSamp_wk_e_s1 ctx et ξ_wk
    obtain ⟨_, hwkf⟩ := noSamp_wk_e_s1 ctx ef ξ_wk
    have hre : ctx.liftReE (.ite eb et ef) =
        .bind (ctx.liftReE eb)
          (.ite (.var .zero) ((ctx.liftReE et).renameM ξ_wk)
            ((ctx.liftReE ef).renameM ξ_wk)) := by
      dsimp only [SpkLiftCtx.liftReE]
      rw [liftRe_congr_s1 ctx hl _ hno]; dsimp only [dropSamplePtC, reSampC]; rw [hwkt, hwkf]; rfl
    rw [hre, ctx.liftReE_of_qFree eb hqb, ctx.liftReE_of_qFree et hqt]
    dsimp only [dynX, wtSite_f, wireEval, Comp.renameM]
    rw [exprWork_zero eb ρ, Nat.zero_add]
    have hgs : gsupp ctx.J_rs ctx.A (pure (eb.eval ρ)) = {eb.eval ρ} := by
      ext v; simp [gsupp]
    rw [hgs, Set.image_singleton, csSup_singleton]
    cases eb.eval ρ
    · simp only [Expr.eval, env_get_zero, exprWork_zero, Nat.zero_add,
        Bool.false_eq_true, ↓reduceIte]
      exact (dynX_wtSite_renameM ctx.A wt (ctx.liftReE ef) ξ_wk ρ (.cons false ρ)
        (fun _ _ => rfl)).le
    · simp only [Expr.eval, env_get_zero, exprWork_zero, Nat.zero_add, ↓reduceIte]
      exact Nat.zero_le _

theorem dynX_liftReE_caseOpt_of_qFree_scrut_none
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (ee : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (en : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (es : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) t)
    (hqe : qFree ctx.tbl ee = true) (hqn : qFree ctx.tbl en = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.caseOpt ee en es)) ρ =
      Option.elim (ee.eval ρ) 0
        (fun x => dynX ctx.A (wtSite wt) (ctx.liftReE es) (.cons x ρ)) := by
  by_cases hqs : qFree ctx.tbl es = true
  · have hq : qFree ctx.tbl (.caseOpt ee en es) = true := by
      dsimp only [qFree]; rw [hqe, hqn, hqs]; rfl
    rw [dynX_liftReE_of_qFree ctx wt (.caseOpt ee en es) hq ρ]
    cases ee.eval ρ with
    | none => rfl
    | some x => exact (dynX_liftReE_of_qFree ctx wt es hqs (.cons x ρ)).symm
  · simp only [Bool.not_eq_true] at hqs
    have hq : qFree ctx.tbl (.caseOpt ee en es) = false := by
      dsimp only [qFree]; rw [hqe, hqn, hqs]; rfl
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.opt a :: Γ) u := fun ⦃_⦄ v => .succ v
    let ξ_s : ∀ ⦃u⦄, Var (a :: Γ) u → Var (a :: .opt a :: Γ) u := liftRen ξ_wk
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.caseOpt ee en es) =
        .bind (liftE _ _ _ _ ee)
          (.caseOpt (.var .zero) ((liftE _ _ _ _ en).renameM ξ_wk)
            ((liftE _ _ _ _ es).renameM ξ_s)) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq_s1 ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.caseOpt ee en es))
    obtain ⟨_, hwkn⟩ := noSamp_wk_e_s1 ctx en ξ_wk
    obtain ⟨_, hwks⟩ := noSamp_wk_e_s1 ctx es ξ_s
    have hre : ctx.liftReE (.caseOpt ee en es) =
        .bind (ctx.liftReE ee)
          (.caseOpt (.var .zero) ((ctx.liftReE en).renameM ξ_wk)
            ((ctx.liftReE es).renameM ξ_s)) := by
      dsimp only [SpkLiftCtx.liftReE]
      rw [liftRe_congr_s1 ctx hl _ hno]; dsimp only [dropSamplePtC, reSampC]; rw [hwkn, hwks]; rfl
    rw [hre, ctx.liftReE_of_qFree ee hqe, ctx.liftReE_of_qFree en hqn]
    dsimp only [dynX, wtSite_f, wireEval, Comp.renameM]
    rw [exprWork_zero ee ρ, Nat.zero_add]
    have hgs : gsupp ctx.J_rs ctx.A (pure (ee.eval ρ)) = {ee.eval ρ} := by
      ext v; simp [gsupp]
    rw [hgs, Set.image_singleton, csSup_singleton]
    cases ee.eval ρ with
    | none =>
        dsimp only [dynX, wtSite_f, Expr.eval, Option.elim]
        rw [env_get_zero, exprWork_zero, Nat.zero_add]
        exact exprWork_zero _ _
    | some x =>
        dsimp only [dynX, wtSite_f, Expr.eval, Option.elim]
        rw [env_get_zero, exprWork_zero, Nat.zero_add]
        exact dynX_wtSite_renameM ctx.A wt (ctx.liftReE es) ξ_s (.cons x ρ)
          (.cons x (.cons (some x) ρ))
          (fun _ u => by rcases u with _ | _ <;> rfl)

theorem dynX_liftReE_caseSum_of_qFree_scrut_inl
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (ee : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (el : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) t)
    (er : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (b :: Γ) t)
    (hqe : qFree ctx.tbl ee = true) (hql : qFree ctx.tbl el = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.caseSum ee el er)) ρ =
      Sum.elim (fun _ => 0)
        (fun y => dynX ctx.A (wtSite wt) (ctx.liftReE er) (.cons y ρ)) (ee.eval ρ) := by
  by_cases hqr : qFree ctx.tbl er = true
  · have hq : qFree ctx.tbl (.caseSum ee el er) = true := by
      dsimp only [qFree]; rw [hqe, hql, hqr]; rfl
    rw [dynX_liftReE_of_qFree ctx wt (.caseSum ee el er) hq ρ]
    cases ee.eval ρ with
    | inl _ => rfl
    | inr y => exact (dynX_liftReE_of_qFree ctx wt er hqr (.cons y ρ)).symm
  · simp only [Bool.not_eq_true] at hqr
    have hq : qFree ctx.tbl (.caseSum ee el er) = false := by
      dsimp only [qFree]; rw [hqe, hql, hqr]; rfl
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.sum a b :: Γ) u := fun ⦃_⦄ v => .succ v
    let ξ_l : ∀ ⦃u⦄, Var (a :: Γ) u → Var (a :: .sum a b :: Γ) u := liftRen ξ_wk
    let ξ_r : ∀ ⦃u⦄, Var (b :: Γ) u → Var (b :: .sum a b :: Γ) u := liftRen ξ_wk
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.caseSum ee el er) =
        .bind (liftE _ _ _ _ ee)
          (.caseSum (.var .zero) ((liftE _ _ _ _ el).renameM ξ_l)
            ((liftE _ _ _ _ er).renameM ξ_r)) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq_s1 ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.caseSum ee el er))
    obtain ⟨_, hwkl⟩ := noSamp_wk_e_s1 ctx el ξ_l
    obtain ⟨_, hwkr⟩ := noSamp_wk_e_s1 ctx er ξ_r
    have hre : ctx.liftReE (.caseSum ee el er) =
        .bind (ctx.liftReE ee)
          (.caseSum (.var .zero) ((ctx.liftReE el).renameM ξ_l)
            ((ctx.liftReE er).renameM ξ_r)) := by
      dsimp only [SpkLiftCtx.liftReE]
      rw [liftRe_congr_s1 ctx hl _ hno]; dsimp only [dropSamplePtC, reSampC]; rw [hwkl, hwkr]; rfl
    rw [hre, ctx.liftReE_of_qFree ee hqe, ctx.liftReE_of_qFree el hql]
    dsimp only [dynX, wtSite_f, wireEval, Comp.renameM]
    rw [exprWork_zero ee ρ, Nat.zero_add]
    have hgs : gsupp ctx.J_rs ctx.A (pure (ee.eval ρ)) = {ee.eval ρ} := by
      ext v; simp [gsupp]
    rw [hgs, Set.image_singleton, csSup_singleton]
    cases ee.eval ρ with
    | inl _ =>
        dsimp only [dynX, wtSite_f, Expr.eval, Sum.elim]
        rw [env_get_zero, exprWork_zero, Nat.zero_add]
        exact exprWork_zero _ _
    | inr y =>
        dsimp only [dynX, wtSite_f, Expr.eval, Sum.elim]
        rw [env_get_zero, exprWork_zero, Nat.zero_add]
        exact dynX_wtSite_renameM ctx.A wt (ctx.liftReE er) ξ_r (.cons y ρ)
          (.cons y (.cons (.inr y) ρ))
          (fun _ u => by rcases u with _ | _ <;> rfl)

end LiftCtxWt

/-! ## §3. Mode-Generic `q`-Free `ok_hop2StepTrackC_wt` (`wExS = 3 * n_red + 16 * ℓ + 730000000`) -/

section Hop2StepTrackWt

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem ok_wk1Expr_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {a b : Ty ASig} {Γ : List (Ty ASig)}
    {P : a.denote → Prop} {P' : Env (a :: Γ) → Prop}
    {e : Expr AOps [a] b} {Q : b.denote → Prop} {B : ℕ}
    (h : ctx.OK (fun ρ₀ => P (ρ₀.get .zero)) (.ret e) (fun _ y => Q y) B)
    (hP : ∀ ρ', P' ρ' → P (envHd ρ')) :
    ctx.OK P' (.ret (wk1Expr (Γ := Γ) e)) (fun _ y => Q y) B :=
  ok_wk1Expr ctx (P := P) (Q := fun _ y => Q y) (Q' := fun _ y => Q y) e h hP (fun _ _ _ hy => hy)

private theorem ok_letE_wk1_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {a b : Ty ASig} {Γ : List (Ty ASig)}
    {P : Env Γ → Prop} (Pa : a.denote → Prop)
    (ea : Expr AOps Γ a) {e : Expr AOps [a] b} {Q : b.denote → Prop} {Ba Bb : ℕ}
    (h : ctx.OK (fun ρ₀ => Pa (ρ₀.get .zero)) (.ret e) (fun _ y => Q y) Bb)
    (ha : ctx.OK P (.ret ea) (fun _ x => Pa x) Ba) :
    ctx.OK P (.ret (.letE ea (wk1Expr (Γ := Γ) e))) (fun _ y => Q y) (Ba + Bb) :=
  ctx.ok_letE (Qa := fun _ x => Pa x) (Qu := fun _ y => Q y) ea (wk1Expr e) ha
    (ok_wk1Expr_s1 ctx (P := Pa) h (fun _ hp => hp.2))

private theorem ok_wk1Comp_s1 (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {a b : Ty ASig} {Γ : List (Ty ASig)}
    {P : a.denote → Prop} {P' : Env (a :: Γ) → Prop}
    {cm : Comp AOps (withAtomicSmp hctx.base.I₀) [a] b}
    {Q : b.denote → Prop} {B : ℕ}
    (h : hctx.OK (fun ρ₀ => P (ρ₀.get .zero)) cm (fun _ y => Q y) B)
    (hP : ∀ ρ', P' ρ' → P (envHd ρ')) :
    hctx.OK P' (wk1Comp (Γ := Γ) cm) (fun _ y => Q y) B :=
  ok_wk1Comp hctx (P := P) (Q := fun _ y => Q y) (Q' := fun _ y => Q y) h hP (fun _ _ _ hy => hy)

omit [BitCodec Pt] in
private theorem noPtEqC_embed_liftCompCoins_s1 {ι₀ : Type} {T₀ : OracleSpec ι₀}
    (I₀ : Iface ASig T₀) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT)
        (coinE2EIface (coinOnlyIface ℓ Pt)) Γ t),
      noPtEqC (embedAtomicSmp I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl c)) = true
  | _, _, .ret e => noPtEqE_liftExpr e
  | _, _, .sample s a => by
      rcases s with _ | N | (_ | _) <;>
        (dsimp only [liftCompCoins,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSampComp,
          embedAtomicSmp, noPtEqC]; exact noPtEqE_liftExpr a)
  | _, _, .query g _ => g.elim
  | _, _, .bind c k => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqC_embed_liftCompCoins_s1 I₀ c, noPtEqC_embed_liftCompCoins_s1 I₀ k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr b, noPtEqC_embed_liftCompCoins_s1 I₀ c,
        noPtEqC_embed_liftCompCoins_s1 I₀ d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr e, noPtEqC_embed_liftCompCoins_s1 I₀ b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr l, noPtEqC_embed_liftCompCoins_s1 I₀ p, noPtEqE_liftExpr mk]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr l, noPtEqE_liftExpr z, noPtEqC_embed_liftCompCoins_s1 I₀ f]; rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem noQueriesC_mkPtEqRet_s1
    {ι : Type} {T : OracleSpec ι} {J : Iface ASig T}
    {Γ : List (Ty ASig)} {td tc : Ty ASig}
    (hp : PtEqTagWit td tc) (e : Expr AOps Γ td) :
    noQueriesC (mkPtEqRet (J := J) hp e) = true := by
  rcases hp with ⟨rfl, rfl⟩; rfl

/-- `q`-free `wtSite` certificate for `hop2LookupE`: after `unqueryPtEqC`, the bounded `.foldrB L`
body contains zero `.query` nodes, so `L` contributes `0` extra query words! -/
private theorem ok_hop2LookupE_wt
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hrecv : Hop2RecvExprCerts hctx)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    (L : ℕ) (hLFit : Fits w L)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (lE : Expr AOps Γ (.list (hop2EntryTy ℓ Pt)))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT)
    (hnoL : noPtEqE lE = true) (hnoT : noPtEqE tE = true) (hnoQ : noPtEqE qE = true)
    {Bl Bt Bq Bl' Bt' Bq' : ℕ}
    (hl : hctx.base.OK P (.ret lE) (fun _ _ => True) Bl)
    (ht : hctx.base.OK P (.ret tE) (fun _ _ => True) Bt)
    (hq : hctx.base.OK P (.ret qE) (fun _ _ => True) Bq)
    (hl' : (spkLiftCtxWithWt hctx.base wt hwt).OK P (.ret lE) (fun _ _ => True) Bl')
    (ht' : (spkLiftCtxWithWt hctx.base wt hwt).OK P (.ret tE) (fun _ _ => True) Bt')
    (hq' : (spkLiftCtxWithWt hctx.base wt hwt).OK P (.ret qE) (fun _ _ => True) Bq') :
    (hop2LiftCtxWithWt hctx wt hwt).OK P
      (.ret (hop2LookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) L lE tE qE))
      (fun _ _ => True)
      (Bl' + Bt' + Bq') := by
  let hctx' := hop2LiftCtxWithWt hctx wt hwt
  have hfull := hrecv.ok_hop2LookupE L hLFit lE tE qE hnoL hnoT hnoQ hl ht hq
  dsimp only [hop2LookupE] at hfull ⊢
  let Γ1 : List (Ty ASig) := .prod (.list (hop2EntryTy ℓ Pt)) (.prod .nat PtT) :: Γ
  let Γ3 : List (Ty ASig) := hop2EntryTy ℓ Pt :: .opt BV256 :: Γ1
  let eqNE : Expr AOps Γ3 .bool := .eqN (.fst (.snd .v2)) (.fst (.fst .v0))
  let ptArgE : Expr AOps Γ3 (.prod PtT PtT) := .pair (.snd (.snd .v2)) (.snd (.fst .v0))
  let ptEqE : Expr AOps Γ3 .bool := sGroupOp .ptEq ptArgE
  let condE : Expr AOps Γ3 .bool := .and eqNE ptEqE
  let fBody : Expr AOps Γ3 (.opt BV256) := .ite condE (.some (.snd .v0)) .v1
  let foldE : Expr AOps Γ1 (.opt BV256) := .foldrB L (.fst .v0) .none fBody
  have harg' : hctx'.OK P (.ret (.pair lE (.pair tE qE))) (fun _ _ => True) (Bl' + (Bt' + Bq')) :=
    (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_pairE hctx'
      lE (.pair tE qE) (hctx'.of_noPtEqC hnoL hl')
      (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_pairE hctx'
        tE qE (hctx'.of_noPtEqC hnoT ht') (hctx'.of_noPtEqC hnoQ hq'))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have hnoQ_fold : noQueriesC (hctx.liftUqC (.ret foldE)) = true := by
    have hqPtEq : qFree hctx.base.tbl ptEqE = false := by
      dsimp only [ptEqE, sGroupOp, sessGroupOp, qFree]
      change (!(hctx.base.tbl oPtEq).isSome && _) = false
      rw [hctx.hSomPtEq]; rfl
    have hqCond : qFree hctx.base.tbl condE = false := by
      change (qFree hctx.base.tbl eqNE && qFree hctx.base.tbl ptEqE) = false
      rw [hqPtEq, Bool.and_false]
    have hqBody : qFree hctx.base.tbl fBody = false := by
      change (qFree hctx.base.tbl condE && qFree hctx.base.tbl (.some (.snd .v0)) &&
        qFree hctx.base.tbl .v1) = false
      rw [hqCond, Bool.false_and, Bool.false_and]
    have hqFold : qFree hctx.base.tbl foldE = false := by
      change (qFree hctx.base.tbl (.fst .v0) && qFree hctx.base.tbl .none &&
        qFree hctx.base.tbl fBody) = false
      rw [hqBody, Bool.and_false]
    have hnoPt : noQueriesC (hctx.liftUqC (.ret ptEqE)) = true := by
      let hSom : (hctx.base.tbl oPtEq).isSome = true := hctx.hSomPtEq
      let J₀ := withOpQ (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
      have hdite : ∀ {α : Type} {b : Bool} (hb : b = true) (t : b = true → α) (f : ¬b = true → α),
          (if h : b = true then t h else f h) = t hb := fun hb _ _ => by subst hb; rfl
      have hlPt : liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
          ptEqE =
          .bind (.ret ptArgE)
            (.bind (.query (I := J₀) (Sum.inl ⟨oPtEq, hSom⟩) (.var .zero))
              (.ret (((hctx.base.tbl oPtEq).get hSom).postE Γ3))) := by
        change liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
          (.op oPtEq ptArgE) = _
        dsimp only [liftE]
        rw [hdite hSom]
        exact congrArg (Comp.bind · _) (liftE_of_qFree_local _ _ _ _ ptArgE rfl)
      have hno0 := noSamp_of_eq_s1 hctx.base hlPt
        (noSamp_liftE_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
          isSamplePt ptEqE)
      have hrePt : hctx.base.liftReE ptEqE =
          .bind (.ret ptArgE)
            (.bind (.query (I := hctx.base.J_rs) (Sum.inl ⟨oPtEq, hSom⟩) (.var .zero))
              (.ret (((hctx.base.tbl oPtEq).get hSom).postE Γ3))) := by
        dsimp only [SpkLiftCtx.liftReE]
        exact liftRe_congr_s1 hctx.base hlPt _ hno0
      change noQueriesC (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE ptEqE)) = true
      rw [hrePt]
      dsimp only [unqueryPtEqC, Hop2LiftCtx.ptEqTag?,
        Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit.ctxPtEqTag?, oPtEq, noQueriesC]
      rw [noQueriesC_mkPtEqRet_s1]; rfl
    let ξ_b : ∀ ⦃u⦄, Var Γ3 u → Var (.bool :: Γ3) u := fun ⦃_⦄ v => .succ v
    have hlC : liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
        condE =
        .bind (.ret eqNE)
          (.bind ((liftE _ _ _ _ ptEqE).renameM ξ_b)
            (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
      change guardQ hctx.base.tbl condE _ = _
      dsimp only [guardQ]; rw [hqCond]; rfl
    have hnoC := noSamp_of_eq_s1 hctx.base hlC
      (noSamp_liftE_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
        isSamplePt condE)
    obtain ⟨_, hwkPt⟩ := noSamp_wk_e_s1 hctx.base ptEqE ξ_b
    have hreC : hctx.base.liftReE condE =
        .bind (.ret eqNE)
          (.bind ((hctx.base.liftReE ptEqE).renameM ξ_b)
            (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
      dsimp only [SpkLiftCtx.liftReE]
      rw [liftRe_congr_s1 hctx.base hlC _ hnoC]
      dsimp only [dropSamplePtC, reSampC]
      rw [hwkPt]; rfl
    have hnoCond : noQueriesC (hctx.liftUqC (.ret condE)) = true := by
      change noQueriesC (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE condE)) = true
      rw [hreC]
      simp only [unqueryPtEqC, noQueriesC, Bool.true_and, Bool.and_true,
        unqueryPtEqC_renameM_eq, noQueriesC_renameM]
      exact hnoPt
    have hlB : liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
        fBody =
        .bind (liftE _ _ _ _ condE)
          (.ite (.var .zero)
            (.ret (.some (.snd (.var (.succ .zero)))))
            (.ret (.var (.succ (.succ .zero))))) := by
      change guardQ hctx.base.tbl fBody _ = _
      dsimp only [guardQ]; rw [hqBody]; rfl
    have hnoB := noSamp_of_eq_s1 hctx.base hlB
      (noSamp_liftE_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
        isSamplePt fBody)
    have hreB : hctx.base.liftReE fBody =
        .bind (hctx.base.liftReE condE)
          (.ite (.var .zero)
            (.ret (.some (.snd (.var (.succ .zero)))))
            (.ret (.var (.succ (.succ .zero))))) := by
      dsimp only [SpkLiftCtx.liftReE]
      exact liftRe_congr_s1 hctx.base hlB _ hnoB
    have hnoBody : noQueriesC (hctx.liftUqC (.ret fBody)) = true := by
      change noQueriesC (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE fBody)) = true
      rw [hreB]
      simp only [unqueryPtEqC, noQueriesC, Bool.and_true]
      exact hnoCond
    let ξ_f : ∀ ⦃u⦄, Var Γ3 u →
        Var (hop2EntryTy ℓ Pt :: .opt BV256 :: .opt BV256 ::
          .list (hop2EntryTy ℓ Pt) :: .list (hop2EntryTy ℓ Pt) :: Γ1) u :=
      liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))
    have hlF : liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
        foldE =
        .bind (.ret (.fst .v0))
          (.bind (.foldM L (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
            (.bind (.ret .none)
              (.foldM L (.var (.succ .zero)) (.var .zero)
                ((liftE _ _ _ _ fBody).renameM ξ_f)))) := by
      change guardQ hctx.base.tbl foldE _ = _
      dsimp only [guardQ]; rw [hqFold]; rfl
    have hnoF := noSamp_of_eq_s1 hctx.base hlF
      (noSamp_liftE_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
        isSamplePt foldE)
    obtain ⟨_, hwkB⟩ := noSamp_wk_e_s1 hctx.base fBody ξ_f
    have hreF : hctx.base.liftReE foldE =
        .bind (.ret (.fst (.var .zero)))
          (.bind (.foldM L (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
            (.bind (.ret .none)
              (.foldM L (.var (.succ .zero)) (.var .zero)
                ((hctx.base.liftReE fBody).renameM ξ_f)))) := by
      dsimp only [SpkLiftCtx.liftReE]
      rw [liftRe_congr_s1 hctx.base hlF _ hnoF]
      dsimp only [dropSamplePtC, reSampC]
      rw [hwkB]; rfl
    change noQueriesC (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE foldE)) = true
    rw [hreF]
    simp only [unqueryPtEqC, noQueriesC, Bool.true_and, unqueryPtEqC_renameM_eq, noQueriesC_renameM]
    exact hnoBody
  refine hctx_merge_ok_dyn hctx wt hwt hfull ?_
  intro ρ hp hρ
  by_cases hqAll : qFree hctx.base.tbl (.letE (.pair lE (.pair tE qE)) foldE) = true
  · have hqFold : qFree hctx.base.tbl foldE = true := (Bool.and_eq_true_iff.mp hqAll).2
    have hqPtEq : qFree hctx.base.tbl ptEqE = false := by
      dsimp only [ptEqE, sGroupOp, sessGroupOp, qFree]
      change (!(hctx.base.tbl oPtEq).isSome && _) = false
      rw [hctx.hSomPtEq]; rfl
    dsimp only [foldE, fBody, condE, qFree] at hqFold
    rw [hqPtEq] at hqFold
    exact Bool.noConfusion hqFold
  · simp only [Bool.not_eq_true] at hqAll
    have hlLet : liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
        (.letE (.pair lE (.pair tE qE)) foldE) =
        .bind (liftE _ _ _ _ (.pair lE (.pair tE qE))) (liftE _ _ _ _ foldE) := by
      dsimp only [liftE, guardQ]; simp only [hqAll, Bool.false_eq_true, ↓reduceIte]
    have hnoL0 := noSamp_of_eq_s1 hctx.base hlLet
      (noSamp_liftE_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
        isSamplePt (.letE (.pair lE (.pair tE qE)) foldE))
    have hreE : hctx.base.liftReE (.letE (.pair lE (.pair tE qE)) foldE) =
        .bind (hctx.base.liftReE (.pair lE (.pair tE qE))) (hctx.base.liftReE foldE) := by
      dsimp only [SpkLiftCtx.liftReE]
      exact liftRe_congr_s1 hctx.base hlLet _ hnoL0
    have hreLet : hctx.liftUqC (.ret (.letE (.pair lE (.pair tE qE)) foldE)) =
        .bind (hctx.liftUqC (.ret (.pair lE (.pair tE qE)))) (hctx.liftUqC (.ret foldE)) := by
      change unqueryPtEqC hctx.ptEqTag?
          (hctx.base.liftReE (.letE (.pair lE (.pair tE qE)) foldE)) =
        .bind (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE (.pair lE (.pair tE qE))))
          (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE foldE))
      rw [hreE]; rfl
    change dynX hctx.base.A (wtSite wt)
      (hctx.liftUqC (.ret (.letE (.pair lE (.pair tE qE)) foldE))) ρ ≤ Bl' + Bt' + Bq'
    rw [hreLet, dynX_bind]
    have hsup0 : sSup ((fun x => dynX hctx.base.A (wtSite wt) (hctx.liftUqC (.ret foldE))
        (.cons x ρ)) '' gsupp hctx.base.J_rs hctx.base.A
          (wireEval (hctx.liftUqC (.ret (.pair lE (.pair tE qE)))) ρ)) = 0 := by
      refine sSup_eq_zero_of_forall_zero _ ?_
      rintro _ ⟨x, _, rfl⟩
      exact dynX_wtSite_eq_zero_of_noQueriesC hctx.base.A wt _ (.cons x ρ) hnoQ_fold
    rw [hsup0, Nat.add_zero]
    have hd : dynX hctx'.base.A hctx'.base.W
        (hctx'.liftUqC (.ret (.pair lE (.pair tE qE)))) ρ ≤ Bl' + (Bt' + Bq') :=
      harg'.dyn ρ hp hρ
    have hd' := hop2LiftCtxWithWt_dynX_le hctx wt hwt hd
    exact le_trans hd' (by omega)

/-- `q`-free `wtSite` certificate for `hop2LazyC` (`≤ Baux' + Bt' + Bq' + 16`, `0` `q`-term). -/
private theorem ok_hop2LazyC_wt
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hrecv : Hop2RecvExprCerts hctx)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    {q done : ℕ} (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT)
    (hnoAux : noPtEqE auxE = true) (hnoT : noPtEqE tE = true) (hnoQ : noPtEqE qE = true)
    {Baux Bt Bq Baux' Bt' Bq' : ℕ}
    (_haux : hctx.base.OK P (.ret auxE) (fun _ a => Hop2AuxCoreInv done a) Baux)
    (_ht : hctx.base.OK P (.ret tE) (fun _ _ => True) Bt)
    (_hq : hctx.base.OK P (.ret qE) (fun _ _ => True) Bq)
    (haux' : (spkLiftCtxWithWt hctx.base wt hwt).OK P (.ret auxE)
      (fun _ a => Hop2AuxCoreInv done a) Baux')
    (ht' : (spkLiftCtxWithWt hctx.base wt hwt).OK P (.ret tE) (fun _ _ => True) Bt')
    (hq' : (spkLiftCtxWithWt hctx.base wt hwt).OK P (.ret qE) (fun _ _ => True) Bq') :
    (hop2LiftCtxWithWt hctx wt hwt).OK P (hop2LazyC M q auxE tE qE)
      (fun _ out => Hop2AuxMidInv done out.2)
      (Baux' + Bt' + Bq' + 16) := by
  let hctx' := hop2LiftCtxWithWt hctx wt hwt
  have hqFit : Fits w q := lt_of_le_of_lt (by omega) h2qFit
  let tOuter : Ty ASig := .prod (hop2AuxTy ℓ Pt) (.prod .nat PtT)
  have houter : hctx'.OK P (.ret (.pair auxE (.pair tE qE)))
      (fun _ v => Hop2AuxCoreInv done v.1) (Baux' + (Bt' + Bq')) := by
    have hb := (hctx'.base.ok_pairE auxE (.pair tE qE) haux'
      (hctx'.base.ok_pairE tE qE ht' hq')).conseq
      (fun _ h => h) (fun _ _ _ h => h.1) le_rfl
    have hno : noPtEqE (Expr.pair auxE (.pair tE qE)) = true := by
      dsimp only [noPtEqE]; rw [hnoAux, hnoT, hnoQ]; rfl
    exact hctx'.of_noPtEqC hno hb
  unfold hop2LazyC
  refine ok_bind_sub hctx' houter (by omega) ?_
  let P1 : Env (tOuter :: Γ) → Prop :=
    fun ρ1 => P (envTl ρ1) ∧ Hop2AuxCoreInv done (envHd ρ1).1
  have hlk := ok_hop2LookupE_wt hctx hrecv wt hwt q hqFit (P := P1)
    (auxLazy (.fst .v0)) (.fst (.snd .v0)) (.snd (.snd .v0)) rfl rfl rfl
    (ok_trivial20 hctx.base _ rfl rfl)
    (ok_trivial20 hctx.base _ rfl rfl)
    (ok_trivial20 hctx.base _ rfl rfl)
    (ctx_ret_pure_wt_zero hctx.base wt hwt (ok_trivial20 hctx.base _ rfl rfl) rfl rfl)
    (ctx_ret_pure_wt_zero hctx.base wt hwt (ok_trivial20 hctx.base _ rfl rfl) rfl rfl)
    (ctx_ret_pure_wt_zero hctx.base wt hwt (ok_trivial20 hctx.base _ rfl rfl) rfl rfl)
  rw [hM.embedCoin_eq]
  have hnoneBr : hctx'.OK (fun ρ1 => P1 ρ1 ∧ True)
      (.bind (embedAtomicSmp hctx.base.I₀ draw256Coin)
        (.ret (.pair .v0 (auxConsLazy (.fst .v1)
          (.pair (.pair (.fst (.snd .v1)) (.snd (.snd .v1))) .v0)))))
      (fun _ out => Hop2AuxMidInv done out.2) 16 := by
    refine ok_bind_sub hctx' (ok_draw256_embed hctx') (by omega) ?_
    have hcons0 := (hctx.base.ok_pairE .v0 _ (ok_var hctx.base .zero)
      (ok_auxConsLazy_mid hctx.base hd h2qFit
        (P := fun ρ2 : Env (BV256 :: tOuter :: Γ) => (P1 (envTl ρ2) ∧ True) ∧ True)
        (.fst .v1) (.pair (.pair (.fst (.snd .v1)) (.snd (.snd .v1))) .v0)
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ2 a ⟨⟨hp1, _⟩, _⟩ ha => by
            rcases ρ2 with _ | ⟨_, _ | ⟨v0, _⟩⟩; rw [ha]; exact hp1.2) le_rfl)
        (ok_trivial20 hctx.base _ rfl rfl))).conseq
      (fun _ h => h) (fun _ _ _ h => h.2) le_rfl
    exact hctx_ret_pure_wt_zero hctx wt hwt hcons0 rfl rfl
  have hsomeBr : hctx'.OK
      (fun ρ2 : Env (BV256 :: tOuter :: Γ) => P1 (envTl ρ2) ∧ True)
      (.ret (.pair .v0 (.fst .v1)))
      (fun _ out => Hop2AuxMidInv done out.2) 16 :=
    (hctx_ret_pure_wt_zero hctx wt hwt
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 out ⟨hp1, _⟩ hout => by
          rcases ρ2 with _ | ⟨_, _ | ⟨v0, _⟩⟩
          rw [hout]; exact hop2AuxMidInv_of_core hp1.2) le_rfl) rfl rfl).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide)
  exact (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseOpt_any
    (Bbody := 16) hctx' _ _ _ hlk hnoneBr hsomeBr).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem dynX_liftReE_snd_le
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    {Γ : List (Ty ASig)} {a b : Ty ASig}
    (e : Expr AOps Γ (.prod a b)) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.snd e)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE e) ρ := by
  by_cases hqe : qFree ctx.tbl e = true
  · have hq : qFree ctx.tbl (.snd e) = true := hqe
    rw [dynX_liftReE_of_qFree ctx wt (.snd e) hq ρ]; exact Nat.zero_le _
  · simp only [Bool.not_eq_true] at hqe
    have hq : qFree ctx.tbl (.snd e) = false := hqe
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.snd e) =
        .bind (liftE _ _ _ _ e) (.ret (.snd (.var .zero))) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    have hno := noSamp_of_eq_s1 ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.snd e))
    have hre : ctx.liftReE (.snd e) = .bind (ctx.liftReE e) (.ret (.snd (.var .zero))) := by
      dsimp only [SpkLiftCtx.liftReE]; exact liftRe_congr_s1 ctx hl _ hno
    rw [hre, dynX_bind]
    have hsup0 : sSup ((fun x => dynX ctx.A (wtSite wt)
        (Comp.ret (O := AOps) (.snd (.var .zero))) (.cons x ρ)) ''
        gsupp ctx.J_rs ctx.A (wireEval (ctx.liftReE e) ρ)) = 0 := by
      refine sSup_eq_zero_of_forall_zero _ ?_
      rintro _ ⟨x, _, rfl⟩
      exact exprWork_zero _ _
    rw [hsup0, Nat.add_zero]

private theorem dynX_wtSite_liftReE_op_of_qFree
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (hnoPt : o ≠ .inl (.inl (.inr .ptEq)))
    (hSom : (ctx.tbl o).isSome = true)
    {Γ : List (Ty ASig)}
    (argE : Expr AOps Γ ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o))
    (hqa : qFree ctx.tbl argE = true) (ρ : Env Γ) :
    1024 * dynX ctx.A (wtSite wt) (ctx.liftReE (.op o argE)) ρ ≤
      ctx.W.q (.inl ⟨o, hSom⟩) (argE.eval ρ) := by
  have _ := hnoPt
  let J₀ := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
  have hdite : ∀ {α : Type} {b : Bool} (hb : b = true) (t : b = true → α) (f : ¬b = true → α),
      (if h : b = true then t h else f h) = t hb := fun hb _ _ => by subst hb; rfl
  have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.op o argE) =
      .bind (.ret argE)
        (.bind (.query (I := J₀) (Sum.inl ⟨o, hSom⟩) (.var .zero))
          (.ret (((ctx.tbl o).get hSom).postE Γ))) := by
    dsimp only [liftE]
    rw [hdite hSom, liftE_of_qFree_local _ _ _ _ _ hqa]
  have hno := noSamp_of_eq_s1 ctx hl
    (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.op o argE))
  have hre : ctx.liftReE (.op o argE) =
      .bind (.ret argE)
        (.bind (.query (I := ctx.J_rs) (Sum.inl ⟨o, hSom⟩) (.var .zero))
          (.ret (((ctx.tbl o).get hSom).postE Γ))) := by
    dsimp only [SpkLiftCtx.liftReE]; exact liftRe_congr_s1 ctx hl _ hno
  rw [hre, dynX_bind]
  have harg0 : dynX ctx.A (wtSite wt) (.ret argE) ρ = 0 := exprWork_zero argE ρ
  rw [harg0, Nat.zero_add]
  have hgs : gsupp ctx.J_rs ctx.A (wireEval (.ret argE) ρ) = {argE.eval ρ} := by
    ext v; simp [wireEval, gsupp]
  rw [hgs, Set.image_singleton, csSup_singleton, dynX_bind]
  have hsup0 : sSup ((fun y => dynX ctx.A (wtSite wt) (.ret (((ctx.tbl o).get hSom).postE Γ))
      (.cons y (.cons (argE.eval ρ) ρ))) ''
      gsupp ctx.J_rs ctx.A (wireEval (Comp.query (O := AOps) (I := ctx.J_rs) (Sum.inl ⟨o, hSom⟩) (.var .zero))
        (.cons (argE.eval ρ) ρ))) = 0 := by
    refine sSup_eq_zero_of_forall_zero _ ?_
    rintro _ ⟨y, _, rfl⟩
    exact exprWork_zero _ _
  let qTerm := dynX ctx.A (wtSite wt)
    (Comp.query (O := AOps) (I := ctx.J_rs) (Sum.inl ⟨o, hSom⟩) (.var .zero))
    (.cons (argE.eval ρ) ρ)
  have hq0 : qTerm = 0 + wt ⟨.inl ⟨o, hSom⟩, argE.eval ρ⟩ := rfl
  have hsum : qTerm + sSup ((fun y => dynX ctx.A (wtSite wt) (.ret (((ctx.tbl o).get hSom).postE Γ))
      (.cons y (.cons (argE.eval ρ) ρ))) ''
      gsupp ctx.J_rs ctx.A (wireEval (Comp.query (O := AOps) (I := ctx.J_rs)
        (Sum.inl ⟨o, hSom⟩) (.var .zero)) (.cons (argE.eval ρ) ρ))) =
      wt ⟨.inl ⟨o, hSom⟩, argE.eval ρ⟩ :=
    (congrArg (Nat.add qTerm) hsup0).trans ((Nat.add_zero qTerm).trans (hq0.trans (Nat.zero_add _)))
  exact (congrArg (1024 * ·) hsum).trans_le (hwt (.inl ⟨o, hSom⟩) (argE.eval ρ))

/-- `q`-free `wtSite` certificate for `hop2DHC` (`0` `q`-term). -/
private theorem ok_hop2DHC_wt
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll hctx.base.J_rs hctx.base.A)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (hrecv : Hop2RecvExprCerts hctx)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    (B_wire : ℕ) {q done k : ℕ} (hd : done < q) (hk : k < 16)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256)
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256)
    (hnoCh : noPtEqE challE = true) (hnoAux : noPtEqE auxE = true)
    (hnoT : noPtEqE tE = true) (hnoCoins : noPtEqE coinsE = true)
    (hnoG : noPtEqE gE = true) (hnoSrk : noPtEqE srkE = true)
    (hnoC : noPtEqE cE = true) (hnoRc : noPtEqE rcE = true)
    {Bch Baux Bt Bcoins Bg Bsrk Bc Brc : ℕ}
    (hch : hctx.base.OK P (.ret challE) (fun _ _ => True) Bch)
    (haux : hctx.base.OK P (.ret auxE) (fun _ a => Hop2AuxCoreInv done a) Baux)
    (ht : hctx.base.OK P (.ret tE) (fun _ t => t ≤ 2 * done + 1) Bt)
    (hcoins : hctx.base.OK P (.ret coinsE) (fun _ _ => True) Bcoins)
    (hg : hctx.base.OK P (.ret gE) (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) Bg)
    (hsrk : hctx.base.OK P (.ret srkE) (fun _ _ => True) Bsrk)
    (hc : hctx.base.OK P (.ret cE) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) Bc)
    (hrc : hctx.base.OK P (.ret rcE) (fun _ _ => True) Brc) :
    (hop2LiftCtxWithWt hctx wt hwt).OK P (hop2DHC M q k challE auxE tE coinsE gE srkE cE rcE)
      (fun _ res => Hop2OutPost ℓ Pt done res.1 ∧ Hop2AuxMidInv done res.2)
      ((Bch + Baux + Bt + Bcoins + 2 * Bg + 2 * Bsrk + Bc + Brc + 2 ^ 29 + 2 ^ 26) / 1024 +
        B_wire + 8 * ℓ + 692000000) := by
  let hctx' := hop2LiftCtxWithWt hctx wt hwt
  have hepFit0 : Fits w (2 * done + 2) := lt_of_le_of_lt (by omega) h2qFit
  have hep144_0 : 2 * done + 2 ≤ 2 ^ 144 := by omega
  have hqp1Fit : Fits w (q + 1) := lt_of_le_of_lt (by omega) h2qFit
  have hkp1Fit : Fits w (k + 1) := fits_of_lt64 hctx.base.hw64 (k + 1) (by omega)
  have hf1 : Fits w 1 := fits_of_lt64 hctx.base.hw64 1 (by decide)
  let hasScE : Expr AOps Γ .bool :=
    .letE gE (wk1Expr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
  have hhasSc : hctx.base.OK P (.ret hasScE) (fun _ _ => True) (Bg + 2 ^ 29) :=
    hctx.base.ok_letE gE _ hg
      (ok_wk1Expr hctx.base (P := fun g => GhostSnapTightW ℓ Pt (2 * done + 2) g)
        (Q := fun _ _ => True) _
        (hrecv.ok_hasSenderChainE2EE hepFit0 hep144_0
          (fun ρ0 h0 => by cases ρ0 with | cons g0 _ => exact h0.1))
        (fun _ h => h.2) (fun _ _ _ _ => trivial))
  have hdhT : hctx.base.OK P (.ret (dhTargetPtAtomicE srkE)) (fun _ _ => True) (Bsrk + 2 ^ 26) :=
    hrecv.ok_dhTargetPtAtomicE srkE hnoSrk hsrk
  have hnoDhT : noPtEqE (dhTargetPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) srkE) = true := by
    dsimp only [dhTargetPtAtomicE, orE, sPtDecOp, sGroupOp, sCurveOp, sessPtDecOp,
      sessGroupOp, sessCurveOp, noPtEqE]
    rw [hnoSrk]; rfl
  have hnoHasSc : noPtEqE hasScE = true := by
    dsimp only [hasScE, noPtEqE]; rw [hnoG, noPtEqE_wk1_liftExpr]; rfl
  let t0 : Ty ASig :=
    .prod (.opt PtT)
      (.prod .bool
        (.prod (hop2ChallTy ℓ Pt)
          (.prod (hop2AuxTy ℓ Pt)
            (.prod .nat (.prod BV256 (.prod GhostStT (.prod PK (.prod (B 32) BV256))))))))
  let Qres : (hop2RecvResTy ℓ Pt).denote → Prop :=
    fun res => Hop2OutPost ℓ Pt done res.1 ∧ Hop2AuxMidInv done res.2
  have houter0 : hctx.OK P
      (.ret (.pair (dhTargetPtAtomicE srkE)
        (.pair hasScE
          (.pair challE
            (.pair auxE (.pair tE (.pair coinsE (.pair gE (.pair srkE (.pair cE rcE))))))))))
      (fun _ v =>
        Hop2AuxCoreInv done v.2.2.2.1 ∧
        v.2.2.2.2.1 ≤ 2 * done + 1 ∧
        GhostSnapTightW ℓ Pt (2 * done + 2) v.2.2.2.2.2.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) v.2.2.2.2.2.2.2.2.1).length ≤ B_wire)
      (Bch + Baux + Bt + Bcoins + 2 * Bg + 2 * Bsrk + Bc + Brc + 2 ^ 29 + 2 ^ 26) := by
    have hno : noPtEqC
        (Comp.ret (I := withAtomicSmp hctx.base.I₀) (Expr.pair (dhTargetPtAtomicE srkE)
          (.pair hasScE
            (.pair challE
              (.pair auxE (.pair tE (.pair coinsE (.pair gE (.pair srkE (.pair cE rcE)))))))))) =
        true := by
      dsimp only [noPtEqC, noPtEqE]
      rw [hnoDhT, hnoHasSc, hnoCh, hnoAux, hnoT, hnoCoins, hnoG, hnoSrk, hnoC, hnoRc]; rfl
    exact hctx.of_noPtEqC hno
      ((hctx.base.ok_pairE _ _ hdhT
        (hctx.base.ok_pairE _ _ hhasSc
          (hctx.base.ok_pairE _ _ hch
            (hctx.base.ok_pairE _ _ haux
              (hctx.base.ok_pairE _ _ ht
                (hctx.base.ok_pairE _ _ hcoins
                  (hctx.base.ok_pairE _ _ hg
                    (hctx.base.ok_pairE _ _ hsrk (hctx.base.ok_pairE _ _ hc hrc))))))))).conseq
        (fun _ h => h)
        (fun _ _ _ ⟨_, _, _, ha0, ht0, _, hg0, _, hc0, _⟩ => ⟨ha0, ht0, hg0, hc0⟩)
        (by omega))
  have houter := hctx_to_wt_div hctx hfin wt hwt houter0
  unfold hop2DHC
  refine ok_bind_sub hctx' houter (by omega) ?_
  let P1 : Env (t0 :: Γ) → Prop :=
    fun ρ1 => P (envTl ρ1) ∧
      Hop2AuxCoreInv done (envHd ρ1).2.2.2.1 ∧
      (envHd ρ1).2.2.2.2.1 ≤ 2 * done + 1 ∧
      GhostSnapTightW ℓ Pt (2 * done + 2) (envHd ρ1).2.2.2.2.2.2.1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ1).2.2.2.2.2.2.2.2.1).length ≤ B_wire
  let Bbody0 : ℕ := B_wire + 8 * ℓ + 691500000
  refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseOpt_any
    (P := P1) (Qe := fun _ _ => True) (Q := fun _ r => Qres r)
    (Be := 0) (Bbody := Bbody0)
    hctx' (.fst .v0) (.ret (.pair .none (.fst (.snd (.snd (.snd .v0)))))) _
    (hctx_ret_pure_wt_zero hctx wt hwt
      ((ok_fstE hctx.base (.var .zero) (ok_var hctx.base .zero)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) rfl rfl)
    ((hctx_ret_pure_wt_zero hctx wt hwt
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ1 r ⟨hp1, _⟩ hr => by
          rcases ρ1 with _ | ⟨v0, _⟩
          rw [hr]; exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core hp1.2.1⟩) le_rfl)
      rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let P2 : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P1 (envTl ρ2) ∧ True
  refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_ite_any
    (P := P2) (Qb := fun _ _ => True) (Q := fun _ r => Qres r) (Bb := 0) (Bbody := Bbody0)
    hctx' (.fst (.snd .v1)) _ (.ret (.pair .none (.fst (.snd (.snd (.snd .v1))))))
    (hctx_ret_pure_wt_zero hctx wt hwt
      (ok_pureE hctx.base _ rfl rfl fun _ _ _ => ⟨trivial, le_rfl, trivial⟩) rfl rfl)
    ?_
    ((hctx_ret_pure_wt_zero hctx wt hwt
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 r ⟨⟨hp1, _⟩, _⟩ hr => by
          rcases ρ2 with _ | ⟨_, _ | ⟨v0, _⟩⟩
          rw [hr]; exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core hp1.2.1⟩) le_rfl)
      rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let P3 : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P2 ρ2 ∧ True
  let qPtE : Expr AOps (PtT :: t0 :: Γ) PtT :=
    sGroupOp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0)
  have hqPt : ∀ {P' : Env (PtT :: t0 :: Γ) → Prop},
      hctx.base.OK P' (.ret qPtE) (fun _ _ => True) (2 ^ 22) := fun {_} =>
    (ok_ptDh hctx.base _ (ok_trivial20 hctx.base _ rfl rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
  have hqPt' : ∀ {P' : Env (PtT :: t0 :: Γ) → Prop},
      hctx'.base.OK P' (.ret qPtE) (fun _ _ => True) (2 ^ 12) := fun {_} =>
    (ctx_to_wt_div hctx.base hfin wt hwt hqPt).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
  have hqPtZ : hctx'.OK P3 (.ret (sGroupOp .ptIsZero qPtE)) (fun _ _ => True) (2 ^ 14) :=
    (hctx_to_wt_div hctx hfin wt hwt
      (hctx.of_noPtEqC rfl
        ((ok_ptIsZero hctx.base qPtE hqPt).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (by decide : _ ≤ 2 ^ 24)))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
  refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_ite_any
    (P := P3) (Q := fun _ r => Qres r) (Bbody := B_wire + 8 * ℓ + 691000000)
    hctx' _ (.ret (.pair .none (.fst (.snd (.snd (.snd .v1)))))) _ hqPtZ
    ((hctx_ret_pure_wt_zero hctx wt hwt
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 r ⟨⟨⟨hp1, _⟩, _⟩, _⟩ hr => by
          rcases ρ2 with _ | ⟨_, _ | ⟨v0, _⟩⟩
          rw [hr]; exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core hp1.2.1⟩) le_rfl)
      rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let P4 : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P3 ρ2 ∧ True
  have hltKp1 : hctx'.OK P4 (.ret (.lt (.fst (.snd (.snd (.snd (.snd .v1))))) (.nat (k + 1))))
      (fun _ _ => True) 0 :=
    hctx_ret_pure_wt_zero hctx wt hwt
      (ok_pureE hctx.base _ rfl rfl fun _ _ _ => ⟨⟨trivial, hkp1Fit⟩, le_rfl, trivial⟩) rfl rfl
  refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_ite_any
    (P := P4) (Q := fun _ r => Qres r)
    (Bbody := B_wire + 8 * ℓ + 691000000)
    hctx' _ _ _ hltKp1 ?thenKp1 ?elseKp1).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case thenKp1 =>
    let P5 : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P4 ρ2 ∧ True
    have hlk := ok_hop2LookupE_wt hctx hrecv wt hwt (q + 1) hqp1Fit (P := P5)
      (auxMade (.fst (.snd (.snd (.snd .v1)))))
      (.fst (.snd (.snd (.snd (.snd .v1)))))
      qPtE rfl rfl rfl
      (ok_trivial20 hctx.base _ rfl rfl)
      (ok_trivial20 hctx.base _ rfl rfl)
      hqPt
      (ctx_ret_pure_wt_zero hctx.base wt hwt (ok_trivial20 hctx.base _ rfl rfl) rfl rfl)
      (ctx_ret_pure_wt_zero hctx.base wt hwt (ok_trivial20 hctx.base _ rfl rfl) rfl rfl)
      hqPt'
    refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseOpt_any
      (P := P5) (Qe := fun _ _ => True) (Q := fun _ r => Qres r)
      (Bbody := B_wire + 8 * ℓ + 690500000)
      hctx' _ _ _ hlk ?lkNone ?lkSome).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case lkNone =>
      let P6 : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P5 ρ2 ∧ True
      have haux6 : hctx.base.OK P6 (.ret (.fst (.snd (.snd (.snd .v1)))))
          (fun _ a => Hop2AuxCoreInv done a) (2 ^ 20) :=
        (ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ2 a ⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩ ha => by
            rcases ρ2 with _ | ⟨_, _ | ⟨v0, _⟩⟩; rw [ha]; exact hp1.2.1) le_rfl
      have hlz := ok_hop2LazyC_wt (P := P6) hctx hM hrecv wt hwt hd h2qFit
        (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd (.snd (.snd .v1))))) qPtE rfl rfl rfl
        haux6
        (ok_trivial20 hctx.base _ rfl rfl)
        hqPt
        (ctx_ret_pure_wt_zero hctx.base wt hwt haux6 rfl rfl)
        (ctx_ret_pure_wt_zero hctx.base wt hwt (ok_trivial20 hctx.base _ rfl rfl) rfl rfl)
        hqPt'
      refine ok_bind_sub hctx' hlz (by omega) ?_
      have hexp : hctx'.OK
          (fun ρ3 : Env (.prod BV256 (hop2AuxTy ℓ Pt) :: PtT :: t0 :: Γ) =>
            P6 (envTl ρ3) ∧ Hop2AuxMidInv done (envHd ρ3).2)
          (.ret (sGroupOp .rootExpandPrg (.fst .v0))) (fun _ _ => True) (2 ^ 12) :=
        (hctx_to_wt_div hctx hfin wt hwt
          (hctx.of_noPtEqC rfl
            ((ok_rootExpandPrg hctx.base (.fst .v0) (ok_trivial20 hctx.base _ rfl rfl)).conseq
              (fun _ h => h) (fun _ _ _ _ => trivial) (by decide : _ ≤ 2 ^ 22)))).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
      refine ok_bind_sub hctx' hexp (by omega) ?_
      exact (hctx_to_wt_div hctx hfin wt hwt
        (ok_hop2FinishNoneC hctx hM hdr hrecv B_wire hd h2qFit h2q144 hWireFit
          _ _ _ _ (.fst .v0) (.snd .v0) (.snd .v1)
          rfl rfl rfl rfl rfl rfl rfl
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ4 g ⟨⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ hg0 => by
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
              rw [hg0]; exact hp1.2.2.2.1) le_rfl)
          (ok_trivial20 hctx.base _ rfl rfl)
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ4 c ⟨⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ hc0 => by
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
              rw [hc0]; exact hp1.2.2.2.2) le_rfl)
          (ok_trivial20 hctx.base _ rfl rfl)
          (ok_trivial20 hctx.base _ rfl rfl)
          (ok_trivial20 hctx.base _ rfl rfl)
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ4 a ⟨⟨_, hmid⟩, _⟩ ha0 => by
              rcases ρ4 with _ | ⟨_, _ | ⟨lz0, _⟩⟩
              rw [ha0]; exact hmid) le_rfl))).conseq
        (fun _ h => h) (fun _ _ _ h => h)
        (by
          refine (Nat.div_le_of_le_mul ?_).trans (le_rfl)
          omega)
    case lkSome =>
      let P6s : Env (BV256 :: PtT :: t0 :: Γ) → Prop := fun ρ3 => P5 (envTl ρ3) ∧ True
      have hjAdd : hctx.base.OK P6s
          (.ret (.add (.fst (.snd (.snd (.snd (.snd .v2))))) (.nat 1)))
          (fun _ j => j ≤ 2 * done + 2) 0 :=
        ok_pureE hctx.base _ rfl rfl fun ρ3 ⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by
          rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩
          have hle1 : v0.2.2.2.2.1 + 1 ≤ 2 * done + 2 := Nat.add_le_add_right hp1.2.2.1 1
          have hfit : Fits w (v0.2.2.2.2.1 + 1) :=
            lt_of_le_of_lt hle1 (lt_of_le_of_lt (by omega) h2qFit)
          exact ⟨⟨trivial, hf1, hfit⟩, le_rfl, hle1⟩
      have hsh0 := ok_hop2SendHalfSomeC (P := P6s) hctx hM hd hk h2qFit
        (.fst (.snd (.snd .v2)))
        (.add (.fst (.snd (.snd (.snd (.snd .v2))))) (.nat 1))
        (sGroupOp .ptDh (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))) .v1))
        rfl rfl rfl
        (ok_trivial20 hctx.base _ rfl rfl)
        hjAdd
        ((ok_ptDh hctx.base _ (ok_trivial20 hctx.base _ rfl rfl)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      have hsh := (hctx_to_wt_div hctx hfin wt hwt hsh0).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by decide : _ ≤ 2 ^ 19)
      refine ok_bind_sub hctx' hsh (by omega) ?_
      let P7 : Env (hop2SendHalfResTy ℓ Pt :: BV256 :: PtT :: t0 :: Γ) → Prop :=
        fun ρ4 => P6s (envTl ρ4) ∧
          (∀ v, envHd ρ4 = some v → ∀ j', v.1 = some j' → j' ≤ 2 * (done + 1) + 1)
      refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseOpt_any
        (P := P7)
        (Qe := fun _ o => ∀ v, o = some v → ∀ j', v.1 = some j' → j' ≤ 2 * (done + 1) + 1)
        (Q := fun _ r => Qres r)
        (Be := 0) (Bbody := B_wire + 8 * ℓ + 689500000)
        hctx' .v0 (.ret (.pair .none (.fst (.snd (.snd (.snd .v3)))))) _
        (hctx_ret_pure_wt_zero hctx wt hwt
          ((ok_var hctx.base .zero).conseq (fun _ h => h)
            (fun ρ4 _ hp7 ho => by rcases ρ4 with _ | ⟨o0, _⟩; subst ho; exact hp7.2) le_rfl)
          rfl rfl)
        ((hctx_ret_pure_wt_zero hctx wt hwt
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ4 r ⟨⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ hr => by
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
              rw [hr]; exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core hp1.2.1⟩) le_rfl)
          rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
        ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
      let tShIn : Ty ASig := .prod (.opt .nat) (.prod BV256 (.prod BV256 (.opt (hop2EntryTy ℓ Pt))))
      let P8 : Env (tShIn :: hop2SendHalfResTy ℓ Pt :: BV256 :: PtT :: t0 :: Γ) → Prop :=
        fun ρ5 => P7 (envTl ρ5) ∧
          (∀ v, some (envHd ρ5) = some v → ∀ j', v.1 = some j' → j' ≤ 2 * (done + 1) + 1)
      let Γ8 : List (Ty ASig) := tShIn :: hop2SendHalfResTy ℓ Pt :: BV256 :: PtT :: t0 :: Γ
      let p4 : Expr AOps Γ8 _ := .snd (.snd .v4)
      let g4 : Expr AOps Γ8 GhostStT := .fst (.snd (.snd (.snd (.snd p4))))
      let srk4 : Expr AOps Γ8 PK := .fst (.snd (.snd (.snd (.snd (.snd p4)))))
      let c4 : Expr AOps Γ8 (B 32) := .fst (.snd (.snd (.snd (.snd (.snd (.snd p4))))))
      let rc4 : Expr AOps Γ8 BV256 := .snd (.snd (.snd (.snd (.snd (.snd (.snd p4))))))
      have hfd0 := ok_finishHop2DHAtomicC (P := P8) hctx hM hdr hrecv B_wire hd h2qFit h2q144 hWireFit
        g4 srk4 c4 rc4 (.fst (.snd .v0)) .v2 (.fst (.snd (.snd .v0)))
        (.pair (.fst .v0) (.pair rc4 (.snd (.snd (.snd .v0)))))
        rfl rfl rfl rfl rfl rfl rfl rfl
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ5 g ⟨⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ hg0 => by
            rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩
            rw [hg0]; exact hp1.2.2.2.1) le_rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ5 c ⟨⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ hc0 => by
            rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩
            rw [hc0]; exact hp1.2.2.2.2) le_rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ5 u ⟨_, hsh0'⟩ hu j hj => by
            rcases ρ5 with _ | ⟨sh0, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩
            rw [hu] at hj
            exact hsh0' sh0 rfl j hj) le_rfl)
      have hfd : hctx'.OK P8 _ (fun _ out => Hop2OutPost ℓ Pt done out)
          (B_wire + 8 * ℓ + 689500000) :=
        (hctx_to_wt_div hctx hfin wt hwt hfd0).conseq
          (fun _ h => h) (fun _ _ _ h => h)
          (by refine Nat.div_le_of_le_mul ?_; omega)
      refine ok_bind_sub hctx' hfd (by omega) ?_
      exact (hctx_ret_pure_wt_zero hctx wt hwt
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ6 res ⟨⟨⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hout⟩ hres => by
            rcases ρ6 with _ | ⟨out0, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩⟩
            rw [hres]; exact ⟨hout, hop2AuxMidInv_of_core hp1.2.1⟩) le_rfl)
        rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case elseKp1 =>
    let P5e : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P4 ρ2 ∧ True
    have hst0 := hM.ok_stepC (P := P5e) (.fst (.fst (.snd (.snd .v1)))) qPtE rfl rfl
      (ok_trivial20 hctx.base _ rfl rfl) hqPt
    have hst := (hctx_to_wt_div hctx hfin wt hwt hst0).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide : _ ≤ 2 ^ 18)
    refine ok_bind_sub hctx' hst (by omega) ?_
    have hexp : hctx'.OK (fun ρ3 : Env (BV256 :: PtT :: t0 :: Γ) => P5e (envTl ρ3) ∧ True)
        (.ret (sGroupOp .rootExpandPrg .v0)) (fun _ _ => True) (2 ^ 12) :=
      (hctx_to_wt_div hctx hfin wt hwt
        (hctx.of_noPtEqC rfl
          ((ok_rootExpandPrg hctx.base (.var .zero)
            ((ok_var hctx.base .zero).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) (by decide : _ ≤ 2 ^ 22)))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
    refine ok_bind_sub hctx' hexp (by omega) ?_
    exact (hctx_to_wt_div hctx hfin wt hwt
      (ok_hop2FinishNoneC hctx hM hdr hrecv B_wire hd h2qFit h2q144 hWireFit
        _ _ _ _ (.fst .v0) (.snd .v0) _
        rfl rfl rfl rfl rfl rfl rfl
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ4 g ⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ hg0 => by
            rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
            rw [hg0]; exact hp1.2.2.2.1) le_rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ4 c ⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ hc0 => by
            rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
            rw [hc0]; exact hp1.2.2.2.2) le_rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ4 a ⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ ha0 => by
            rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
            rw [ha0]; exact hop2AuxMidInv_of_core hp1.2.1) le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ h => h)
      (by
        refine (Nat.div_le_of_le_mul ?_).trans le_rfl
        omega)

private theorem ok_pGet_sm_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop}
    (m : Expr AOps Γ (.prod t t)) (p : Expr AOps Γ .bool)
    {Qm : Env Γ → t.denote → Prop} {Bm Bp : ℕ}
    (hm : ctx.OK P (.ret m) (fun ρ xy => Qm ρ xy.1 ∧ Qm ρ xy.2) Bm)
    (hp : ctx.OK P (.ret p) (fun _ _ => True) Bp) :
    ctx.OK P (.ret (pGet m p)) Qm (Bm + Bp) := by
  dsimp only [pGet]
  refine (ctx.ok_letE (Bb := 0 + 0) (.pair m p) _ (ctx.ok_pairE m p hm hp) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine ok_iteE_plain (Bc := 0) (Bbody := 0) ctx (.snd .v0) (.snd (.fst .v0)) (.fst (.fst .v0))
    ((ok_sndE ctx (.var .zero) (ok_var ctx .zero)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    ((ok_sndE ctx _ (ok_fstE ctx (.var .zero) (ok_var ctx .zero))).conseq
      (fun _ h => h)
      (fun ρ1 _ ⟨_, hqm, _⟩ ⟨xy, h1, mp, h2, hmp⟩ => by
        rcases ρ1 with _ | ⟨⟨xy0, b0⟩, ρ0⟩
        dsimp [envTl, Env.get] at hqm hmp
        subst hmp; subst h2; subst h1
        exact hqm.2) le_rfl)
    ((ok_fstE ctx _ (ok_fstE ctx (.var .zero) (ok_var ctx .zero))).conseq
      (fun _ h => h)
      (fun ρ1 _ ⟨_, hqm, _⟩ ⟨xy, h1, mp, h2, hmp⟩ => by
        rcases ρ1 with _ | ⟨⟨xy0, b0⟩, ρ0⟩
        dsimp [envTl, Env.get] at hqm hmp
        subst hmp; subst h2; subst h1
        exact hqm.1) le_rfl)

omit [BitCodec Pt] [SampleableType Pt] in
private theorem noPtEqC_drReceiveAtomicC_s1 {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (.prod GhostStT (.prod (B 32) BV256)))
    (hinp : noPtEqE inpE = true) :
    noPtEqC (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' inpE) = true := by
  dsimp only [drReceiveAtomicC, wk1Comp, noPtEqC]
  rw [hinp, renComp_eq_renameM, noPtEqC_renameM, noPtEqC_liftCompEmpty]
  rfl

/-- `q`-free `wtSite` certificate for `hop2RecvC` (`0` `q`-term). -/
private theorem ok_hop2RecvC_wt
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll hctx.base.J_rs hctx.base.A)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (hrecv : Hop2RecvExprCerts hctx)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    (B_wire : ℕ) {q done k : ℕ} (hd : done < q) (hk : k < 16)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256)
    (hnoCh : noPtEqE challE = true) (hnoAux : noPtEqE auxE = true)
    (hnoG : noPtEqE gE = true) (hnoC : noPtEqE cE = true) (hnoRc : noPtEqE rcE = true)
    {Bch Baux Bg Bc Brc : ℕ}
    (hch : hctx.base.OK P (.ret challE) (fun _ _ => True) Bch)
    (haux : hctx.base.OK P (.ret auxE) (fun _ a => Hop2AuxCoreInv done a) Baux)
    (hg : hctx.base.OK P (.ret gE) (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) Bg)
    (hc : hctx.base.OK P (.ret cE) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) Bc)
    (hrc : hctx.base.OK P (.ret rcE) (fun _ _ => True) Brc) :
    (hop2LiftCtxWithWt hctx wt hwt).OK P (hop2RecvC M q k challE auxE gE cE rcE)
      (fun _ res => Hop2OutPost ℓ Pt done res.1 ∧ Hop2AuxMidInv done res.2)
      ((Bch + Baux + Bg + Bc + Brc) / 1024 +
        2 * B_wire + 9 * ℓ + 720000000) := by
  let hctx' := hop2LiftCtxWithWt hctx wt hwt
  have hepFit0 : Fits w (2 * done + 2) := lt_of_le_of_lt (by omega) h2qFit
  have hepFit1 : Fits w ((2 * done + 2) + 1) := lt_of_le_of_lt (by omega) h2qFit
  have hep144_0 : 2 * done + 2 ≤ 2 ^ 144 := by omega
  have hep144_1 : (2 * done + 2) + 1 ≤ 2 ^ 144 := by omega
  let Qres : (hop2RecvResTy ℓ Pt).denote → Prop :=
    fun res => Hop2OutPost ℓ Pt done res.1 ∧ Hop2AuxMidInv done res.2
  have hrealRecv : ∀ {Δ : List (Ty ASig)} {P0 : Env Δ → Prop}
      (g1 : Expr AOps Δ GhostStT) (c1 : Expr AOps Δ (B 32))
      (rc1 : Expr AOps Δ BV256) (aux1 : Expr AOps Δ (hop2AuxTy ℓ Pt)),
      noPtEqE g1 = true → noPtEqE c1 = true → noPtEqE rc1 = true → noPtEqE aux1 = true →
      hctx.base.OK P0 (.ret g1) (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) (2 ^ 20) →
      hctx.base.OK P0 (.ret c1) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) (2 ^ 20) →
      hctx.base.OK P0 (.ret rc1) (fun _ _ => True) (2 ^ 20) →
      hctx.base.OK P0 (.ret aux1) (fun _ a => Hop2AuxCoreInv done a) (2 ^ 20) →
      hctx'.OK P0
        (.bind (.ret (.pair aux1 .unit))
          (.bind
            (M.embedCoin
              (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt)
                (.pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1)))))
            (.caseOpt .v0
              (.ret (.pair .none (.fst .v1)))
              (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2))))))
        (fun _ r => Qres r)
        (B_wire + 8 * ℓ + 690000000) := by
    intro Δ P0 g1 c1 rc1 aux1 hng hnc hnrc hnaux hg1 hc1 hrc1 haux1
    have hfull : hctx.OK P0
        (.bind (.ret (.pair aux1 .unit))
          (.bind
            (M.embedCoin
              (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt)
                (.pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1)))))
            (.caseOpt .v0
              (.ret (.pair .none (.fst .v1)))
              (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2))))))
        (fun _ r => Qres r)
        (384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37 + 2 ^ 24) := by
      rw [hM.embedCoin_drReceiveAtomicC]
      have hpAux : hctx.OK P0 (.ret (.pair aux1 .unit))
          (fun _ v => Hop2AuxCoreInv done v.1) (2 ^ 20) :=
        hctx.of_noPtEqC (by dsimp only [noPtEqC, noPtEqE]; rw [hnaux]; rfl)
          ((hctx.base.ok_pairE aux1 .unit haux1 (ok_unit hctx.base)).conseq
            (fun _ h => h) (fun _ _ _ h => h.1) (by omega))
      refine ok_bind_sub hctx hpAux (by omega) ?_
      let tAU : Ty ASig := .prod (hop2AuxTy ℓ Pt) .unit
      let Pr1 : Env (tAU :: Δ) → Prop := fun ρ' => P0 (envTl ρ') ∧ Hop2AuxCoreInv done (envHd ρ').1
      have hg1' : hctx.base.OK Pr1 (.ret (renExpr Var.succ g1))
          (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) (2 ^ 20) :=
        ok_renExpr hctx.base Var.succ hg1 fun ρ' ⟨hp0, _⟩ hρ' => by
          rcases ρ' with _ | ⟨_, ρ0⟩
          exact ⟨ρ0, hp0, hρ'.2, (fun _ _ => rfl), fun _ h => h⟩
      have hc1' : hctx.base.OK Pr1 (.ret (renExpr Var.succ c1))
          (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) (2 ^ 20) :=
        ok_renExpr hctx.base Var.succ hc1 fun ρ' ⟨hp0, _⟩ hρ' => by
          rcases ρ' with _ | ⟨_, ρ0⟩
          exact ⟨ρ0, hp0, hρ'.2, (fun _ _ => rfl), fun _ h => h⟩
      have hrc1' : hctx.base.OK Pr1 (.ret (renExpr Var.succ rc1)) (fun _ _ => True) (2 ^ 20) :=
        ok_renExpr hctx.base Var.succ hrc1 fun ρ' ⟨hp0, _⟩ hρ' => by
          rcases ρ' with _ | ⟨_, ρ0⟩
          exact ⟨ρ0, hp0, hρ'.2, (fun _ _ => rfl), fun _ _ => trivial⟩
      let drInp : Expr AOps (tAU :: Δ) _ :=
        .pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1))
      have hnoInp : noPtEqE drInp = true := by
        dsimp only [drInp, noPtEqE]
        rw [renExpr_eq_renameM, noPtEqE_renameM, hng,
          renExpr_eq_renameM, noPtEqE_renameM, hnc,
          renExpr_eq_renameM, noPtEqE_renameM, hnrc]; rfl
      have hdrInp : hctx.base.OK Pr1 (.ret drInp)
          (fun _ x => GhostSnapTightW ℓ Pt (2 * done + 2) x.1 ∧
            (aEnc ℓ Pt (.bytes 32) x.2.1).length ≤ B_wire) (3 * 2 ^ 20) :=
        (hctx.base.ok_pairE _ _ hg1' (hctx.base.ok_pairE _ _ hc1' hrc1')).conseq
          (fun _ h => h) (fun _ _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩) (by omega)
      have hdrCall : hctx.OK Pr1
          (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp hctx.base.I₀) drInp)
          (fun _ out => ∀ g' tOut idxOut pt, out = some (g', (tOut, (idxOut, pt))) →
            GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) g' ∧ tOut ≤ 2 * (done + 1) + 2)
          (3 * 2 ^ 20 + 384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37) :=
        hctx.of_noPtEqC (noPtEqC_drReceiveAtomicC_s1 _ drInp hnoInp)
          ((hdr.ok_drReceive B_wire hepFit1 hep144_1 hWireFit drInp hdrInp).conseq
            (fun _ h => h)
            (fun _ out _ h g' tOut idxOut pt hs => by
              obtain ⟨hg', ht', _⟩ := h g' tOut idxOut pt hs
              exact ⟨hg'.mono (by omega), Nat.le_trans ht' (by show 2 * done + 2 + 1 ≤ 2 * (done + 1) + 2; omega)⟩)
            le_rfl)
      refine ok_bind_sub hctx hdrCall (by omega) ?_
      let tDrOut : Ty ASig := .opt (.prod GhostStT (.prod .nat (.prod .nat PlainT)))
      let Pr2 : Env (tDrOut :: tAU :: Δ) → Prop :=
        fun ρ'' => Pr1 (envTl ρ'') ∧
          (∀ g' tOut idxOut pt, envHd ρ'' = some (g', (tOut, (idxOut, pt))) →
            GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) g' ∧ tOut ≤ 2 * (done + 1) + 2)
      exact (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseOpt_any
        (P := Pr2)
        (Qe := fun _ o => ∀ g' tOut idxOut pt, o = some (g', (tOut, (idxOut, pt))) →
          GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) g' ∧ tOut ≤ 2 * (done + 1) + 2)
        (Q := fun _ r => Qres r)
        (Be := 0) (Bbody := 2 ^ 20)
        hctx .v0 (.ret (.pair .none (.fst .v1))) (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2)))
        (hctx.of_noPtEqC rfl ((ok_var hctx.base .zero).conseq (fun _ h => h)
          (fun ρ'' _ hp2 ho => by rcases ρ'' with _ | ⟨o0, _⟩; subst ho; exact hp2.2) le_rfl))
        (hctx.of_noPtEqC rfl ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ'' r ⟨⟨⟨_, haux0⟩, _⟩, _⟩ hr => by
            rcases ρ'' with _ | ⟨_, _ | ⟨au0, _⟩⟩
            rw [hr]; exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core haux0⟩) le_rfl))
        (hctx.of_noPtEqC rfl ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ''' r ⟨⟨⟨_, haux0⟩, _⟩, hquad⟩ hr => by
            rcases ρ''' with _ | ⟨⟨g', t', i', m'⟩, _ | ⟨_, _ | ⟨au0, _⟩⟩⟩
            rw [hr]
            refine ⟨(fun qd uOpt hs => ?_), hop2AuxMidInv_of_core haux0⟩
            dsimp only [Expr.eval, Expr.v0, Expr.v2, Env.get] at hs
            cases hs
            obtain ⟨hg', ht'⟩ := hquad g' t' i' m' rfl
            exact ⟨hg', ht', fun _ hu => nomatch hu⟩) le_rfl))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    exact (hctx_to_wt_div hctx hfin wt hwt hfull).conseq
      (fun _ h => h) (fun _ _ _ h => h)
      (by refine (Nat.div_le_of_le_mul ?_).trans le_rfl; omega)
  let t0 : Ty ASig :=
    .prod (hop2ChallTy ℓ Pt) (.prod (hop2AuxTy ℓ Pt) (.prod GhostStT (.prod (B 32) BV256)))
  have houter0 : hctx.OK P (.ret (.pair challE (.pair auxE (.pair gE (.pair cE rcE)))))
      (fun _ v =>
        Hop2AuxCoreInv done v.2.1 ∧
        GhostSnapTightW ℓ Pt (2 * done + 2) v.2.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) v.2.2.2.1).length ≤ B_wire)
      (Bch + Baux + Bg + Bc + Brc) := by
    have hno : noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀)
        (Expr.pair challE (.pair auxE (.pair gE (.pair cE rcE))))) = true := by
      dsimp only [noPtEqC, noPtEqE]; rw [hnoCh, hnoAux, hnoG, hnoC, hnoRc]; rfl
    exact hctx.of_noPtEqC hno
      ((hctx.base.ok_pairE _ _ hch
        (hctx.base.ok_pairE _ _ haux
          (hctx.base.ok_pairE _ _ hg (hctx.base.ok_pairE _ _ hc hrc)))).conseq
        (fun _ h => h) (fun _ _ _ ⟨_, ha0, hg0, hc0, _⟩ => ⟨ha0, hg0, hc0⟩) (by omega))
  have houter := hctx_to_wt_div hctx hfin wt hwt houter0
  unfold hop2RecvC
  refine ok_bind_sub hctx' houter (by omega) ?_
  let P1 : Env (t0 :: Γ) → Prop :=
    fun ρ1 => P (envTl ρ1) ∧
      Hop2AuxCoreInv done (envHd ρ1).2.1 ∧
      GhostSnapTightW ℓ Pt (2 * done + 2) (envHd ρ1).2.2.1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ1).2.2.2.1).length ≤ B_wire
  have hparse0 : hctx.OK P1
      (.ret (sPureOp .signalMsgParse (.fst (.snd (.snd (.snd .v0))))))
      (fun _ _ => True) (24 * B_wire + 256 * ℓ + 2 ^ 22) :=
    hctx.of_noPtEqC rfl
      ((ok_signalMsgParse (Qc := fun _ _ => True) hctx.base B_wire (lt_of_le_of_lt (by omega) hWireFit) _
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ1 c hp1 hc0 => by
            rcases ρ1 with _ | ⟨v0, _⟩; rw [hc0]; exact ⟨hp1.2.2.2, trivial⟩) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))
  have hparse : hctx'.OK P1
      (.ret (sPureOp .signalMsgParse (.fst (.snd (.snd (.snd .v0))))))
      (fun _ _ => True) (B_wire + ℓ + 8192) :=
    (hctx_to_wt_div hctx hfin wt hwt hparse0).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial)
      (by refine (Nat.div_le_of_le_mul ?_).trans le_rfl; omega)
  refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseOpt_any
    (P := P1) (Qe := fun _ _ => True) (Q := fun _ r => Qres r)
    (Bbody := B_wire + 8 * ℓ + 715000000)
    hctx' _ (.ret (.pair .none (.fst (.snd .v0)))) _ hparse
    ((hctx_ret_pure_wt_zero hctx wt hwt
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ1 r ⟨hp1, _⟩ hr => by
          rcases ρ1 with _ | ⟨v0, _⟩; rw [hr]
          exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core hp1.2.1⟩) le_rfl)
      rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let P2 : Env (signalParsedT :: t0 :: Γ) → Prop := fun ρ2 => P1 (envTl ρ2) ∧ True
  have hpartyB : hctx.base.OK P2
      (.ret (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v1))))))
      (fun _ _ => True) (2 ^ 33 + 2 ^ 20) :=
    (ok_fstE hctx.base _
      (ok_ghostStateSplit_tight hctx.base hepFit0 hep144_0 (.fst (.snd (.snd .v1)))
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ2 g ⟨hp1, _⟩ hg0 => by
            rcases ρ2 with _ | ⟨_, _ | ⟨v0, _⟩⟩; rw [hg0]; exact hp1.2.2.1) le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hidxScrut : hctx'.OK P2
      (.ret (pGet (auxIdx (.fst (.snd .v1)))
        (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v1)))))))
      (fun _ o => ∀ j, o = some j → j ≤ 2 * done + 1) 0 :=
    hctx_ret_pure_wt_zero hctx wt hwt
      (ok_pGet_sm_s1 hctx.base (Qm := fun _ o => ∀ j, o = some j → j ≤ 2 * done + 1)
        (auxIdx (.fst (.snd .v1))) _
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ2 xy ⟨hp1, _⟩ hxy => by
            rcases ρ2 with _ | ⟨_, _ | ⟨v0, _⟩⟩
            rw [hxy]; exact ⟨hp1.2.1.2.2.1, hp1.2.1.2.2.2⟩) le_rfl)
        hpartyB)
      rfl rfl
  refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseOpt_any
    (P := P2) (Qe := fun _ o => ∀ j, o = some j → j ≤ 2 * done + 1) (Q := fun _ r => Qres r)
    (Be := 0) (Bbody := B_wire + 8 * ℓ + 714000000)
    hctx' _ _ _ hidxScrut ?idxNone ?idxSome).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case idxNone =>
    exact (hrealRecv (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
      (.snd (.snd (.snd (.snd .v1)))) (.fst (.snd .v1)) rfl rfl rfl rfl
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 g ⟨⟨hp1, _⟩, _⟩ hg0 => by
          rcases ρ2 with _ | ⟨_, _ | ⟨v0, _⟩⟩; rw [hg0]; exact hp1.2.2.1) le_rfl)
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 c ⟨⟨hp1, _⟩, _⟩ hc0 => by
          rcases ρ2 with _ | ⟨_, _ | ⟨v0, _⟩⟩; rw [hc0]; exact hp1.2.2.2) le_rfl)
      (ok_trivial20 hctx.base _ rfl rfl)
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 a ⟨⟨hp1, _⟩, _⟩ ha0 => by
          rcases ρ2 with _ | ⟨_, _ | ⟨v0, _⟩⟩; rw [ha0]; exact hp1.2.1) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case idxSome =>
    let P3 : Env (.nat :: signalParsedT :: t0 :: Γ) → Prop :=
      fun ρ3 => P2 (envTl ρ3) ∧ (∀ j, some (envHd ρ3) = some j → j ≤ 2 * done + 1)
    let needsDh2 : Expr AOps (.nat :: signalParsedT :: t0 :: Γ) .bool :=
      .letE (.pair (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1))))
        (wk1Expr
          (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
    have hneedsDh0 : hctx.OK P3 (.ret needsDh2) (fun _ _ => True) (2 ^ 29 + 2 ^ 21) := by
      have hg2 : hctx.base.OK P3 (.ret (.fst (.snd (.snd .v2))))
          (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) (2 ^ 20) :=
        (ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ3 g ⟨⟨hp1, _⟩, _⟩ hg0 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩
            rw [hg0]; exact hp1.2.2.1) le_rfl
      have hparg : hctx.base.OK P3
          (.ret (.pair (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1)))))
          (fun _ x => GhostSnapTightW ℓ Pt (2 * done + 2) x.1) (2 ^ 20 + 2 ^ 20) :=
        (hctx.base.ok_pairE _ _ hg2 (ok_trivial20 hctx.base _ rfl rfl)).conseq
          (fun _ h => h) (fun _ _ _ h => h.1) le_rfl
      have hb : hctx.base.OK P3 (.ret needsDh2) (fun _ _ => True) ((2 ^ 20 + 2 ^ 20) + 2 ^ 29) :=
        hctx.base.ok_letE
          (.pair (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1)))) _
          hparg
          (ok_wk1Expr hctx.base (P := fun x : (GhostStT.prod PK).denote =>
              GhostSnapTightW ℓ Pt (2 * done + 2) x.1)
            (Q := fun _ _ => True) _
            (hrecv.ok_needsDHE2EE hepFit0 hep144_0
              (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0.1))
            (fun _ h => h.2) (fun _ _ _ _ => trivial))
      have hnoN : noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) needsDh2) = true := by
        dsimp only [needsDh2, noPtEqC, noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl
      exact hctx.of_noPtEqC hnoN
        (hb.conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))
    have hneedsDh : hctx'.OK P3 (.ret needsDh2) (fun _ _ => True) (2 ^ 20) :=
      (hctx_to_wt_div hctx hfin wt hwt hneedsDh0).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
    have hpartyB2 : ∀ {P0 : Env (.nat :: signalParsedT :: t0 :: Γ) → Prop}
        (h0 : ∀ ρ3, P0 ρ3 → GhostSnapTightW ℓ Pt (2 * done + 2) (envHd (envTl (envTl ρ3))).2.2.1),
        hctx.base.OK P0
          (.ret (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v2))))))
          (fun _ _ => True) (2 ^ 33 + 2 ^ 20) := fun {P0} h0 =>
      (ok_fstE hctx.base _
        (ok_ghostStateSplit_tight hctx.base hepFit0 hep144_0 (.fst (.snd (.snd .v2)))
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ3 g hp0 hg0 => by
              have hg' := h0 ρ3 hp0
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩
              rw [hg0]; exact hg') le_rfl))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_ite_any
      (P := P3) (Q := fun _ r => Qres r)
      (Bbody := B_wire + 8 * ℓ + 712000000)
      hctx' _ _ _ hneedsDh ?dhThen ?dhElse).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case dhThen =>
      let P4 : Env (.nat :: signalParsedT :: t0 :: Γ) → Prop := fun ρ3 => P3 ρ3 ∧ True
      have hcoins : hctx.base.OK P4
          (.ret (pGet (auxCoins (.fst (.snd .v2)))
            (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v2)))))))
          (fun _ _ => True) (2 ^ 33 + 2 ^ 22) :=
        (ok_pGet_sm_s1 (Qm := fun _ _ => True) hctx.base (auxCoins (.fst (.snd .v2))) _
          ((ok_trivial20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun _ _ _ _ => ⟨trivial, trivial⟩) le_rfl)
          (hpartyB2 fun ρ3 ⟨⟨⟨hp1, _⟩, _⟩, _⟩ => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; exact hp1.2.2.1)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
      exact (ok_hop2DHC_wt hctx hfin hM hdr hrecv wt hwt B_wire hd hk h2qFit h2q144 hWireFit
        (.fst .v2) (.fst (.snd .v2)) .v0 _
        (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1)))
        (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2))))
        rfl rfl rfl rfl rfl rfl rfl rfl
        (ok_trivial20 hctx.base _ rfl rfl)
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ3 a ⟨⟨⟨hp1, _⟩, _⟩, _⟩ ha0 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; rw [ha0]; exact hp1.2.1) le_rfl)
        ((ok_var hctx.base .zero).conseq (fun _ h => h)
          (fun ρ3 t ⟨⟨_, ht0⟩, _⟩ ht_eq => by
            rcases ρ3 with _ | ⟨_, _⟩; exact ht0 t (congrArg some ht_eq.symm)) le_rfl)
        hcoins
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ3 g ⟨⟨⟨hp1, _⟩, _⟩, _⟩ hg0 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; rw [hg0]; exact hp1.2.2.1) le_rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ3 c ⟨⟨⟨hp1, _⟩, _⟩, _⟩ hc0 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; rw [hc0]; exact hp1.2.2.2) le_rfl)
        (ok_trivial20 hctx.base _ rfl rfl)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case dhElse =>
      exact (hrealRecv (.fst (.snd (.snd .v2))) (.fst (.snd (.snd (.snd .v2))))
        (.snd (.snd (.snd (.snd .v2)))) (.fst (.snd .v2)) rfl rfl rfl rfl
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ3 g ⟨⟨⟨hp1, _⟩, _⟩, _⟩ hg0 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; rw [hg0]; exact hp1.2.2.1) le_rfl)
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ3 c ⟨⟨⟨hp1, _⟩, _⟩, _⟩ hc0 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; rw [hc0]; exact hp1.2.2.2) le_rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ3 a ⟨⟨⟨hp1, _⟩, _⟩, _⟩ ha0 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; rw [ha0]; exact hp1.2.1) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `q`-free `wtSite` certificate for lifted `ijPreE2EE q 3` (`≤ B_wire + 8192`). -/
private theorem ok_ijPreE2EE_wt
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll ctx.J_rs ctx.A)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    (B_wire : ℕ) {q done : ℕ} (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    (hWireFit : Fits w (256 * B_wire + 512 * ℓ + 2 ^ 24))
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2GsCoreInv ℓ Pt done (envHd ρ).1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire) :
    (spkLiftCtxWithWt ctx wt hwt).OK P
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q 3)))
      (fun _ out =>
        (∀ x, out = .inl x → x.1.1 = none ∧ x.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) x.2) ∧
        (∀ g, out = .inr g → GhostSnapTightW ℓ Pt (2 * done + 2) g))
      (B_wire + 8192) := by
  have hfull := ok_ijPreE2EE ctx B_wire hd h2qFit hWireFit hP
  let t0 : Ty (e2eSig ℓ) := .prod (e2eGsTy ℓ) (.prod .bool (.base (.bytes 32)))
  have hc0 : ctx.OK P
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := [t0]) (.snd (.snd .v0))))
      (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) (2 ^ 20) :=
    (ok_eval20 (P := P) ctx _ rfl rfl).conseq (fun _ h => h)
      (fun ρ c hp hc_eq => by
        have hcB := (hP ρ hp).2
        rcases ρ with _ | ⟨⟨_, _, c_v⟩, _⟩; rw [hc_eq]; exact hcB) le_rfl
  have hadm0 : ctx.OK P
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := [t0])
        (.not (ratchetKeyAdmissibleE (.snd (.snd .v0))))))
      (fun _ _ => True) (97 * B_wire + 2 ^ 23) :=
    (ok_notE ctx _ (ok_checkRatchetKeyOnCurve ctx B_wire _ hc0)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hadm' := ctx_to_wt_div ctx hfin wt hwt hadm0
  refine ctx_merge_ok_dyn ctx wt hwt hfull ?_
  intro ρ hp hρ
  dsimp only [ijPreE2EE, orE]
  change dynX ctx.A (wtSite wt) (ctx.liftReE (liftExpr (Γ := [t0]) _)) ρ ≤ B_wire + 8192
  rw [liftExpr_ite]
  refine le_trans (dynX_liftReE_ite_of_qFree_branches ctx wt _ _ _ ?_ ?_ ρ) ?_
  · exact ctx.qFree_of_pure _ (noPtEqE_liftExpr _) rfl
  · exact ctx.qFree_of_pure _ (noPtEqE_liftExpr _) rfl
  rw [liftExpr_ite]
  refine le_trans (dynX_liftReE_ite_of_qFree_cond_then ctx wt _ _ _ ?_ ?_ ρ) ?_
  · exact ctx.qFree_of_pure _ (noPtEqE_liftExpr _) rfl
  · exact rfl
  rw [liftExpr_ite]
  refine le_trans (dynX_liftReE_ite_of_qFree_cond_then ctx wt _ _ _ ?_ ?_ ρ) ?_
  · exact ctx.qFree_of_pure _ (noPtEqE_liftExpr _) rfl
  · exact rfl
  rw [liftExpr_ite]
  refine le_trans (dynX_liftReE_ite_of_qFree_cond_then ctx wt _ _ _ ?_ ?_ ρ) ?_
  · exact ctx.qFree_of_pure _ (noPtEqE_liftExpr _) rfl
  · exact rfl
  have h5 : dynX ctx.A (wtSite wt)
      (ctx.liftReE (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := [t0])
        (.not (ratchetKeyAdmissibleE (.snd (.snd .v0)))))) ρ ≤ (97 * B_wire + 2 ^ 23) / 1024 :=
    hadm'.dyn ρ hp hρ
  have hdiv : (97 * B_wire + 2 ^ 23) / 1024 ≤ B_wire + 8192 := by
    refine Nat.div_le_of_le_mul ?_; omega
  exact h5.trans hdiv

omit [BitCodec Pt] [SampleableType Pt] in
private theorem spkPureOnlyE_wk1_liftExpr_of_isOpFreeE
    {a : Ty (e2eSig ℓ)} {b : Ty (e2eSig ℓ)} {Γ : List (Ty ASig)}
    (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [a] b)
    (hop : isOpFreeE e = true) :
    spkPureOnlyE
      (wk1Expr (Γ := Γ)
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) e)) = true := by
  rw [wk1Expr_eq_renameM, spkPureOnlyE_renameM]
  exact spkPureOnlyE_liftExpr_of_isOpFreeE e hop

/-- `q`-free `wtSite` certificate for `hop2DlArmC` (`≤ 3 * B_wire + 10 * ℓ + 735000000`). -/
private theorem ok_hop2DlArmC_wt
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll hctx.base.J_rs hctx.base.A)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (hrecv : Hop2RecvExprCerts hctx)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    (B_wire : ℕ) {q done k : ℕ} (hd : done < q) (hk : k < 16)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24))
    {P : Env [.prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2GsCoreInv ℓ Pt done (envHd ρ).1.2.1 ∧
      Hop2AuxCoreInv done (envHd ρ).1.2.2.1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire) :
    (hop2LiftCtxWithWt hctx wt hwt).OK P (hop2DlArmC C K Dh encPt encT decT lam M q k)
      (fun _ out =>
        out.1.1 = none ∧
        out.1.2.2 = none ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2.2.1 ∧
        Hop2AuxCoreInv (done + 1) out.2.2.2.1)
      (3 * B_wire + 10 * ℓ + 735000000) := by
  let hctx' := hop2LiftCtxWithWt hctx wt hwt
  have hepFit0 : Fits w (2 * done + 2) := lt_of_le_of_lt (by omega) h2qFit
  have hep144_0 : 2 * done + 2 ≤ 2 ^ 144 := by omega
  let t0 : Ty ASig := .prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))
  let Qdl : (Ty.prod (smRT GhostStT) (hop2FullStTy ℓ Pt)).denote → Prop :=
    fun out =>
      out.1.1 = none ∧ out.1.2.2 = none ∧
      Hop2GsCoreInv ℓ Pt (done + 1) out.2.2.1 ∧
      Hop2AuxCoreInv (done + 1) out.2.2.2.1
  have hbPre : hctx.base.OK P
      (.ret (.letE (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0))
        (wk1Expr
          (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))))
      (fun _ out =>
        (∀ x, out = .inl x → x.1.1 = none ∧ x.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) x.2) ∧
        (∀ y, out = .inr y → GhostSnapTightW ℓ Pt (2 * done + 2) y.1 ∧ (y.2.2.1 : ℕ) ≤ 2 * done + 2))
      (2 ^ 20 + (q * (1600 * ℓ + 2 ^ 25) + 2 ^ 31)) :=
    ok_letE_wk1_s1 hctx.base
      (fun x : ((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).denote =>
        Hop2GsCoreInv ℓ Pt done x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ B_wire)
      (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0))
      (ok_dlPreE2EE (done := done) hctx.base B_wire h2qFit (lt_of_le_of_lt (by omega) hWireFit)
        (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ x hp hx => by
          obtain ⟨hgs, _, hc⟩ := hP ρ hp
          rcases ρ with _ | ⟨v0, _⟩; rw [hx]; exact ⟨hgs, hc⟩) le_rfl)
  have hpre : hctx'.OK P
      (.ret (.letE (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0))
        (wk1Expr
          (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))))
      (fun _ out =>
        (∀ x, out = .inl x → x.1.1 = none ∧ x.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) x.2) ∧
        (∀ y, out = .inr y → GhostSnapTightW ℓ Pt (2 * done + 2) y.1 ∧ (y.2.2.1 : ℕ) ≤ 2 * done + 2)) 0 :=
    hctx_ret_pure_wt_zero hctx wt hwt hbPre
      (by dsimp only [noPtEqE, stGs]; rw [noPtEqE_wk1_liftExpr]; rfl)
      (by dsimp only [spkPureOnlyE, stGs]; rw [wk1Expr_eq_renameM, spkPureOnlyE_renameM]; rfl)
  unfold hop2DlArmC
  refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseSum_any
    (P := P) (Q := fun _ out => Qdl out)
    (Bbody := 3 * B_wire + 10 * ℓ + 735000000)
    hctx' _ _ _ hpre ?dlInl ?dlInr).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case dlInl =>
    exact (hctx_ret_pure_wt_zero hctx wt hwt
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ1 out ⟨hp, hinl, _⟩ hout => by
          have haux0 := (hP (envTl ρ1) hp).2.1
          rcases ρ1 with _ | ⟨x0, _ | ⟨v0, _⟩⟩
          obtain ⟨h1, h2, hgs'⟩ := hinl x0 rfl
          rw [hout]
          exact ⟨h1, h2, hgs', hop2AuxCoreInv_mono (Nat.le_succ done) haux0⟩) le_rfl)
      rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case dlInr =>
    let tInr : Ty ASig := .prod GhostStT (liftTy (Pt := Pt) posTy)
    let P1 : Env (tInr :: [t0]) → Prop :=
      fun ρ1 => P (envTl ρ1) ∧
        GhostSnapTightW ℓ Pt (2 * done + 2) (envHd ρ1).1 ∧
        ((envHd ρ1).2.2.1 : ℕ) ≤ 2 * done + 2
    rw [hM.embedCoin_eq]
    refine ok_bind_sub_P hctx' (P := P1)
      (fun ρ1 ⟨hp, _, hinr⟩ => ⟨hp, hinr (envHd ρ1) rfl⟩)
      (ok_draw256_embed hctx') (by omega) ?_
    let P2 : Env (BV256 :: tInr :: [t0]) → Prop := fun ρ2 => P1 (envTl ρ2) ∧ True
    have hrec := ok_hop2RecvC_wt (P := P2) hctx hfin hM hdr hrecv wt hwt B_wire hd hk h2qFit
      h2q144 hWireFit
      (stChall C K Dh encPt encT decT lam (.fst .v2))
      (stAux C K Dh encPt encT decT lam (.fst .v2))
      (.fst .v1) (.snd (.snd .v2)) .v0 rfl rfl rfl rfl rfl
      (ok_trivial20 hctx.base _ rfl rfl)
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 a ⟨⟨hp, _⟩, _⟩ ha => by
          have ha0 := (hP (envTl (envTl ρ2)) hp).2.1
          rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; rw [ha]; exact ha0) le_rfl)
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 g ⟨⟨_, hg0, _⟩, _⟩ hg_eq => by
          rcases ρ2 with _ | ⟨_, _ | ⟨y0, _⟩⟩; rw [hg_eq]; exact hg0) le_rfl)
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 c ⟨⟨hp, _⟩, _⟩ hc_eq => by
          have hc0 := (hP (envTl (envTl ρ2)) hp).2.2
          rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; rw [hc_eq]; exact hc0) le_rfl)
      (ok_trivial20 hctx.base _ rfl rfl)
    refine ok_bind_sub hctx' hrec (by omega) ?_
    let P3 : Env (hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) → Prop :=
      fun ρ3 => P2 (envTl ρ3) ∧ Hop2OutPost ℓ Pt done (envHd ρ3).1 ∧ Hop2AuxMidInv done (envHd ρ3).2
    have hpureDlPost : isOpFreeE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT)
        (encT := encT) q) = true := by
      simp only [dlPostE2EE, e2eChallContainsE, e2eGsChall, CryptoGames.SM.posEq,
        CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, boolEq,
        smRRecvE, recvResultRejE, recvResultAccE, isOpFreeE, Expr.v0, Expr.v1]
      rfl
    refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseOpt_any
      (P := P3) (Qe := fun _ o => Hop2OutPost ℓ Pt done o) (Q := fun _ out => Qdl out)
      (Be := 0) (Bbody := B_wire + ℓ + 10000000)
      hctx' (.fst .v0) _ _
      (hctx_ret_pure_wt_zero hctx wt hwt
        ((ok_fstE hctx.base (.var .zero) (ok_var hctx.base .zero)).conseq
          (fun _ h => h)
          (fun ρ3 _ hp3 ⟨p, h1, hp0⟩ => by
            rcases ρ3 with _ | ⟨r0, _⟩
            dsimp [envHd, Env.get] at hp0 ⊢; subst hp0; subst h1; exact hp3.2.1) le_rfl)
        rfl rfl)
      ?postNoneBr ?postSomeBr).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case postNoneBr =>
      let P4n : Env (hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) → Prop :=
        fun ρ3 => P3 ρ3 ∧ Hop2OutPost ℓ Pt done none
      let postNone : Expr AOps (hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) _ :=
        .letE
          (.pair (.pair (stGs C K Dh encPt encT decT lam (.fst .v3)) (.snd .v3))
            (.pair (.snd .v2) .none))
          (wk1Expr
            (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      have hpN : hctx.base.OK P4n (.ret postNone)
          (fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2)
          (q * 2 ^ 29 + 2 ^ 32 + 2 ^ 20) :=
        (ok_letE_wk1_s1 hctx.base
          (fun x : (((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).prod
              ((liftTy (Pt := Pt) posTy).prod (liftTy (Pt := Pt) (drRecvOutT ℓ)))).denote =>
            Hop2GsCoreInv ℓ Pt done x.1.1 ∧
            (x.2.1.2.1 : ℕ) ≤ 2 * (done + 1) + 2 ∧
            (∀ qd, x.2.2 = some qd → GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1))
          _
          (ok_dlPostE2EE (done := done) hctx.base h2qFit
            (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ3 x ⟨⟨⟨⟨hp, _, hpos⟩, _⟩, _⟩, _⟩ hx => by
              have hgs0 := (hP (envTl (envTl (envTl ρ3))) hp).1
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨y0, _ | ⟨v0, _⟩⟩⟩⟩
              rw [hx]
              exact ⟨hgs0, Nat.le_trans hpos
                (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ done)) 2),
                fun _ hs => nomatch hs⟩) le_rfl)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hauxN : hctx.base.OK P4n (.ret (.snd .v0))
          (fun _ a => Hop2AuxCoreInv (done + 1) a) (2 ^ 20) :=
        (ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ3 a ⟨⟨_, _, hmid⟩, _⟩ ha => by
            rcases ρ3 with _ | ⟨r0, _⟩; rw [ha]
            exact hop2AuxCoreInv_succ_of_mid hmid) le_rfl
      have hretN : hctx.base.OK P4n
          (.ret (.pair (.fst postNone)
            (stMk C K Dh encPt encT decT lam
              (stS C K Dh encPt encT decT lam (.fst .v3))
              (.snd postNone) (.snd .v0)
              (stChall C K Dh encPt encT decT lam (.fst .v3)))))
          (fun _ out => Qdl out) (q * 2 ^ 30 + 2 ^ 34) :=
        (hctx.base.ok_pairE (.fst postNone) _
          (ok_fstE hctx.base postNone hpN)
          (hctx.base.ok_pairE _ _ (ok_trivial20 hctx.base _ rfl rfl)
            (hctx.base.ok_pairE _ _ (ok_sndE hctx.base postNone hpN)
              (hctx.base.ok_pairE (.snd .v0) _ hauxN
                (ok_trivial20 hctx.base _ rfl rfl))))).conseq
          (fun _ h => h)
          (fun _ _ _ ⟨⟨_, h1, hs1, hs2, _⟩, _, ⟨_, h2, _, _, hgs'⟩, haux', _⟩ =>
            ⟨by rw [h1]; exact hs1, by rw [h1]; exact hs2, by rw [h2]; exact hgs', haux'⟩)
          (by omega)
      exact (hctx_ret_pure_wt_zero hctx wt hwt hretN
        (by dsimp only [postNone, stMk, stS, stGs, stChall, noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl)
        (by
          dsimp only [postNone, stMk, stS, stGs, stChall, spkPureOnlyE]
          rw [spkPureOnlyE_wk1_liftExpr_of_isOpFreeE _ hpureDlPost]; rfl)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case postSomeBr =>
      let tQuadU : Ty ASig :=
        .prod (.prod GhostStT (.prod .nat (.prod .nat PlainT))) (.opt (hop2UpdTy ℓ Pt))
      let P4s : Env (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) → Prop :=
        fun ρ4 => P3 (envTl ρ4) ∧ Hop2OutPost ℓ Pt done (some (envHd ρ4))
      let postSome : Expr AOps (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) _ :=
        .letE
          (.pair (.pair (stGs C K Dh encPt encT decT lam (.fst .v4)) (.snd .v4))
            (.pair (.snd .v3) (.some (.fst .v0))))
          (wk1Expr
            (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      have hpS0 : hctx.base.OK P4s (.ret postSome)
          (fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2)
          (q * 2 ^ 29 + 2 ^ 32 + 2 ^ 20) :=
        (ok_letE_wk1_s1 hctx.base
          (fun x : (((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).prod
              ((liftTy (Pt := Pt) posTy).prod (liftTy (Pt := Pt) (drRecvOutT ℓ)))).denote =>
            Hop2GsCoreInv ℓ Pt done x.1.1 ∧
            (x.2.1.2.1 : ℕ) ≤ 2 * (done + 1) + 2 ∧
            (∀ qd, x.2.2 = some qd → GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1))
          _
          (ok_dlPostE2EE (done := done) hctx.base h2qFit
            (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ4 x ⟨⟨⟨⟨hp, _, hpos⟩, _⟩, _⟩, hout⟩ hx => by
              have hgs0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1
              rcases ρ4 with _ | ⟨⟨qd0, u0⟩, _ | ⟨_, _ | ⟨_, _ | ⟨y0, _ | ⟨v0, _⟩⟩⟩⟩⟩
              obtain ⟨hg', _, _⟩ := hout qd0 u0 rfl
              rw [hx]
              refine ⟨hgs0, Nat.le_trans hpos
                (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ done)) 2), fun qd hs => ?_⟩
              dsimp only [Expr.eval, Expr.v0, Env.get] at hs
              cases hs; exact hg') le_rfl)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hpS : hctx'.base.OK P4s (.ret postSome)
          (fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2) 0 :=
        ctx_ret_pure_wt_zero hctx.base wt hwt hpS0
          (by dsimp only [postSome, stGs, noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl)
          (by dsimp only [postSome, stGs, spkPureOnlyE]; rw [spkPureOnlyE_wk1_liftExpr_of_isOpFreeE _ hpureDlPost]; rfl)
      let badAtB : Expr AOps (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) .bool :=
        .letE
          (.pair (stS C K Dh encPt encT decT lam (.fst .v4))
            (.pair (.fst .v3) (.snd (.snd .v4))))
          (wk1Expr
            (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
      have hbad0 : hctx.base.OK P4s (.ret badAtB) (fun _ _ => True)
          (32 * B_wire + 256 * ℓ + 2 ^ 30 + 2 ^ 20) :=
        (ok_letE_wk1_s1 hctx.base
          (fun x : (BV256.prod (GhostStT.prod (B 32))).denote =>
            GhostSnapWFW (2 * done + 2) x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ B_wire)
          _
          (hrecv.ok_hop2BadAtE2EE hepFit0 hep144_0 B_wire (lt_of_le_of_lt (by omega) hWireFit)
            (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ4 x ⟨⟨⟨⟨hp, hg0, _⟩, _⟩, _⟩, _⟩ hx => by
              have hc0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).2.2
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨y0, _ | ⟨v0, _⟩⟩⟩⟩⟩
              rw [hx]; exact ⟨hg0.1, hc0⟩) le_rfl)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (by linarith)
      have hcomm0 := ok_hop2CommitE_mid (P := P4s) hctx.base hd h2qFit
        (.snd .v1) (.fst (.snd .v4)) (.snd .v0)
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ4 a ⟨⟨_, _, hmid⟩, _⟩ ha => by
            rcases ρ4 with _ | ⟨_, _ | ⟨r0, _⟩⟩; rw [ha]; exact hmid) le_rfl)
        (ok_trivial20 hctx.base _ rfl rfl)
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ4 opt ⟨_, hout⟩ hopt => by
            rcases ρ4 with _ | ⟨⟨qd0, u0⟩, _⟩
            rw [hopt]; exact (hout qd0 u0 rfl).2.2) le_rfl)
      have haux0 := ok_auxSetBad_inv hctx.base
        (Qaux := Hop2AuxCoreInv (done + 1))
        (fun a _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
        _ _ hcomm0
        (ok_orE_sm hctx.base (auxBad (.snd .v1)) badAtB
          (ok_trivial20 hctx.base _ rfl rfl) hbad0)
      have haux' : hctx'.base.OK P4s _ (fun _ a => Hop2AuxCoreInv (done + 1) a)
          (B_wire + ℓ + 2000000) :=
        (ctx_to_wt_div hctx.base hfin wt hwt haux0).conseq
          (fun _ h => h) (fun _ _ _ h => h)
          (by refine Nat.div_le_of_le_mul ?_; omega)
      exact hctx'.of_noPtEqC
        (by
          show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true
          dsimp only [postSome, badAtB, auxSetBad, hop2CommitE, auxMk, auxLazy, auxMade, auxIdx,
            auxCoins, auxBad, pSetLocal, orE, stMk, stS, stGs, stChall, noPtEqC, noPtEqE]
          rw [noPtEqE_wk1_liftExpr, noPtEqE_wk1_liftExpr]; rfl)
        ((hctx'.base.ok_pairE (.fst postSome) _
          (ok_fstE hctx'.base postSome hpS)
          (hctx'.base.ok_pairE _ _
            (ctx_ret_pure_wt_zero hctx.base wt hwt (ok_trivial20 hctx.base _ rfl rfl) rfl rfl)
            (hctx'.base.ok_pairE _ _ (ok_sndE hctx'.base postSome hpS)
              (hctx'.base.ok_pairE _ _ haux'
                (ctx_ret_pure_wt_zero hctx.base wt hwt
                  (ok_trivial20 hctx.base _ rfl rfl) rfl rfl))))).conseq
          (fun _ h => h)
          (fun _ _ _ ⟨⟨_, h1, hs1, hs2, _⟩, _, ⟨_, h2, _, _, hgs'⟩, haux1, _⟩ =>
            ⟨by rw [h1]; exact hs1, by rw [h1]; exact hs2, by rw [h2]; exact hgs', haux1⟩)
          (by omega))

/-- `q`-free `wtSite` certificate for `hop2IjArmC` (`≤ 4 * B_wire + 10 * ℓ + 736000000`). -/
private theorem ok_hop2IjArmC_wt
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll hctx.base.J_rs hctx.base.A)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (hrecv : Hop2RecvExprCerts hctx)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    (B_wire : ℕ) {q qep done k : ℕ} (hd : done < q) (hk : k < 16)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24))
    (hqep1Fit : Fits w (qep + 1))
    {P : Env [.prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2GsCoreInv ℓ Pt done (envHd ρ).1.2.1 ∧
      Hop2AuxCoreInv done (envHd ρ).1.2.2.1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire) :
    (hop2LiftCtxWithWt hctx wt hwt).OK P (hop2IjArmC C K Dh encPt encT decT lam M q qep k)
      (fun _ out =>
        out.1.1 = none ∧
        out.1.2.2 = none ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2.2.1 ∧
        Hop2AuxCoreInv (done + 1) out.2.2.2.1)
      (4 * B_wire + 10 * ℓ + 736000000) := by
  let hctx' := hop2LiftCtxWithWt hctx wt hwt
  have hepFit0 : Fits w (2 * done + 2) := lt_of_le_of_lt (by omega) h2qFit
  have hep144_0 : 2 * done + 2 ≤ 2 ^ 144 := by omega
  let t0 : Ty ASig := .prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))
  let Qij : (Ty.prod (smRT GhostStT) (hop2FullStTy ℓ Pt)).denote → Prop :=
    fun out =>
      out.1.1 = none ∧ out.1.2.2 = none ∧
      Hop2GsCoreInv ℓ Pt (done + 1) out.2.2.1 ∧
      Hop2AuxCoreInv (done + 1) out.2.2.2.1
  have hargPre : hctx'.base.OK P
      (.ret (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0)))
      (fun _ x => Hop2GsCoreInv ℓ Pt done x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ B_wire) 0 :=
    ctx_ret_pure_wt_zero hctx.base wt hwt
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ x hp hx => by
          obtain ⟨hgs, _, hc⟩ := hP ρ hp
          rcases ρ with _ | ⟨v0, _⟩; rw [hx]; exact ⟨hgs, hc⟩) le_rfl)
      rfl rfl
  have hbPre := ok_letE_wk1_s1 hctx'.base
    (fun x : ((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).denote =>
      Hop2GsCoreInv ℓ Pt done x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ B_wire)
    (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0))
    (ok_ijPreE2EE_wt hctx.base hfin wt hwt B_wire hd h2qFit (lt_of_le_of_lt (by omega) hWireFit)
      (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
    hargPre
  have hpre : hctx'.OK P
      (.ret (.letE (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0))
        (wk1Expr
          (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))))))
      (fun _ out =>
        (∀ x, out = .inl x → x.1.1 = none ∧ x.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) x.2) ∧
        (∀ g, out = .inr g → GhostSnapTightW ℓ Pt (2 * done + 2) g))
      (B_wire + 8192) :=
    hctx'.of_noPtEqC
      (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
        dsimp only [noPtEqC, noPtEqE, stGs]; rw [noPtEqE_wk1_liftExpr]; rfl)
      (hbPre.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
  unfold hop2IjArmC
  refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseSum_any
    (P := P) (Q := fun _ out => Qij out)
    (Bbody := 3 * B_wire + 10 * ℓ + 735000000)
    hctx' _ _ _ hpre ?ijInl ?ijInr).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case ijInl =>
    exact (hctx_ret_pure_wt_zero hctx wt hwt
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ1 out ⟨hp, hinl, _⟩ hout => by
          have haux0 := (hP (envTl ρ1) hp).2.1
          rcases ρ1 with _ | ⟨x0, _ | ⟨v0, _⟩⟩
          obtain ⟨h1, h2, hgs'⟩ := hinl x0 rfl
          rw [hout]
          exact ⟨h1, h2, hgs', hop2AuxCoreInv_mono (Nat.le_succ done) haux0⟩) le_rfl)
      rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case ijInr =>
    let P1 : Env (GhostStT :: [t0]) → Prop :=
      fun ρ1 => P (envTl ρ1) ∧ GhostSnapTightW ℓ Pt (2 * done + 2) (envHd ρ1)
    rw [hM.embedCoin_eq]
    refine ok_bind_sub_P hctx' (P := P1)
      (fun ρ1 ⟨hp, _, hinr⟩ => ⟨hp, hinr (envHd ρ1) rfl⟩)
      (ok_draw256_embed hctx') (by omega) ?_
    let P2 : Env (BV256 :: GhostStT :: [t0]) → Prop := fun ρ2 => P1 (envTl ρ2) ∧ True
    have hrec := ok_hop2RecvC_wt (P := P2) hctx hfin hM hdr hrecv wt hwt B_wire hd hk h2qFit
      h2q144 hWireFit
      (stChall C K Dh encPt encT decT lam (.fst .v2))
      (stAux C K Dh encPt encT decT lam (.fst .v2))
      .v1 (.snd (.snd .v2)) .v0 rfl rfl rfl rfl rfl
      (ok_trivial20 hctx.base _ rfl rfl)
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 a ⟨⟨hp, _⟩, _⟩ ha => by
          have ha0 := (hP (envTl (envTl ρ2)) hp).2.1
          rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; rw [ha]; exact ha0) le_rfl)
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 g ⟨⟨_, hg0⟩, _⟩ hg_eq => by
          rcases ρ2 with _ | ⟨_, _ | ⟨g0, _⟩⟩; rw [hg_eq]; exact hg0) le_rfl)
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ2 c ⟨⟨hp, _⟩, _⟩ hc_eq => by
          have hc0 := (hP (envTl (envTl ρ2)) hp).2.2
          rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; rw [hc_eq]; exact hc0) le_rfl)
      (ok_trivial20 hctx.base _ rfl rfl)
    refine ok_bind_sub hctx' hrec (by omega) ?_
    let P3 : Env (hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) → Prop :=
      fun ρ3 => P2 (envTl ρ3) ∧ Hop2OutPost ℓ Pt done (envHd ρ3).1 ∧ Hop2AuxMidInv done (envHd ρ3).2
    have hpureIjPost : isOpFreeE (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT)
        (encT := encT) q (2 + 1) qep) = true := by
      simp only [ijPostHop2E2EE, e2eGsSetWin, isOpFreeE_e2eGsMk,
        e2eTrivialE, e2eCompContainsE, e2eGsComp, e2eGsTrans, e2eGsTL, e2eGsSt, e2eGsB,
        e2eGsEpoch, e2eGsIdx, e2eGsChall, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, e2eRecPos,
        CryptoGames.SM.healedByE, CryptoGames.SM.leN, otherE, CryptoGames.SM.posEq,
        CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, boolEq, orE,
        smRRecvE, recvResultRejE, recvResultAccE, isOpFreeE, Expr.v0, Expr.v1]
      rfl
    refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseOpt_any
      (P := P3) (Qe := fun _ o => Hop2OutPost ℓ Pt done o) (Q := fun _ out => Qij out)
      (Be := 0) (Bbody := B_wire + ℓ + 10000000)
      hctx' (.fst .v0) _ _
      (hctx_ret_pure_wt_zero hctx wt hwt
        ((ok_fstE hctx.base (.var .zero) (ok_var hctx.base .zero)).conseq
          (fun _ h => h)
          (fun ρ3 _ hp3 ⟨p, h1, hp0⟩ => by
            rcases ρ3 with _ | ⟨r0, _⟩
            dsimp [envHd, Env.get] at hp0 ⊢; subst hp0; subst h1; exact hp3.2.1) le_rfl)
        rfl rfl)
      ?ijNoneBr ?ijSomeBr).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case ijNoneBr =>
      let P4n : Env (hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) → Prop :=
        fun ρ3 => P3 ρ3 ∧ Hop2OutPost ℓ Pt done none
      let postNone : Expr AOps (hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) _ :=
        .letE
          (.pair (.pair (stGs C K Dh encPt encT decT lam (.fst .v3)) (.snd .v3)) .none)
          (wk1Expr
            (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT)
                (encT := encT) q (2 + 1) qep)))
      have hpN : hctx.base.OK P4n (.ret postNone)
          (fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2.1)
          (q * 2 ^ 29 + 2 ^ 33 + 2 ^ 20) :=
        (ok_letE_wk1_s1 hctx.base
          (fun x : (((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).prod
              (liftTy (Pt := Pt) (drRecvOutT ℓ))).denote =>
            Hop2GsCoreInv ℓ Pt done x.1.1 ∧
            (∀ qd, x.2 = some qd →
              GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1 ∧ (qd.2.1 : ℕ) ≤ 2 * (done + 1) + 2))
          _
          (ok_ijPostHop2E2EE hctx.base hd h2qFit hqep1Fit
            (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ3 x ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩ hx => by
              have hgs0 := (hP (envTl (envTl (envTl ρ3))) hp).1
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
              rw [hx]
              exact ⟨hgs0, fun _ hs => nomatch hs⟩) le_rfl)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hauxN : hctx.base.OK P4n (.ret (.snd .v0))
          (fun _ a => Hop2AuxCoreInv (done + 1) a) (2 ^ 20) :=
        (ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ3 a ⟨⟨_, _, hmid⟩, _⟩ ha => by
            rcases ρ3 with _ | ⟨r0, _⟩; rw [ha]
            exact hop2AuxCoreInv_succ_of_mid hmid) le_rfl
      have hretN : hctx.base.OK P4n
          (.ret (.pair (.fst postNone)
            (stMk C K Dh encPt encT decT lam
              (stS C K Dh encPt encT decT lam (.fst .v3))
              (.fst (.snd postNone)) (.snd .v0)
              (stChall C K Dh encPt encT decT lam (.fst .v3)))))
          (fun _ out => Qij out) (q * 2 ^ 30 + 2 ^ 35) :=
        (hctx.base.ok_pairE (.fst postNone) _
          (ok_fstE hctx.base postNone hpN)
          (hctx.base.ok_pairE _ _ (ok_trivial20 hctx.base _ rfl rfl)
            (hctx.base.ok_pairE _ _ (ok_fstE hctx.base _ (ok_sndE hctx.base postNone hpN))
              (hctx.base.ok_pairE (.snd .v0) _ hauxN
                (ok_trivial20 hctx.base _ rfl rfl))))).conseq
          (fun _ h => h)
          (fun _ _ _ ⟨⟨_, h1, hs1, hs2, _⟩, _, ⟨_, h2, _, h3, _, _, hgs'⟩, haux', _⟩ =>
            ⟨by rw [h1]; exact hs1, by rw [h1]; exact hs2,
              by rw [h2, h3]; exact hgs', haux'⟩)
          (by omega)
      exact (hctx_ret_pure_wt_zero hctx wt hwt hretN
        (by dsimp only [postNone, stMk, stS, stGs, stChall, noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl)
        (by
          dsimp only [postNone, stMk, stS, stGs, stChall, spkPureOnlyE]
          rw [spkPureOnlyE_wk1_liftExpr_of_isOpFreeE _ hpureIjPost]; rfl)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case ijSomeBr =>
      let tQuadU : Ty ASig :=
        .prod (.prod GhostStT (.prod .nat (.prod .nat PlainT))) (.opt (hop2UpdTy ℓ Pt))
      let P4s : Env (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) → Prop :=
        fun ρ4 => P3 (envTl ρ4) ∧ Hop2OutPost ℓ Pt done (some (envHd ρ4))
      let postSome : Expr AOps (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) _ :=
        .letE
          (.pair (.pair (stGs C K Dh encPt encT decT lam (.fst .v4)) (.snd .v4))
            (.some (.fst .v0)))
          (wk1Expr
            (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT)
                (encT := encT) q (2 + 1) qep)))
      have hpS0 : ∀ {P0 : Env (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) → Prop}
          (h0 : ∀ ρ4, P0 ρ4 → P4s ρ4),
          hctx.base.OK P0 (.ret postSome)
            (fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2.1)
            (q * 2 ^ 29 + 2 ^ 33 + 2 ^ 20) := fun {P0} h0 =>
        (ok_letE_wk1_s1 hctx.base
          (fun x : (((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).prod
              (liftTy (Pt := Pt) (drRecvOutT ℓ))).denote =>
            Hop2GsCoreInv ℓ Pt done x.1.1 ∧
            (∀ qd, x.2 = some qd →
              GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1 ∧ (qd.2.1 : ℕ) ≤ 2 * (done + 1) + 2))
          _
          (ok_ijPostHop2E2EE hctx.base hd h2qFit hqep1Fit
            (fun ρ0 h0' => by cases ρ0 with | cons x _ => exact h0'))
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ4 x hp0 hx => by
              obtain ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, hout⟩ := h0 ρ4 hp0
              have hgs0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1
              rcases ρ4 with _ | ⟨⟨qd0, u0⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩
              obtain ⟨hg', ht', _⟩ := hout qd0 u0 rfl
              rw [hx]
              refine ⟨hgs0, fun qd hs => ?_⟩
              dsimp only [Expr.eval, Expr.v0, Env.get] at hs
              cases hs; exact ⟨hg', ht'⟩) le_rfl)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hpS : ∀ {P0 : Env (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) → Prop}
          (h0 : ∀ ρ4, P0 ρ4 → P4s ρ4),
          hctx'.base.OK P0 (.ret postSome)
            (fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2.1) 0 :=
        fun h0 => ctx_ret_pure_wt_zero hctx.base wt hwt (hpS0 h0)
          (by dsimp only [postSome, stGs, noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl)
          (by dsimp only [postSome, stGs, spkPureOnlyE]; rw [spkPureOnlyE_wk1_liftExpr_of_isOpFreeE _ hpureIjPost]; rfl)
      let badAtB : Expr AOps (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) .bool :=
        .letE
          (.pair (stS C K Dh encPt encT decT lam (.fst .v4))
            (.pair .v3 (.snd (.snd .v4))))
          (wk1Expr
            (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
      have hbad0 : ∀ {P0 : Env (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) → Prop}
          (h0 : ∀ ρ4, P0 ρ4 → P4s ρ4),
          hctx.base.OK P0 (.ret badAtB) (fun _ _ => True)
            (32 * B_wire + 256 * ℓ + 2 ^ 30 + 2 ^ 20) := fun {P0} h0 =>
        (ok_letE_wk1_s1 hctx.base
          (fun x : (BV256.prod (GhostStT.prod (B 32))).denote =>
            GhostSnapWFW (2 * done + 2) x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ B_wire)
          _
          (hrecv.ok_hop2BadAtE2EE hepFit0 hep144_0 B_wire (lt_of_le_of_lt (by omega) hWireFit)
            (fun ρ0 h0' => by cases ρ0 with | cons x _ => exact h0'))
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ4 x hp0 hx => by
              obtain ⟨⟨⟨⟨hp, hg0⟩, _⟩, _⟩, _⟩ := h0 ρ4 hp0
              have hc0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).2.2
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨g0, _ | ⟨v0, _⟩⟩⟩⟩⟩
              rw [hx]; exact ⟨hg0.1, hc0⟩) le_rfl)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (by linarith)
      let aux1 : Expr AOps (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) (hop2AuxTy ℓ Pt) :=
        auxSetBad (.snd .v1) (orE (auxBad (.snd .v1)) badAtB)
      have haux1_0 : ∀ {P0 : Env (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) → Prop}
          (h0 : ∀ ρ4, P0 ρ4 → P4s ρ4),
          hctx.base.OK P0 (.ret aux1) (fun _ a => Hop2AuxMidInv done a)
            (32 * B_wire + 256 * ℓ + 2 ^ 30 + 2 ^ 26) := fun {P0} h0 =>
        (ok_auxSetBad_inv hctx.base
          (Qaux := Hop2AuxMidInv done)
          (fun a _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
          (.snd .v1) _
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ4 a hp0 ha => by
              obtain ⟨⟨_, _, hmid⟩, _⟩ := h0 ρ4 hp0
              rcases ρ4 with _ | ⟨_, _ | ⟨r0, _⟩⟩; rw [ha]; exact hmid) le_rfl)
          (ok_orE_sm hctx.base (auxBad (.snd .v1)) badAtB
            (ok_trivial20 hctx.base _ rfl rfl)
            (hbad0 h0))).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hcommBr0 : hctx.base.OK P4s
          (.ret (hop2CommitE aux1 (.fst (.snd .v4)) (.snd .v0)))
          (fun _ a => Hop2AuxCoreInv (done + 1) a)
          (32 * B_wire + 256 * ℓ + 2 ^ 30 + 2 ^ 28) :=
        (ok_hop2CommitE_mid hctx.base hd h2qFit aux1 (.fst (.snd .v4)) (.snd .v0)
          (haux1_0 fun _ h => h)
          (ok_trivial20 hctx.base _ rfl rfl)
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ4 opt ⟨_, hout⟩ hopt => by
              rcases ρ4 with _ | ⟨⟨qd0, u0⟩, _⟩
              rw [hopt]; exact (hout qd0 u0 rfl).2.2) le_rfl)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hcommBr : hctx'.base.OK P4s
          (.ret (hop2CommitE aux1 (.fst (.snd .v4)) (.snd .v0)))
          (fun _ a => Hop2AuxCoreInv (done + 1) a)
          (B_wire + ℓ + 2000000) :=
        (ctx_to_wt_div hctx.base hfin wt hwt hcommBr0).conseq
          (fun _ h => h) (fun _ _ _ h => h)
          (by refine Nat.div_le_of_le_mul ?_; omega)
      have hnoCommBr : hctx'.base.OK P4s
          (.ret aux1)
          (fun _ a => Hop2AuxCoreInv (done + 1) a)
          (B_wire + ℓ + 2000000) :=
        (ctx_to_wt_div hctx.base hfin wt hwt (haux1_0 fun _ h => h)).conseq
          (fun _ h => h) (fun _ _ _ hmid => hop2AuxCoreInv_succ_of_mid hmid)
          (by refine Nat.div_le_of_le_mul ?_; omega)
      have haux' : hctx'.base.OK P4s
          (.ret (.ite (.snd (.snd postSome))
            (hop2CommitE aux1 (.fst (.snd .v4)) (.snd .v0)) aux1))
          (fun _ a => Hop2AuxCoreInv (done + 1) a)
          (B_wire + ℓ + 5000000) :=
        (ok_iteE_plain (Bc := 2 * 2 ^ 20) (Bbody := B_wire + ℓ + 2000000)
          hctx'.base (.snd (.snd postSome)) _ _
          ((ok_sndE hctx'.base _ (ok_sndE hctx'.base postSome (hpS fun _ h => h))).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))
          hcommBr hnoCommBr).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      exact hctx'.of_noPtEqC
        (by
          show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true
          dsimp only [postSome, aux1, badAtB, auxSetBad, hop2CommitE, auxMk, auxLazy, auxMade,
            auxIdx, auxCoins, auxBad, pSetLocal, orE, stMk, stS, stGs, stChall, noPtEqC, noPtEqE]
          rw [noPtEqE_wk1_liftExpr, noPtEqE_wk1_liftExpr]; rfl)
        ((hctx'.base.ok_pairE (.fst postSome) _
          (ok_fstE hctx'.base postSome (hpS fun _ h => h))
          (hctx'.base.ok_pairE _ _
            (ctx_ret_pure_wt_zero hctx.base wt hwt (ok_trivial20 hctx.base _ rfl rfl) rfl rfl)
            (hctx'.base.ok_pairE _ _
              (ok_fstE hctx'.base _ (ok_sndE hctx'.base postSome (hpS fun _ h => h)))
              (hctx'.base.ok_pairE _ _ haux'
                (ctx_ret_pure_wt_zero hctx.base wt hwt
                  (ok_trivial20 hctx.base _ rfl rfl) rfl rfl))))).conseq
          (fun _ h => h)
          (fun _ _ _ ⟨⟨_, h1, hs1, hs2, _⟩, _, ⟨_, h2, _, h3, _, _, hgs'⟩, haux_out, _⟩ =>
            ⟨by rw [h1]; exact hs1, by rw [h1]; exact hs2,
              by rw [h2, h3]; exact hgs', haux_out⟩)
          (by omega))

/-- `q`-free `wtSite` certificate for `stepKemFailSendPairC` (`≤ 63000000`). -/
private theorem ok_stepKemFailSendPairC_wt
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll ctx.J_rs ctx.A)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    {q done : ℕ} (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    (hqTr : qFree ctx.tbl trE = true)
    (hqQB : qFree ctx.tbl qBE = true)
    (hqRq : qFree ctx.tbl rqE = true)
    {Btr Bq Brq : ℕ}
    (htr : ctx.OK P (.ret trE) (fun _ t => KemTrInv ℓ Pt done t) Btr)
    (hqB : ctx.OK P (.ret qBE) (fun _ _ => True) Bq)
    (hrq : ctx.OK P (.ret rqE) (fun _ _ => True) Brq) :
    (spkLiftCtxWithWt ctx wt hwt).OK P
      (stepKemFailSendPairC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
        (I := withAtomicSmp ctx.I₀) q trE qBE rqE)
      (fun _ out => KemTrInv ℓ Pt (done + 1) out.1 ∧ KemTrInv ℓ Pt (done + 1) out.2)
      63000000 := by
  have hfull := ok_stepKemFailSendPairC ctx hd h2qFit trE qBE rqE htr hqB hrq
  refine ctx_merge_ok_dyn ctx wt hwt hfull ?_
  intro ρ hp hρ
  unfold stepKemFailSendPairC
  have hpair : ctx.OK P (.ret (.pair trE (.pair qBE rqE)))
      (fun _ v => KemTrInv ℓ Pt done v.1) (Btr + (Bq + Brq)) :=
    (ctx.ok_pairE trE _ htr (ctx.ok_pairE qBE rqE hqB hrq)).conseq
      (fun _ h => h) (fun _ _ _ h => h.1) le_rfl
  have hqPair : qFree ctx.tbl (.pair trE (.pair qBE rqE)) = true := by
    dsimp only [qFree]; rw [hqTr, hqQB, hqRq]; rfl
  let tIn : Ty ASig := .prod (kemTrackT ℓ Pt) (.prod .bool BV512)
  let P1 : Env (tIn :: Γ) → Prop := fun ρ1 => P (envTl ρ1) ∧ KemTrInv ℓ Pt done (envHd ρ1).1
  have hcand0 := ok_nextKemCandC ℓ w Pt C K Dh encPt encT decT lam ctx ctx.hPt768
    (P := P1)
    (.fst (.v0 : Expr AOps (tIn :: Γ) tIn)) (.fst (.snd .v0)) (.snd (.snd .v0))
    ((ok_eval20 ctx _ rfl rfl).conseq (fun _ h => h)
      (fun ρ1 t ⟨_, hxInv⟩ ht => by
        rcases ρ1 with _ | ⟨x0, _⟩
        rw [ht]; exact ⟨hxInv.1, hxInv.2.1⟩) le_rfl)
    (ok_trivial20 ctx _ rfl rfl) (ok_trivial20 ctx _ rfl rfl)
  have hcand' := ctx_to_wt_div ctx hfin wt hwt hcand0
  have hre0 : ctx.liftReC (.bind (.ret (.pair trE (.pair qBE rqE)))
      (.bind (nextKemCandC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
          (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
        (.ret (stepPostKemSendE (sessionEmbed ℓ Pt C K Dh encPt encT decT lam) q
          (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0)))) =
      .bind (ctx.liftReE (.pair trE (.pair qBE rqE)))
        (.bind (ctx.liftReC (nextKemCandC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
            (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))))
          (ctx.liftReE (stepPostKemSendE (sessionEmbed ℓ Pt C K Dh encPt encT decT lam) q
            (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0))) := rfl
  rw [hre0]
  dsimp only [dynX]
  rw [dynX_liftReE_of_qFree ctx wt _ hqPair ρ, Nat.zero_add]
  let S1 := (fun x => dynX ctx.A (wtSite wt)
    (.bind (ctx.liftReC (nextKemCandC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
        (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))))
      (ctx.liftReE (stepPostKemSendE (sessionEmbed ℓ Pt C K Dh encPt encT decT lam) q
        (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0)))
    (.cons x ρ)) '' gsupp ctx.J_rs ctx.A (wireEval (ctx.liftReE (.pair trE (.pair qBE rqE))) ρ)
  change sSup S1 ≤ 63000000
  rcases S1.eq_empty_or_nonempty with hE1 | hNE1
  · rw [hE1, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hNE1 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxFit : ValFitsW w (aEnc ℓ Pt) tIn x :=
      Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w (aEnc ℓ Pt) ctx.A
        (ctx.liftReE (.pair trE (.pair qBE rqE))) ρ hρ (hpair.fits ρ hp hρ) x hx
    have hxInv : KemTrInv ℓ Pt done x.1 := hpair.post ρ hp hρ x hx
    have hρ1 : EnvFitsW w (aEnc ℓ Pt) (.cons x ρ) := ⟨hxFit, hρ⟩
    dsimp only [dynX]
    have hc1 := hcand'.dyn (.cons x ρ) ⟨hp, hxInv⟩ hρ1
    let S2 := (fun cand => dynX ctx.A (wtSite wt)
      (ctx.liftReE (stepPostKemSendE (sessionEmbed ℓ Pt C K Dh encPt encT decT lam) q
        (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0))
      (.cons cand (.cons x ρ))) ''
      gsupp ctx.J_rs ctx.A (wireEval (ctx.liftReC
        (nextKemCandC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
          (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))) (.cons x ρ))
    have hS2 : sSup S2 ≤ 9000000 := by
      rcases S2.eq_empty_or_nonempty with hE2 | hNE2
      · rw [hE2, csSup_empty]; exact Nat.zero_le _
      · refine csSup_le hNE2 ?_
        rintro _ ⟨cand, _, rfl⟩
        dsimp only [stepPostKemSendE]
        rw [dynX_liftReE_letE_of_qFree_fst ctx wt _ _ rfl]
        refine (dynX_liftReE_caseOpt_of_qFree_branches ctx wt _ _ _
          (ctx.qFree_of_pure _ rfl rfl) (ctx.qFree_of_pure _ rfl rfl) _).trans ?_
        refine (dynX_liftReE_snd_le ctx wt _ _).trans ?_
        dsimp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
        let tCand : Ty ASig := .opt (.prod BV512 BV256)
        let tB : Ty ASig := .prod (kemTrackT ℓ Pt) (.prod .bool (.prod BV512 tCand))
        let ρB := Env.cons (t := tB) (x.1, (x.2.1, (x.2.2, cand)))
          (Env.cons (t := tCand) cand (.cons x ρ))
        let eBraidIn : Expr AOps (tB :: tCand :: tIn :: Γ) (.prod (B 32) BV512) :=
          .pair (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet
              (trE_st (.fst .v0)) (.fst (.snd .v0)))
            (.fst (.snd (.snd .v0)))
        have hSom : (ctx.tbl (.inr .spqrBraidSend)).isSome = true :=
          (ctx.tbl_isSome_nonPtEq (.inr .spqrBraidSend) (fun h => nomatch h)).trans rfl
        have hop := dynX_wtSite_liftReE_op_of_qFree ctx wt hwt
          (.inr .spqrBraidSend) (fun h => nomatch h) hSom eBraidIn rfl ρB
        have hqBound := (ctx.op_query_ok (.inr .spqrBraidSend) (.spqr .spqrBraidSend)
          (fun h => nomatch h) rfl hSom).2.2.1 (eBraidIn.eval ρB)
        have htagB :
            1 + (Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpTagBits
              (.spqr .spqrBraidSend)).length ≤ 21 :=
          Nat.add_le_add_left
            (Computational.Proofs.WordRAM.Session.SpkDrSimCombinators.sessOpTagBits_length_le_20
              (.spqr .spqrBraidSend) (fun _ h => nomatch h)) 1
        have hlenB : ((((AOps).dom (.inr .spqrBraidSend)).bitCodec ⟨trivial, trivial⟩).encode
            (eBraidIn.eval ρB)).length ≤ 2 ^ 20 + 512 := by
          change (aEnc ℓ Pt (.bytes 32) (eBraidIn.eval ρB).1 ++
            BitCodec.encode (eBraidIn.eval ρB).2).length ≤ 2 ^ 20 + 512
          rw [List.length_append, encode_bitVec_length]
          have hstLen : (aEnc ℓ Pt (.bytes 32) (eBraidIn.eval ρB).1).length ≤ 2 ^ 20 := by
            dsimp only [eBraidIn, ρB,
              Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet,
              trE_st, Expr.eval, Expr.v0, env_get_zero]
            cases x.2.1
            · exact hxInv.1
            · exact hxInv.2.1
          omega
        dsimp only [spkOpDomSlope, spkOpQConst] at hqBound
        have hmul : 1024 * dynX ctx.A (wtSite wt)
            (ctx.liftReE (Expr.op (O := AOps) (.inr .spqrBraidSend) eBraidIn)) ρB ≤
            97 * (21 + (2 ^ 20 + 512)) + 2 ^ 33 :=
          hop.trans (hqBound.trans (Nat.add_le_add_right
            (Nat.mul_le_mul_left 97 (Nat.add_le_add htagB hlenB)) (2 ^ 33)))
        change dynX ctx.A (wtSite wt)
          (ctx.liftReE (Expr.op (O := AOps) (.inr .spqrBraidSend) eBraidIn)) ρB ≤ 9000000
        omega
    have hc1_le : (3 * 2 ^ 20 + 55000000000) / 1024 ≤ 54000000 := by decide
    exact (Nat.add_le_add (hc1.trans hc1_le) hS2).trans (by omega)

/-- `q`-free `wtSite` certificate for lifted `sendPostE2EC q isChall` (`≤ 16 * ℓ + 337000000`). -/
private theorem ok_sendPostE2EC_wt
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll ctx.J_rs ctx.A)
    (hdr : DrSimFullCerts ctx)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    (isChall : Bool) {q done : ℕ}
    (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (.prod PlainT BV512))] → Prop}
    (hP : ∀ ρ, P ρ → Hop2GsMidSendInv ℓ Pt done (envHd ρ).1) :
    (spkLiftCtxWithWt ctx wt hwt).OK P
      (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (sendPostE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT q isChall)))
      (fun _ out =>
        (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
        out.1.length ≤ 3 * ℓ + 2 ^ 18 ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2)
      (16 * ℓ + 337000000) := by
  have hfull := ok_sendPostE2EC ctx hdr isChall hd h2qFit h2q144 hP
  have hepFit : Fits w ((2 * done + 2) + 1) := lt_of_le_of_lt (by omega) h2qFit
  have hep144 : (2 * done + 2) + 1 ≤ 2 ^ 144 := by omega
  have hdr_c := ok_drSendC_sendPost (epMax := 2 * done + 2) ctx hdr hepFit hep144
    (fun ρ hp => ⟨(hP ρ hp).1, (hP ρ hp).2.1⟩)
  have hdr' := ctx_to_wt_div ctx hfin wt hwt hdr_c
  refine ctx_merge_ok_dyn ctx wt hwt hfull ?_
  intro ρ hp hρ
  dsimp only [sendPostE2EC, liftCompCoins, embedAtomicSmp, SpkLiftCtx.liftReC, liftC,
    dropSamplePtC, reSampC]
  dsimp only [dynX]
  let tArgE : Ty (e2eSig ℓ) :=
    .prod (e2eGsTy ℓ) (.prod .bool (.prod (.base .plain) (.base .bv512)))
  let tDrOutE : Ty (e2eSig ℓ) := .prod (.base .ghostSt) (.base (.bytes 32))
  let Γ1 : List (Ty (e2eSig ℓ)) := [tDrOutE, tArgE]
  let pos1E : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ1 posTy :=
    .pair (.fst (.snd .v1))
      (.pair (pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1)))
        (.add (pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1)))
  let retRawE : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ1
      (.prod (.base (.bytes 32)) (e2eGsTy ℓ)) :=
    .pair (.snd .v0)
      (e2eRecordE q 3 (.fst .v1) (.fst (.snd .v1)) (.fst .v0) pos1E
        (.fst (.snd (.snd .v1))) (.snd .v0) (.bool isChall))
  have hopRet : isOpFreeE retRawE = true := by
    dsimp only [retRawE, isOpFreeE]
    rw [isOpFreeE_e2eRecordE] <;>
      simp only [pos1E, pGet, e2eGsEpoch, e2eGsIdx, isOpFreeE, Expr.v0, Expr.v1] <;> rfl
  have hqRet : qFree ctx.tbl
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) retRawE) = true :=
    ctx.qFree_of_pure _ (noPtEqE_liftExpr _) (spkPureOnlyE_liftExpr_of_isOpFreeE _ hopRet)
  let drArgE : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [tArgE] _ :=
    .pair (pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))
  have hsup0 : sSup ((fun x => dynX ctx.A (wtSite wt)
      (ctx.liftReE (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) retRawE)) (.cons x ρ)) ''
      gsupp ctx.J_rs ctx.A (wireEval (ctx.liftReC (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
            (coinE2EIface (coinOnlyIface ℓ Pt)) drArgE)))) ρ)) = 0 := by
    refine sSup_eq_zero_of_forall_zero _ ?_
    rintro _ ⟨x, _, rfl⟩
    exact dynX_liftReE_of_qFree ctx wt _ hqRet (.cons x ρ)
  change dynX ctx.A (wtSite wt)
      (ctx.liftReC (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
            (coinE2EIface (coinOnlyIface ℓ Pt)) drArgE)))) ρ +
    sSup ((fun x => dynX ctx.A (wtSite wt)
      (ctx.liftReE (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) retRawE)) (.cons x ρ)) ''
      gsupp ctx.J_rs ctx.A (wireEval (ctx.liftReC (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
            (coinE2EIface (coinOnlyIface ℓ Pt)) drArgE)))) ρ)) ≤
    16 * ℓ + 337000000
  rw [hsup0, Nat.add_zero]
  have hd1 := hdr'.dyn ρ hp hρ
  refine hd1.trans ?_
  refine Nat.div_le_of_le_mul ?_
  omega

/-- `q`-free `wtSite` certificate for `hop2SendAfterPreTrackC` (`≤ 16 * ℓ + 401000000`). -/
private theorem ok_hop2SendAfterPreTrackC_wt
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll hctx.base.J_rs hctx.base.A)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    {q done : ℕ} (isChall : Bool) (hd : done < q)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    {P : Env [.prod (hop2HaltedStTy ℓ Pt)
      (.prod .bool (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))))] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2CoreInv ℓ Pt done (envHd ρ).1 ∧
      (∀ v, (envHd ρ).2.2 = some v → Hop2GsMidSendInv ℓ Pt done v.1)) :
    (hop2LiftCtxWithWt hctx wt hwt).OK P
      (hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q isChall)
      (fun _ out =>
        (∀ wire, out.1.1 = some wire → wire.length ≤ 3 * ℓ + 2 ^ 18) ∧
        out.1.2.2 = none ∧
        Hop2CoreInv ℓ Pt (done + 1) out.2)
      (16 * ℓ + 401000000) := by
  let hctx' := hop2LiftCtxWithWt hctx wt hwt
  let tIn : Ty ASig :=
    .prod (hop2HaltedStTy ℓ Pt)
      (.prod .bool (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))))
  let tPre : Ty ASig := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)
  let Qsend : (Ty.prod (smRT GhostStT) (hop2HaltedStTy ℓ Pt)).denote → Prop :=
    fun out =>
      (∀ wire, out.1.1 = some wire → wire.length ≤ 3 * ℓ + 2 ^ 18) ∧
      out.1.2.2 = none ∧
      Hop2CoreInv ℓ Pt (done + 1) out.2
  unfold hop2SendAfterPreTrackC
  refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseOpt_any
    (P := P) (Qe := fun _ o => ∀ v, o = some v → Hop2GsMidSendInv ℓ Pt done v.1)
    (Q := fun _ out => Qsend out)
    (Be := 0) (Bbody := 16 * ℓ + 401000000)
    hctx' (.snd (.snd .v0)) _ _
    (hctx_ret_pure_wt_zero hctx wt hwt
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ o hp ho => by
          have h2 := (hP ρ hp).2
          rcases ρ with _ | ⟨v0, _⟩; rw [ho]; exact h2) le_rfl) rfl rfl)
    ?preNone ?preSome).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case preNone =>
    exact (hctx_ret_pure_wt_zero hctx wt hwt
      ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
        (fun ρ out ⟨hp, _⟩ hout => by
          have hcore := (hP ρ hp).1
          rcases ρ with _ | ⟨v0, _⟩; rw [hout]
          exact ⟨(fun _ hw => nomatch hw), rfl, hop2CoreInv_mono (Nat.le_succ done) hcore⟩) le_rfl)
      rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case preSome =>
    let P1 : Env (tPre :: [tIn]) → Prop :=
      fun ρ1 => P (envTl ρ1) ∧ (∀ v, some (envHd ρ1) = some v → Hop2GsMidSendInv ℓ Pt done v.1)
    rw [hM.embedCoin_eq]
    have hembKem :
        embedAtomicSmp hctx.base.I₀
          (stepKemFailSendPairC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
            (I := coinOnlyIface ℓ Pt) (Γ := tPre :: [tIn]) q
            (hstTr C K Dh encPt encT decT lam (.fst .v1))
            (.fst (.snd .v1)) (.snd (.snd .v0))) =
        stepKemFailSendPairC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
          (I := withAtomicSmp hctx.base.I₀) (Γ := tPre :: [tIn]) q
          (hstTr C K Dh encPt encT decT lam (.fst .v1))
          (.fst (.snd .v1)) (.snd (.snd .v0)) := rfl
    rw [hembKem]
    have hkem : hctx'.OK P1
        (stepKemFailSendPairC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
          (I := withAtomicSmp hctx.base.I₀) q
          (hstTr C K Dh encPt encT decT lam (.fst .v1))
          (.fst (.snd .v1)) (.snd (.snd .v0)))
        (fun _ out => Hop2TrCoreInv ℓ Pt (done + 1) out.1 ∧ Hop2TrCoreInv ℓ Pt (done + 1) out.2)
        63000000 :=
      hctx'.of_noPtEqC (noPtEqC_stepKemFailSendPairC q _ _ _ rfl rfl rfl)
        (ok_stepKemFailSendPairC_wt hctx.base hfin wt hwt hd h2qFit _ _ _ rfl rfl rfl
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ1 tr ⟨hp, _⟩ htr => by
              have hcore := (hP (envTl ρ1) hp).1
              rcases ρ1 with _ | ⟨_, _ | ⟨v0, _⟩⟩; rw [htr]; exact hcore.2.2.1) le_rfl)
          (ok_trivial20 hctx.base _ rfl rfl)
          (ok_trivial20 hctx.base _ rfl rfl))
    refine ok_bind_sub hctx' hkem (by omega) ?_
    let tTrPair : Ty ASig := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)
    let P2 : Env (tTrPair :: tPre :: [tIn]) → Prop :=
      fun ρ2 => P1 (envTl ρ2) ∧
        Hop2TrCoreInv ℓ Pt (done + 1) (envHd ρ2).1 ∧
        Hop2TrCoreInv ℓ Pt (done + 1) (envHd ρ2).2
    refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseOpt_any
      (P := P2) (Qe := fun _ _ => True) (Q := fun _ out => Qsend out)
      (Be := 0)
      (Bbody := 16 * ℓ + 337500000)
      hctx' (trE_cand (.fst .v0)) _ _
      (hctx_ret_pure_wt_zero hctx wt hwt (ok_trivial20 hctx.base _ rfl rfl) rfl rfl)
      ?candNone ?candSome).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case candSome =>
      exact (hctx_ret_pure_wt_zero hctx wt hwt
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ3 out ⟨⟨⟨hp, _⟩, _, htr2⟩, _⟩ hout => by
            have hcore := (hP (envTl (envTl (envTl ρ3))) hp).1
            rcases ρ3 with _ | ⟨_, _ | ⟨trp, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
            rw [hout]
            exact ⟨(fun _ hw => nomatch hw), rfl,
              hop2GsCoreInv_mono (Nat.le_succ done) hcore.1,
              hop2AuxCoreInv_mono (Nat.le_succ done) hcore.2.1,
              htr2,
              hop2WiresCoreInv_mono (Nat.le_succ done) hcore.2.2.2⟩) le_rfl)
        rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case candNone =>
      let P3 : Env (tTrPair :: tPre :: [tIn]) → Prop := fun ρ2 => P2 ρ2 ∧ True
      let tSendIn : Ty ASig :=
        .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (.prod PlainT BV512))
      have harg : hctx'.OK P3 (.ret (.pair (.fst .v1) (.pair (.fst (.snd .v2)) (.snd .v1))))
          (fun _ x => Hop2GsMidSendInv ℓ Pt done x.1) 0 :=
        hctx_ret_pure_wt_zero hctx wt hwt
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ2 x ⟨⟨⟨_, hmid⟩, _⟩, _⟩ hx => by
              rcases ρ2 with _ | ⟨_, _ | ⟨pre0, _ | ⟨v0, _⟩⟩⟩
              rw [hx]; exact hmid pre0 rfl) le_rfl) rfl rfl
      refine ok_bind_sub hctx' harg (by omega) ?_
      rw [hM.embedCoin_eq, embedAtomicSmp_wk1Comp]
      let P4 : Env (tSendIn :: tTrPair :: tPre :: [tIn]) → Prop :=
        fun ρ3 => P3 (envTl ρ3) ∧ Hop2GsMidSendInv ℓ Pt done (envHd ρ3).1
      have hpost0 : hctx'.OK
          (fun ρ0 : Env [tSendIn] => Hop2GsMidSendInv ℓ Pt done (ρ0.get .zero).1)
          (embedAtomicSmp hctx.base.I₀
            (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
              (sendPostE2EC C K encT decT q isChall)))
          (fun _ out =>
            (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
            out.1.length ≤ 3 * ℓ + 2 ^ 18 ∧
            Hop2GsCoreInv ℓ Pt (done + 1) out.2)
          (16 * ℓ + 337000000) :=
        hctx'.of_noPtEqC (noPtEqC_embed_liftCompCoins_s1 hctx.base.I₀ _)
          (ok_sendPostE2EC_wt hctx.base hfin hdr wt hwt isChall hd h2qFit h2q144
            (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
      have hpost := ok_wk1Comp_s1 (P := fun x : tSendIn.denote => Hop2GsMidSendInv ℓ Pt done x.1)
        (P' := P4) hctx' hpost0 (fun _ h => h.2)
      refine ok_bind_sub hctx' hpost (by omega) ?_
      let tSendOut : Ty ASig := .prod (B 32) (liftTy (Pt := Pt) (e2eGsTy ℓ))
      let P5 : Env (tSendOut :: tSendIn :: tTrPair :: tPre :: [tIn]) → Prop :=
        fun ρ4 => P4 (envTl ρ4) ∧
          (aEnc ℓ Pt (.bytes 32) (envHd ρ4).1).length ≤ 18 * ℓ + 2 ^ 20 ∧
          (envHd ρ4).1.length ≤ 3 * ℓ + 2 ^ 18 ∧
          Hop2GsCoreInv ℓ Pt (done + 1) (envHd ρ4).2
      have hwp_ok : hctx.base.OK P5
          (.ret (.pair (.fst .v0) (.fst (.snd .v4))))
          (fun _ wp => (aEnc ℓ Pt (.bytes 32) wp.1).length ≤ 18 * ℓ + 2 ^ 20) (2 ^ 20) :=
        (ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ4 wp hp5 hwp => by
            rcases ρ4 with _ | ⟨so, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩
            rw [hwp]; exact hp5.2.1) le_rfl
      have hws_ok : hctx.base.OK P5
          (.ret (hstWires C K Dh encPt encT decT lam (.fst .v4)))
          (fun _ ws => Hop2WiresCoreInv ℓ Pt done ws) (2 ^ 20) :=
        (ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ4 ws ⟨⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩, _⟩ hws => by
            have hw0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1.2.2.2
            rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩
            rw [hws]; exact hw0) le_rfl
      have hwires' : hctx.base.OK P5
          (.ret (.cons (.pair (.fst .v0) (.fst (.snd .v4)))
            (hstWires C K Dh encPt encT decT lam (.fst .v4))))
          (fun _ ws => Hop2WiresCoreInv ℓ Pt (done + 1) ws) (2 * 2 ^ 20) :=
        (ok_consE hctx.base
          (.pair (.fst .v0) (.fst (.snd .v4)))
          (hstWires C K Dh encPt encT decT lam (.fst .v4))
          hwp_ok hws_ok
          (fun _ ws _ hws => lt_of_le_of_lt (by have := hws.1; omega) h2qFit)).conseq
          (fun _ h => h)
          (fun _ _ _ ⟨wp, ws, hcons, hwp, hws⟩ => by
            subst hcons
            exact ⟨Nat.succ_le_succ hws.1,
              fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hmem
                · exact hwp
                · exact hws.2 u hmem⟩)
          (by decide)
      let base4 := hstBase C K Dh encPt encT decT lam
        (.fst (.v4 : Expr AOps [tSendOut, tSendIn, tTrPair, tPre, tIn] tIn))
      let base' := stMk C K Dh encPt encT decT lam
        (stS C K Dh encPt encT decT lam base4)
        (.snd .v0)
        (stAux C K Dh encPt encT decT lam base4)
        (stChall C K Dh encPt encT decT lam base4)
      have hret0 : hctx.base.OK P5
          (.ret (.pair ((.pair (.some (.fst .v0)) (.pair .none .none)) : Expr AOps _ (smRT GhostStT))
            (hstMk C K Dh encPt encT decT lam base' (.fst .v2)
              (.cons (.pair (.fst .v0) (.fst (.snd .v4)))
                (hstWires C K Dh encPt encT decT lam (.fst .v4))))))
          (fun _ out => Qsend out) (2 ^ 23) :=
        (hctx.base.ok_pairE (.pair (.some (.fst .v0)) (.pair .none .none)) _
          (ok_eval20 hctx.base _ rfl rfl)
          (hctx.base.ok_pairE _ _
            (ok_eval20 hctx.base _ rfl rfl)
            (hctx.base.ok_pairE (.fst .v2) _
              (ok_eval20 hctx.base _ rfl rfl)
              hwires'))).conseq
          (fun _ h => h)
          (fun ρ4 out hp5 ⟨hsm, hbase, htr, hwires⟩ => by
            obtain ⟨⟨⟨⟨⟨hp, _⟩, htr1, _⟩, _⟩, _⟩, _, hctLen, hgs'⟩ := hp5
            have haux0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1.2.1
            rcases ρ4 with _ | ⟨so, _ | ⟨_, _ | ⟨trp, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩
            refine ⟨?_, ?_, ?_, ?_, ?_, hwires⟩
            · intro wire hw
              rw [hsm] at hw
              dsimp only [Expr.eval, Expr.v0, Env.get] at hw
              cases hw; exact hctLen
            · rw [hsm]; rfl
            · rw [hbase]; exact hgs'
            · rw [hbase]; exact hop2AuxCoreInv_mono (Nat.le_succ done) haux0
            · rw [htr]; exact htr1)
          (by decide)
      exact (hctx_ret_pure_wt_zero hctx wt hwt hret0 rfl rfl).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem foldr_snd_mem_s1 {α β : Type} (g : α → β × Option α → β × Option α)
    (hg : ∀ y acc, (g y acc).2 = some y ∨ (g y acc).2 = acc.2) (z : β × Option α) :
    ∀ (l : List α) (v : α), (l.foldr g z).2 = some v → v ∈ l ∨ z.2 = some v
  | [], v, h => Or.inr h
  | a :: l, v, h => by
      rw [List.foldr_cons] at h
      rcases hg a (l.foldr g z) with h1 | h1
      · rw [h1] at h; cases h; exact Or.inl List.mem_cons_self
      · rw [h1] at h
        rcases foldr_snd_mem_s1 g hg z l v h with h2 | h2
        · exact Or.inl (List.mem_cons_of_mem a h2)
        · exact Or.inr h2

/-- `q`-free `wtSite` certificate for `kemOnDeliverPostAtomicE` (`≤ 2 ^ 25`). -/
private theorem ok_kemOnDeliverPostAtomicE_wt
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    {q done : ℕ} (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (qBE : Expr AOps Γ .bool)
    (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ (kemTrackT ℓ Pt))
    (hqQB : qFree ctx.tbl qBE = true)
    (hqJ : qFree ctx.tbl jOptE = true)
    (hqRr : qFree ctx.tbl rrOptE = true)
    (hqTr : qFree ctx.tbl trE = true)
    {Bq Bj Brr Btr : ℕ}
    (hqB : ctx.OK P (.ret qBE) (fun _ _ => True) Bq)
    (hj : ctx.OK P (.ret jOptE) (fun _ _ => True) Bj)
    (hrr : ctx.OK P (.ret rrOptE) (fun _ _ => True) Brr)
    (htr : ctx.OK P (.ret trE) (fun _ tr => KemTrInv ℓ Pt done tr) Btr) :
    (spkLiftCtxWithWt ctx wt hwt).OK P
      (.ret (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) q qBE jOptE rrOptE trE))
      (fun _ tr' => KemTrInv ℓ Pt (done + 1) tr')
      (2 ^ 25) := by
  have hfull := ok_kemOnDeliverPostAtomicE ctx hd h2qFit qBE jOptE rrOptE trE hqB hj hrr htr
  refine ctx_merge_ok_dyn ctx wt hwt hfull ?_
  intro ρ hp hρ
  have htrInv : KemTrInv ℓ Pt done (trE.eval ρ) :=
    htr.post ρ hp hρ (trE.eval ρ) (by
      rw [SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree trE hqTr]
      simp [wireEval, gsupp])
  unfold kemOnDeliverPostAtomicE eLet
  have hqArg : qFree ctx.tbl (.pair qBE (.pair jOptE (.pair rrOptE trE))) = true := by
    dsimp only [qFree]; rw [hqQB, hqJ, hqRr, hqTr]; rfl
  change dynX ctx.A (wtSite wt) (ctx.liftReE _) ρ ≤ 2 ^ 25
  rw [dynX_liftReE_letE_of_qFree_fst ctx wt _ _ hqArg ρ]
  rw [dynX_liftReE_caseOpt_of_qFree_scrut_none ctx wt _ _ _ rfl rfl]
  dsimp only [Expr.eval, Expr.v0, env_get_zero]
  cases rrOptE.eval ρ with
  | none => exact Nat.zero_le _
  | some rrVal =>
      dsimp only [Option.elim]
      rw [dynX_liftReE_caseSum_of_qFree_scrut_inl ctx wt _ _ _ rfl rfl]
      dsimp only [Expr.eval, Expr.v0, env_get_zero]
      cases rrVal with
      | inl _ => exact Nat.zero_le _
      | inr accVal =>
          dsimp only [Sum.elim]
          rw [dynX_liftReE_caseOpt_of_qFree_scrut_none ctx wt _ _ _ rfl rfl]
          dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]
          cases jOptE.eval ρ with
          | none => exact Nat.zero_le _
          | some jVal =>
              dsimp only [Option.elim, kemTrackDeliverAtomicE, eLet]
              rw [dynX_liftReE_letE_of_qFree_fst ctx wt _ _ rfl]
              rw [dynX_liftReE_caseOpt_of_qFree_scrut_none ctx wt _ _ _ rfl rfl]
              dsimp only [Expr.eval, Expr.v0, Expr.v3, env_get_zero, env_get_succ]
              set trVal := trE.eval ρ
              set qbVal := qBE.eval ρ
              have hopt : ∀ {α : Type} (o : Option α) (f : α → ℕ) (B : ℕ),
                  (∀ a, o = some a → f a ≤ B) → Option.elim o 0 f ≤ B :=
                fun o _ B h => by cases o with | none => exact Nat.zero_le B | some a => exact h a rfl
              refine hopt _ _ _ fun ent hnth => ?_
              have hentMem : ent ∈ trVal.2.2.2.1 := by
                dsimp only [
                  Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.listNthOptB,
                  eLet, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ] at hnth
                have hite_or : ∀ {α : Type} (P0 : Prop) [Decidable P0] (a b : α),
                    (if P0 then a else b) = a ∨ (if P0 then a else b) = b := by
                  intro _ P0 inst a b; cases inst <;> [exact Or.inr rfl; exact Or.inl rfl]
                rcases foldr_snd_mem_s1 _
                    (fun _ _ => hite_or _ _ _) _
                    (trVal.2.2.2.1.take q) ent hnth with hm | hm
                · exact List.mem_of_mem_take hm
                · simp at hm
              have hentEnc : (aEnc ℓ Pt (.bytes 64) ent.1.2).length ≤ 2 ^ 20 :=
                htrInv.2.2.1 ent hentMem
              let tRr : Ty ASig := recvResultT (ℓ := ℓ) (Pt := Pt)
              let tAcc : Ty ASig := .prod .nat (.prod .nat (.opt PlainT))
              let tTop1 : Ty ASig := .prod (kemTrackT ℓ Pt) (.prod .bool .nat)
              let tTop0 : Ty ASig := .prod .bool (.prod (.opt .nat) (.prod (.opt tRr) (kemTrackT ℓ Pt)))
              let Γ2 : List (Ty ASig) :=
                kemSentEntryT ℓ Pt :: tTop1 :: .nat :: tAcc :: tRr :: tTop0 :: Γ
              let ρ2 : Env Γ2 :=
                Env.cons (t := kemSentEntryT ℓ Pt) ent
                  (Env.cons (t := tTop1) (trVal, (qbVal, jVal))
                    (Env.cons (t := .nat) jVal
                      (Env.cons (t := tAcc) accVal
                        (Env.cons (t := tRr) (Sum.inr accVal : tRr.denote)
                          (Env.cons (t := tTop0)
                            (qbVal, (some jVal, (some (Sum.inr accVal : tRr.denote), trVal))) ρ)))))
              refine (dynX_liftReE_caseOpt_of_qFree_branches ctx wt _ _ _
                (ctx.qFree_of_pure _ rfl rfl) (ctx.qFree_of_pure _ rfl rfl) ρ2).trans ?_
              refine (dynX_liftReE_snd_le ctx wt _ ρ2).trans ?_
              refine (dynX_liftReE_snd_le ctx wt _ ρ2).trans ?_
              let eRecvIn : Expr AOps Γ2 (.prod (B 32) (.prod U64 (B 32))) :=
                .pair (.ite (.fst (.snd .v1))
                    (.snd (.fst (.snd (.snd (.fst .v1)))))
                    (.fst (.fst (.snd (.snd (.fst .v1))))))
                  (.pair (.fst (.fst .v0)) (b64Take48ToB32E (.snd (.fst .v0))))
              have hSom : (ctx.tbl (.inr .spqrBraidRecv)).isSome = true :=
                (ctx.tbl_isSome_nonPtEq (.inr .spqrBraidRecv) (fun h => nomatch h)).trans rfl
              have hop := dynX_wtSite_liftReE_op_of_qFree ctx wt hwt
                (.inr .spqrBraidRecv) (fun h => nomatch h) hSom eRecvIn
                (ctx.qFree_of_pure _ rfl rfl) ρ2
              have hqBound := (ctx.op_query_ok (.inr .spqrBraidRecv) (.spqr .spqrBraidRecv)
                (fun h => nomatch h) rfl hSom).2.2.1 (eRecvIn.eval ρ2)
              have htagR :
                  1 + (Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpTagBits
                    (.spqr .spqrBraidRecv)).length ≤ 21 :=
                Nat.add_le_add_left
                  (Computational.Proofs.WordRAM.Session.SpkDrSimCombinators.sessOpTagBits_length_le_20
                    (.spqr .spqrBraidRecv) (fun _ h => nomatch h)) 1
              have hlenR :
                  ((((AOps).dom (.inr .spqrBraidRecv)).bitCodec ⟨trivial, trivial, trivial⟩).encode
                    (eRecvIn.eval ρ2)).length ≤ 2 ^ 20 + 64 + 865 := by
                change (aEnc ℓ Pt (.bytes 32) (eRecvIn.eval ρ2).1 ++
                  (BitCodec.encode (eRecvIn.eval ρ2).2.1 ++
                    aEnc ℓ Pt (.bytes 32) (eRecvIn.eval ρ2).2.2)).length ≤ 2 ^ 20 + 64 + 865
                rw [List.length_append, List.length_append, encode_bv_length]
                have hstLen : (aEnc ℓ Pt (.bytes 32) (eRecvIn.eval ρ2).1).length ≤ 2 ^ 20 := by
                  dsimp only [eRecvIn, ρ2, Expr.eval, Expr.v1, env_get_zero, env_get_succ]
                  cases qbVal
                  · exact htrInv.1
                  · exact htrInv.2.1
                have hsufLen : (aEnc ℓ Pt (.bytes 32) (eRecvIn.eval ρ2).2.2).length ≤ 865 := by
                  have h9 := aEnc_bytes_length ℓ Pt 32 (eRecvIn.eval ρ2).2.2
                  have hdrop : ((eRecvIn.eval ρ2).2.2).length ≤ 96 := by
                    have htk :
                        (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, (0#32, ent.1.2))).length ≤
                          96 :=
                      List.length_take_le 96 _
                    change ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg
                      (0#64, (0#32, ent.1.2))).drop 3).length ≤ 96
                    rw [List.length_drop]; omega
                  omega
                have _ := hentEnc
                omega
              dsimp only [spkOpDomSlope, spkOpQConst] at hqBound
              have hmul : 1024 * dynX ctx.A (wtSite wt)
                  (ctx.liftReE (Expr.op (O := AOps) (.inr .spqrBraidRecv) eRecvIn)) ρ2 ≤
                  97 * (21 + (2 ^ 20 + 64 + 865)) + 2 ^ 33 :=
                hop.trans (hqBound.trans (Nat.add_le_add_right
                  (Nat.mul_le_mul_left 97 (Nat.add_le_add htagR hlenR)) (2 ^ 33)))
              change dynX ctx.A (wtSite wt)
                (ctx.liftReE (Expr.op (O := AOps) (.inr .spqrBraidRecv) eRecvIn)) ρ2 ≤ 2 ^ 25
              omega

private def isPureComp {S : Sig} {O : Ops S} {ι₀ ι' : Type} {T₀ : OracleSpec ι₀}
    {T' : OracleSpec ι'} {I : Iface S T₀} (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Bool
  | _, _, .ret e => qFree tbl e
  | _, _, .bind c k => isPureComp tbl c && isPureComp tbl k
  | _, _, .ite b c d => qFree tbl b && isPureComp tbl c && isPureComp tbl d
  | _, _, _ => false

private theorem noQueriesC_liftReC_of_isPureComp
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) :
    ∀ {Γ : List (Ty ASig)} {t : Ty ASig} (c : Comp AOps (withAtomicSmp ctx.I₀) Γ t),
      isPureComp ctx.tbl c = true → noQueriesC (ctx.liftReC c) = true
  | _, _, .ret e, h => by
      rw [SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree e h]; rfl
  | _, _, .bind c k, h => by
      obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.mp h
      have hbind : ctx.liftReC (.bind c k) = .bind (ctx.liftReC c) (ctx.liftReC k) := rfl
      rw [hbind]; dsimp only [noQueriesC]
      rw [noQueriesC_liftReC_of_isPureComp ctx c hc,
        noQueriesC_liftReC_of_isPureComp ctx k hk]; rfl
  | _, _, .ite b c d, h => by
      obtain ⟨hbc, hd⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp hbc
      have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.ite b c d) =
          .ite b (liftC _ _ _ _ c) (liftC _ _ _ _ d) := by
        dsimp only [liftC, guardQ]; simp only [hb, ↓reduceIte]
      have hno := noSamp_of_eq_s1 ctx hl
        (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt
          ctx.hbad (.ite b c d))
      have hre : ctx.liftReC (.ite b c d) = .ite b (ctx.liftReC c) (ctx.liftReC d) := by
        dsimp only [SpkLiftCtx.liftReC]; exact liftRe_congr_s1 ctx hl _ hno
      rw [hre]; dsimp only [noQueriesC]
      rw [noQueriesC_liftReC_of_isPureComp ctx c hc,
        noQueriesC_liftReC_of_isPureComp ctx d hd]; rfl
  | _, _, .sample _ _, h | _, _, .query _ _, h | _, _, .caseOpt _ _ _, h
  | _, _, .caseSum _ _ _, h | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h
  | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h | _, _, .consumeFirstM _ _ _ _, h
  | _, _, .foldM _ _ _ _, h => Bool.noConfusion h

private theorem noQueriesC_drCrArmC
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (q : ℕ) :
    noQueriesC (ctx.liftReC
      (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (drCrArmC (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
            (I := coinE2EIface (coinOnlyIface ℓ Pt)) q
            (.fst (.v0 : Expr _ [.prod (e2eGsTy ℓ) .bool] _)) (.snd .v0))))) = true := by
  have h1 : qFree ctx.tbl
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam)
        (Expr.pair (.fst (.v0 : Expr _ [.prod (e2eGsTy ℓ) .bool] _)) (.snd .v0))) = true := rfl
  let tCrE : Ty (e2eSig ℓ) := .prod (e2eGsTy ℓ) .bool
  let Γ1 : List (Ty (e2eSig ℓ)) := [tCrE, tCrE]
  have hopRef : isOpFreeE
      (orE (e2eGsWin (.fst (.v0 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ1 _)))
        (orE (.not (e2eCorrAllowedE q (.fst .v0) (.snd .v0)))
          (orE (e2eInWindowE (.fst .v0) (.snd .v0))
            (.not (e2eCorrOKE (.fst .v0) (.snd .v0)))))) = true := by
    simp only [e2eCorrAllowedE, e2eInWindowE, e2eCorrOKE, e2eGsWin, e2eGsChall, e2eGsTrans,
      e2eGsEpoch, e2eRecPos, e2eRecComp, CryptoGames.SM.sendsInE, CryptoGames.SM.posSender,
      otherE, boolEq, orE, pGet, isOpFreeE, Expr.v0, Expr.v1]
    rfl
  have hopElse : isOpFreeE
      (Expr.pair (O := e2eOps ℓ zeroPqxdhPrims C K decT encT) (Γ := Γ1)
        (smRCorrE (stT := .base .ghostSt)
          (.some (pGet (e2eGsSt (.fst .v0)) (.snd .v0))))
        (e2eAfterCorrAllowedE (.fst .v0) (.snd .v0))) = true := by
    dsimp only [isOpFreeE]
    rw [isOpFreeE_e2eAfterCorrAllowedE _ _ rfl rfl]
    simp only [smRCorrE, pGet, e2eGsSt, isOpFreeE, Expr.v0]
    rfl
  have hqRef := ctx.qFree_of_pure _ (noPtEqE_liftExpr _)
    (spkPureOnlyE_liftExpr_of_isOpFreeE _ hopRef)
  have hqThen : qFree ctx.tbl
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (Γ := Γ1)
        (.pair (smRCorrE (stT := .base .ghostSt) .none) (.fst .v0))) = true := rfl
  have hqElse := ctx.qFree_of_pure _ (noPtEqE_liftExpr _)
    (spkPureOnlyE_liftExpr_of_isOpFreeE _ hopElse)
  apply noQueriesC_liftReC_of_isPureComp ctx
  dsimp only [drCrArmC, liftCompCoins, embedAtomicSmp, isPureComp]
  rw [h1, hqRef, hqThen, hqElse]; rfl

/-- Mode-generic `q`-free `wtSite` certificate for the full 5-arm `hop2StepTrackC` handler
(`wExS = 4 * n + 16 * ℓ + 775000000`, `0` `q`-term!). -/
theorem ok_hop2StepTrackC_wt
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll hctx.base.J_rs hctx.base.A)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (hrecv : Hop2RecvExprCerts hctx)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    {q qep k rem n : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hk : k < 16) (hrem : rem < q)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * n + 512 * ℓ + 2 ^ 24))
    (hqepFit : Fits w (qep + 2)) (hnFit : Fits w n)
    (t : (SessG ℓ).Domain) (ht : (BitCodec.encode t).length ≤ n)
    {P : Env [hop2HaltedStTy ℓ Pt, smQT] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2Reach ℓ w Pt q (rem + 1) (ρ.get .zero) ∧
      ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t) :
    (hop2LiftCtxWithWt hctx wt hwt).OK P
      (hop2StepTrackC C K Dh encPt encT decT lam M q qep k)
      (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Hop2Reach ℓ w Pt q rem v.2)
      (4 * n + 16 * ℓ + 775000000) := by
  let hctx' := hop2LiftCtxWithWt hctx wt hwt
  let done := q - (rem + 1)
  have hd : done < q := by dsimp only [done]; omega
  have hdone_succ : done + 1 = q - rem := by dsimp only [done]; omega
  have hqep1Fit : Fits w (qep + 1) := lt_of_le_of_lt (by omega) hqepFit
  have hqenc := valFitsW_smQT Pt hctx.base.hw64 hℓ hnFit t ht
  let Qcore : (Ty.prod (smRT GhostStT) (hop2HaltedStTy ℓ Pt)).denote → Prop :=
    fun v =>
      (∀ wire, v.1.1 = some wire → wire.length ≤ 3 * ℓ + 2 ^ 18) ∧
      (∀ g, v.1.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) ∧
      Hop2CoreInv ℓ Pt (done + 1) v.2
  let Bstep : ℕ := 4 * n + 16 * ℓ + 775000000
  suffices hmain : hctx'.OK P
      (hop2StepTrackC C K Dh encPt encT decT lam M q qep k)
      (fun _ v => Qcore v) Bstep by
    exact (ok_with_valFitsW hctx' hmain).conseq
      (fun _ h => h)
      (fun _ v _ ⟨⟨hsmFit, hstFit⟩, hsend, hcorr, hcore'⟩ => by
        rw [hdone_succ] at hcore'
        exact ⟨smRBits_length_le_spkSessRespCap hctx.base.hw192 t v.1 hsmFit hsend hcorr,
          hstFit, hcore'⟩)
      le_rfl
  unfold hop2StepTrackC
  refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseSum_any
    (P := P)
    (Qe := fun _ qv => qv = (e2eSessionCodec ℓ Pt).qenc t)
    (Q := fun _ v => Qcore v)
    (Be := 0) (Bbody := Bstep)
    hctx' .v1 _ _
    (hctx_ret_pure_wt_zero hctx wt hwt
      ((ok_var hctx.base (.succ .zero)).conseq (fun _ h => h)
        (fun ρ qv hp hqv => hqv.trans (hP ρ hp).2) le_rfl) rfl rfl)
    ?armTr ?rest1).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case armTr =>
    let tTrArg : Ty ASig := .prod .bool (.prod PlainT (.opt BV512))
    let P_tr : Env (tTrArg :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
      fun ρ1 => P (envTl ρ1) ∧ .inl (envHd ρ1) = (e2eSessionCodec ℓ Pt).qenc t
    let tTrIn : Ty ASig := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) tTrArg
    have h1 : hctx'.OK P_tr
        (.ret (.pair (stGs C K Dh encPt encT decT lam (hstBase C K Dh encPt encT decT lam .v1)) .v0))
        (fun _ x => Hop2GsCoreInv ℓ Pt done x.1) 0 :=
      hctx_ret_pure_wt_zero hctx wt hwt
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ1 x ⟨hp, _⟩ hx => by
            have hcore := (hP (envTl ρ1) hp).1.2
            rcases ρ1 with _ | ⟨_, _ | ⟨st0, _⟩⟩; rw [hx]; exact hcore.1) le_rfl) rfl rfl
    refine ok_bind_sub hctx' h1 (by dsimp only [Bstep]; omega) ?_
    rw [hM.embedCoin_eq, embedAtomicSmp_wk1Comp]
    let P_tr2 : Env (tTrIn :: tTrArg :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
      fun ρ2 => P_tr (envTl ρ2) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ2).1
    have htrPre_raw := hctx_to_wt_div hctx hfin wt hwt
      (hctx.of_noPtEqC
        (noPtEqC_embed_liftCompCoins_s1 hctx.base.I₀ (trPreE2EC C K encT decT qep))
        (ok_trPreE2EC (P := fun ρ0 : Env [tTrIn] => Hop2GsCoreInv ℓ Pt done (ρ0.get .zero).1)
          hctx.base hd h2qFit hqepFit
          (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0)))
    have htrPre0 : hctx'.OK
        (fun ρ0 : Env [tTrIn] => Hop2GsCoreInv ℓ Pt done (ρ0.get .zero).1)
        (embedAtomicSmp hctx.base.I₀
          (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
            (trPreE2EC C K encT decT qep)))
        (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 24) :=
      htrPre_raw.conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)
    have htrPre := ok_wk1Comp_s1 (P := fun x : tTrIn.denote => Hop2GsCoreInv ℓ Pt done x.1)
      (P' := P_tr2) hctx' htrPre0 (fun _ h => h.2)
    refine ok_bind_sub hctx' htrPre (by dsimp only [Bstep]; omega) ?_
    let tOptPre : Ty ASig :=
      .opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))
    let P_tr3 : Env (tOptPre :: tTrIn :: tTrArg :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
      fun ρ3 => P_tr2 (envTl ρ3) ∧ (∀ v, envHd ρ3 = some v → Hop2GsMidSendInv ℓ Pt done v.1)
    have hpack : hctx'.OK P_tr3 (.ret (.pair .v3 (.pair (.fst .v2) .v0)))
        (fun _ x => Hop2CoreInv ℓ Pt done x.1 ∧
          (∀ v, x.2.2 = some v → Hop2GsMidSendInv ℓ Pt done v.1)) 0 :=
      hctx_ret_pure_wt_zero hctx wt hwt
        ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
          (fun ρ3 x ⟨⟨⟨hp, _⟩, _⟩, hmid⟩ hx => by
            have hcore := (hP (envTl (envTl (envTl ρ3))) hp).1.2
            rcases ρ3 with _ | ⟨opt0, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩
            rw [hx]; exact ⟨hcore, hmid⟩) le_rfl) rfl rfl
    refine ok_bind_sub hctx' hpack (by dsimp only [Bstep]; omega) ?_
    exact (ok_wk1Comp_s1
      (P := fun x : (Ty.prod (hop2HaltedStTy ℓ Pt)
          (.prod .bool (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))))).denote =>
        Hop2CoreInv ℓ Pt done x.1 ∧ (∀ v, x.2.2 = some v → Hop2GsMidSendInv ℓ Pt done v.1))
      hctx'
      (ok_hop2SendAfterPreTrackC_wt hctx hfin hM hdr wt hwt false hd h2qFit h2q144
        (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
      (fun _ h => h.2)).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨hs, hc0, hcore'⟩ =>
        ⟨hs, (fun _ hg => by rw [hc0] at hg; exact nomatch hg), hcore'⟩)
      (by dsimp only [Bstep]; omega)
  case rest1 =>
    let tRest1 : Ty ASig :=
      .sum (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))
        (.sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool))
    let P_r1 : Env (tRest1 :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
      fun ρ1 => P (envTl ρ1) ∧ .inr (envHd ρ1) = (e2eSessionCodec ℓ Pt).qenc t
    refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseSum_any
      (P := P_r1)
      (Qe := fun _ qv => (.inr qv : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t)
      (Q := fun _ v => Qcore v)
      (Be := 0) (Bbody := Bstep)
      hctx' .v0 _ _
      (hctx_ret_pure_wt_zero hctx wt hwt
        ((ok_var hctx.base .zero).conseq (fun _ h => h)
          (fun ρ1 _ hp1 hqv => by rcases ρ1 with _ | ⟨r1, _⟩; subst hqv; exact hp1.2) le_rfl)
        rfl rfl)
      ?armCh ?rest2).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case armCh =>
      let tChArg : Ty ASig := .prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))
      let P_ch : Env (tChArg :: tRest1 :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
        fun ρ2 => P_r1 (envTl ρ2) ∧
          (.inr (.inl (envHd ρ2)) : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t
      let tChIn : Ty ASig := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) tChArg
      have h1 : hctx'.OK P_ch
          (.ret (.pair (stGs C K Dh encPt encT decT lam (hstBase C K Dh encPt encT decT lam .v2)) .v0))
          (fun _ x => Hop2GsCoreInv ℓ Pt done x.1) 0 :=
        hctx_ret_pure_wt_zero hctx wt hwt
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ2 x ⟨⟨hp, _⟩, _⟩ hx => by
              have hcore := (hP (envTl (envTl ρ2)) hp).1.2
              rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩; rw [hx]; exact hcore.1) le_rfl) rfl rfl
      refine ok_bind_sub hctx' h1 (by dsimp only [Bstep]; omega) ?_
      rw [hM.embedCoin_eq, embedAtomicSmp_wk1Comp]
      let P_ch2 : Env (tChIn :: tChArg :: tRest1 :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
        fun ρ3 => P_ch (envTl ρ3) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ3).1
      have hchPre_raw := hctx_to_wt_div hctx hfin wt hwt
        (hctx.of_noPtEqC
          (noPtEqC_embed_liftCompCoins_s1 hctx.base.I₀ (chPreE2EC C K encT decT qep))
          (ok_chPreE2EC (P := fun ρ0 : Env [tChIn] => Hop2GsCoreInv ℓ Pt done (ρ0.get .zero).1)
            hctx.base hd h2qFit hqepFit
            (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0)))
      have hchPre0 : hctx'.OK
          (fun ρ0 : Env [tChIn] => Hop2GsCoreInv ℓ Pt done (ρ0.get .zero).1)
          (embedAtomicSmp hctx.base.I₀
            (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
              (chPreE2EC C K encT decT qep)))
          (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 24) :=
        hchPre_raw.conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)
      have hchPre := ok_wk1Comp_s1 (P := fun x : tChIn.denote => Hop2GsCoreInv ℓ Pt done x.1)
        (P' := P_ch2) hctx' hchPre0 (fun _ h => h.2)
      refine ok_bind_sub hctx' hchPre (by dsimp only [Bstep]; omega) ?_
      let tOptPre : Ty ASig :=
        .opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))
      let P_ch3 : Env (tOptPre :: tChIn :: tChArg :: tRest1 :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
        fun ρ4 => P_ch2 (envTl ρ4) ∧ (∀ v, envHd ρ4 = some v → Hop2GsMidSendInv ℓ Pt done v.1)
      have hpack : hctx'.OK P_ch3 (.ret (.pair .v4 (.pair (.fst .v2) .v0)))
          (fun _ x => Hop2CoreInv ℓ Pt done x.1 ∧
            (∀ v, x.2.2 = some v → Hop2GsMidSendInv ℓ Pt done v.1)) 0 :=
        hctx_ret_pure_wt_zero hctx wt hwt
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ4 x ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, hmid⟩ hx => by
              have hcore := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1.2
              rcases ρ4 with _ | ⟨opt0, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩
              rw [hx]; exact ⟨hcore, hmid⟩) le_rfl) rfl rfl
      refine ok_bind_sub hctx' hpack (by dsimp only [Bstep]; omega) ?_
      exact (ok_wk1Comp_s1
        (P := fun x : (Ty.prod (hop2HaltedStTy ℓ Pt)
            (.prod .bool (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))))).denote =>
          Hop2CoreInv ℓ Pt done x.1 ∧ (∀ v, x.2.2 = some v → Hop2GsMidSendInv ℓ Pt done v.1))
        hctx'
        (ok_hop2SendAfterPreTrackC_wt hctx hfin hM hdr wt hwt true hd h2qFit h2q144
          (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
        (fun _ h => h.2)).conseq
        (fun _ h => h)
        (fun _ _ _ ⟨hs, hc0, hcore'⟩ =>
          ⟨hs, (fun _ hg => by rw [hc0] at hg; exact nomatch hg), hcore'⟩)
        (by dsimp only [Bstep]; omega)
    case rest2 =>
      let tRest2 : Ty ASig := .sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool)
      let P_r2 : Env (tRest2 :: tRest1 :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
        fun ρ2 => P_r1 (envTl ρ2) ∧
          (.inr (.inr (envHd ρ2)) : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t
      refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseSum_any
        (P := P_r2)
        (Qe := fun _ qv => (.inr (.inr qv) : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t)
        (Q := fun _ v => Qcore v)
        (Be := 0) (Bbody := Bstep)
        hctx' .v0 _ _
        (hctx_ret_pure_wt_zero hctx wt hwt
          ((ok_var hctx.base .zero).conseq (fun _ h => h)
            (fun ρ2 _ hp2 hqv => by rcases ρ2 with _ | ⟨r2, _⟩; subst hqv; exact hp2.2) le_rfl)
          rfl rfl)
        ?armDl ?rest3).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
      case armDl =>
        let tDlArg : Ty ASig := .prod .bool (B 32)
        let P_dl : Env (tDlArg :: tRest2 :: tRest1 :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
          fun ρ3 => P_r2 (envTl ρ3) ∧
            (.inr (.inr (.inl (envHd ρ3))) : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t
        have hfind0 := ok_findHonestWireIdxE (P := P_dl) hctx.base n hd h2qFit
          (lt_of_le_of_lt (by omega) hWireFit)
          (hstWires C K Dh encPt encT decT lam .v3) (.fst .v0) (.snd .v0)
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ3 ws ⟨⟨⟨hp, _⟩, _⟩, _⟩ hws => by
              have hw0 := (hP (envTl (envTl (envTl ρ3))) hp).1.2.2.2.2
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩
              rw [hws]; exact hw0) le_rfl)
          (ok_trivial20 hctx.base _ rfl rfl)
          ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
            (fun ρ3 c ⟨_, hdlEq⟩ hc0 => by
              rcases ρ3 with _ | ⟨⟨pB0, c0⟩, _⟩
              rw [hc0]; exact hqenc.2.1 pB0 c0 hdlEq.symm) le_rfl)
        have hfind : hctx'.OK P_dl
            (.ret (findHonestWireIdxE C K Dh encPt encT decT lam q
              (hstWires C K Dh encPt encT decT lam .v3) (.fst .v0) (.snd .v0)))
            (fun _ _ => True) 0 :=
          hctx_ret_pure_wt_zero hctx wt hwt hfind0
            (noPtEqE_findHonestWireIdxE q _ _ _ rfl rfl rfl) rfl
        let tDlIn : Ty ASig := .prod (hop2FullStTy ℓ Pt) tDlArg
        let P_dl1 : Env (.opt .nat :: tDlArg :: tRest2 :: tRest1 :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
          fun ρ4 => P_dl (envTl ρ4) ∧ True
        have hpack : hctx'.OK P_dl1
            (.ret (.pair (hstBase C K Dh encPt encT decT lam .v4) .v1))
            (fun _ x =>
              Hop2GsCoreInv ℓ Pt done x.1.2.1 ∧
              Hop2AuxCoreInv done x.1.2.2.1 ∧
              (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ n) 0 :=
          hctx_ret_pure_wt_zero hctx wt hwt
            ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
              (fun ρ4 x ⟨⟨⟨⟨hp, _⟩, _⟩, hdlEq⟩, _⟩ hx => by
                have hcore := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1.2
                rcases ρ4 with _ | ⟨_, _ | ⟨⟨pB0, c0⟩, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩
                rw [hx]
                exact ⟨hcore.1, hcore.2.1, hqenc.2.1 pB0 c0 hdlEq.symm⟩) le_rfl) rfl rfl
        let P_dl2 : Env (tDlIn :: .opt .nat :: tDlArg :: tRest2 :: tRest1 :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
          fun ρ5 => P_dl1 (envTl ρ5) ∧
            Hop2GsCoreInv ℓ Pt done (envHd ρ5).1.2.1 ∧
            Hop2AuxCoreInv done (envHd ρ5).1.2.2.1 ∧
            (aEnc ℓ Pt (.bytes 32) (envHd ρ5).2.2).length ≤ n
        have hdlArm := ok_wk1Comp_s1
          (P := fun x : tDlIn.denote =>
            Hop2GsCoreInv ℓ Pt done x.1.2.1 ∧
            Hop2AuxCoreInv done x.1.2.2.1 ∧
            (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ n)
          (P' := P_dl2) hctx'
          (ok_hop2DlArmC_wt hctx hfin hM hdr hrecv wt hwt n hd hk h2qFit h2q144 hWireFit
            (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
          (fun _ h => h.2)
        let tDlOut : Ty ASig := .prod (smRT GhostStT) (hop2FullStTy ℓ Pt)
        let P_dl3 : Env (tDlOut :: tDlIn :: .opt .nat :: tDlArg :: tRest2 :: tRest1 ::
            [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
          fun ρ6 => P_dl2 (envTl ρ6) ∧
            (envHd ρ6).1.1 = none ∧ (envHd ρ6).1.2.2 = none ∧
            Hop2GsCoreInv ℓ Pt (done + 1) (envHd ρ6).2.2.1 ∧
            Hop2AuxCoreInv (done + 1) (envHd ρ6).2.2.2.1
        have hkemDeliv : hctx'.base.OK P_dl3
            (.ret (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh)
              (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q
              (.fst .v3) .v2 (.fst (.snd (.fst .v0)))
              (hstTr C K Dh encPt encT decT lam .v6)))
            (fun _ tr' => Hop2TrCoreInv ℓ Pt (done + 1) tr') (2 ^ 25) :=
          ok_kemOnDeliverPostAtomicE_wt hctx.base wt hwt hd h2qFit _ _ _ _ rfl rfl rfl rfl
            (ok_trivial20 hctx.base _ rfl rfl)
            (ok_trivial20 hctx.base _ rfl rfl)
            (ok_trivial20 hctx.base _ rfl rfl)
            ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
              (fun ρ6 tr ⟨⟨⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ htr => by
                have htr0 := (hP (envTl (envTl (envTl (envTl (envTl (envTl ρ6)))))) hp).1.2.2.2.1
                rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩⟩⟩
                rw [htr]; exact htr0) le_rfl)
        have hret : hctx'.OK P_dl3
            (.ret (.pair (.fst .v0)
              (hstMk C K Dh encPt encT decT lam (.snd .v0)
                (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh)
                  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q
                  (.fst .v3) .v2 (.fst (.snd (.fst .v0)))
                  (hstTr C K Dh encPt encT decT lam .v6))
                (hstWires C K Dh encPt encT decT lam .v6))))
            (fun _ v => Qcore v) (2 ^ 25) :=
          hctx'.of_noPtEqC
            (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
              dsimp only [hstMk, noPtEqC, noPtEqE]
              rw [noPtEqE_kemOnDeliverPostAtomicE q _ _ _ _ rfl rfl rfl rfl]; rfl)
            ((hctx'.base.ok_pairE (.fst .v0) _
              (ctx_ret_pure_wt_zero hctx.base wt hwt (ok_eval20 hctx.base _ rfl rfl) rfl rfl)
              (hctx'.base.ok_pairE (.snd .v0) _
                (ctx_ret_pure_wt_zero hctx.base wt hwt (ok_eval20 hctx.base _ rfl rfl) rfl rfl)
                (hctx'.base.ok_pairE _ _ hkemDeliv
                  (ctx_ret_pure_wt_zero hctx.base wt hwt
                    (ok_eval20 hctx.base _ rfl rfl) rfl rfl)))).conseq
              (fun _ h => h)
              (fun ρ6 out hp6 ⟨hsm, hbase, htr', hwires⟩ => by
                obtain ⟨⟨⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩, _⟩, hs1, hs2, hgs', haux'⟩ := hp6
                have hw0 := (hP (envTl (envTl (envTl (envTl (envTl (envTl ρ6)))))) hp).1.2.2.2.2
                rcases ρ6 with _ | ⟨dlo, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩⟩⟩
                refine ⟨?_, ?_, ?_, ?_, htr', ?_⟩
                · intro _ hw; rw [hsm] at hw; dsimp [Expr.eval, Expr.v0, Env.get, envHd] at hs1 hw
                  rw [hs1] at hw; exact nomatch hw
                · intro _ hg; rw [hsm] at hg; dsimp [Expr.eval, Expr.v0, Env.get, envHd] at hs2 hg
                  rw [hs2] at hg; exact nomatch hg
                · rw [hbase]; exact hgs'
                · rw [hbase]; exact haux'
                · rw [hwires]; exact hop2WiresCoreInv_mono (Nat.le_succ done) hw0)
              (by omega))
        exact (hctx'.ok_bind hfind (hctx'.ok_bind hpack (hctx'.ok_bind hdlArm hret))).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bstep]; omega)
      case rest3 =>
        let tRest3 : Ty ASig := .sum (.prod .bool (B 32)) .bool
        let P_r3 : Env (tRest3 :: tRest2 :: tRest1 :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
          fun ρ3 => P_r2 (envTl ρ3) ∧
            (.inr (.inr (.inr (envHd ρ3))) : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t
        refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt.ok_caseSum_any
          (P := P_r3)
          (Qe := fun _ qv => (.inr (.inr (.inr qv)) : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t)
          (Q := fun _ v => Qcore v)
          (Be := 0) (Bbody := Bstep)
          hctx' .v0 _ _
          (hctx_ret_pure_wt_zero hctx wt hwt
            ((ok_var hctx.base .zero).conseq (fun _ h => h)
              (fun ρ3 _ hp3 hqv => by rcases ρ3 with _ | ⟨r3, _⟩; subst hqv; exact hp3.2) le_rfl)
            rfl rfl)
          ?armIj ?armCr).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
        case armIj =>
          let tIjArg : Ty ASig := .prod .bool (B 32)
          let P_ij : Env (tIjArg :: tRest3 :: tRest2 :: tRest1 :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
            fun ρ4 => P_r3 (envTl ρ4) ∧
              (.inr (.inr (.inr (.inl (envHd ρ4)))) : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t
          let tIjIn : Ty ASig := .prod (hop2FullStTy ℓ Pt) tIjArg
          have hpack : hctx'.OK P_ij
              (.ret (.pair (hstBase C K Dh encPt encT decT lam .v4) .v0))
              (fun _ x =>
                Hop2GsCoreInv ℓ Pt done x.1.2.1 ∧
                Hop2AuxCoreInv done x.1.2.2.1 ∧
                (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ n) 0 :=
            hctx_ret_pure_wt_zero hctx wt hwt
              ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
                (fun ρ4 x ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, hijEq⟩ hx => by
                  have hcore := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1.2
                  rcases ρ4 with _ | ⟨⟨pB0, c0⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩
                  rw [hx]
                  exact ⟨hcore.1, hcore.2.1, hqenc.2.2 pB0 c0 hijEq.symm⟩) le_rfl) rfl rfl
          let P_ij2 : Env (tIjIn :: tIjArg :: tRest3 :: tRest2 :: tRest1 ::
              [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
            fun ρ5 => P_ij (envTl ρ5) ∧
              Hop2GsCoreInv ℓ Pt done (envHd ρ5).1.2.1 ∧
              Hop2AuxCoreInv done (envHd ρ5).1.2.2.1 ∧
              (aEnc ℓ Pt (.bytes 32) (envHd ρ5).2.2).length ≤ n
          have hijArm := ok_wk1Comp_s1
            (P := fun x : tIjIn.denote =>
              Hop2GsCoreInv ℓ Pt done x.1.2.1 ∧
              Hop2AuxCoreInv done x.1.2.2.1 ∧
              (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ n)
            (P' := P_ij2) hctx'
            (ok_hop2IjArmC_wt hctx hfin hM hdr hrecv wt hwt n hd hk h2qFit h2q144 hWireFit hqep1Fit
              (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
            (fun _ h => h.2)
          let tIjOut : Ty ASig := .prod (smRT GhostStT) (hop2FullStTy ℓ Pt)
          let P_ij3 : Env (tIjOut :: tIjIn :: tIjArg :: tRest3 :: tRest2 :: tRest1 ::
              [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
            fun ρ6 => P_ij2 (envTl ρ6) ∧
              (envHd ρ6).1.1 = none ∧ (envHd ρ6).1.2.2 = none ∧
              Hop2GsCoreInv ℓ Pt (done + 1) (envHd ρ6).2.2.1 ∧
              Hop2AuxCoreInv (done + 1) (envHd ρ6).2.2.2.1
          have hret : hctx'.OK P_ij3
              (.ret (.pair (.fst .v0)
                (.pair (.snd .v0) (hstSessionTr C K Dh encPt encT decT lam .v6))))
              (fun _ v => Qcore v) 0 :=
            hctx_ret_pure_wt_zero hctx wt hwt
              ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
                (fun ρ6 out ⟨⟨⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩, _⟩, hs1, hs2, hgs', haux'⟩ hout => by
                  have hcore := (hP (envTl (envTl (envTl (envTl (envTl (envTl ρ6)))))) hp).1.2
                  rcases ρ6 with _ | ⟨ijo, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩⟩⟩
                  rw [hout]
                  refine ⟨?_, ?_, hgs', haux',
                    hop2TrCoreInv_mono (Nat.le_succ done) hcore.2.2.1,
                    hop2WiresCoreInv_mono (Nat.le_succ done) hcore.2.2.2⟩
                  · intro _ hw; dsimp [Expr.eval, Expr.v0, Env.get, envHd] at hs1 hw
                    rw [hs1] at hw; exact nomatch hw
                  · intro _ hg; dsimp [Expr.eval, Expr.v0, Env.get, envHd] at hs2 hg
                    rw [hs2] at hg; exact nomatch hg) le_rfl) rfl rfl
          exact (hctx'.ok_bind hpack (hctx'.ok_bind hijArm hret)).conseq
            (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bstep]; omega)
        case armCr =>
          let P_cr : Env (.bool :: tRest3 :: tRest2 :: tRest1 :: [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
            fun ρ4 => P_r3 (envTl ρ4) ∧
              (.inr (.inr (.inr (.inr (envHd ρ4)))) : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t
          let tCrIn : Ty ASig := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool
          have hpack : hctx'.OK P_cr
              (.ret (.pair (stGs C K Dh encPt encT decT lam
                (hstBase C K Dh encPt encT decT lam .v4)) .v0))
              (fun _ x => Hop2GsCoreInv ℓ Pt done x.1) 0 :=
            hctx_ret_pure_wt_zero hctx wt hwt
              ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
                (fun ρ4 x ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩ hx => by
                  have hcore := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1.2
                  rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩
                  rw [hx]; exact hcore.1) le_rfl) rfl rfl
          rw [hM.embedCoin_eq, embedAtomicSmp_wk1Comp]
          let P_cr2 : Env (tCrIn :: .bool :: tRest3 :: tRest2 :: tRest1 ::
              [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
            fun ρ5 => P_cr (envTl ρ5) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ5).1
          have hcr0 : hctx'.OK
              (fun ρ0 : Env [tCrIn] => Hop2GsCoreInv ℓ Pt done (ρ0.get .zero).1)
              (embedAtomicSmp hctx.base.I₀
                (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                  (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
                  (drCrArmC (Γ := [(e2eGsTy ℓ).prod .bool]) q (.fst .v0) (.snd .v0))))
              (fun _ out =>
                out.1.1 = none ∧
                (∀ g, out.1.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) ∧
                Hop2GsCoreInv ℓ Pt (done + 1) out.2) 0 :=
            hctx'.of_noPtEqC (noPtEqC_embed_liftCompCoins_s1 hctx.base.I₀ _)
              (ctx_to_wt_zero hctx.base wt hwt
                (ok_drCrArmC hctx.base hd h2qFit
                  (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
                (noQueriesC_drCrArmC hctx.base q))
          have hcr := ok_wk1Comp_s1 (P := fun x : tCrIn.denote => Hop2GsCoreInv ℓ Pt done x.1)
            (P' := P_cr2) hctx' hcr0 (fun _ h => h.2)
          let tCrOut : Ty ASig := .prod (smRT GhostStT) (liftTy (Pt := Pt) (e2eGsTy ℓ))
          let P_cr3 : Env (tCrOut :: tCrIn :: .bool :: tRest3 :: tRest2 :: tRest1 ::
              [hop2HaltedStTy ℓ Pt, smQT]) → Prop :=
            fun ρ6 => P_cr2 (envTl ρ6) ∧
              (envHd ρ6).1.1 = none ∧
              (∀ g, (envHd ρ6).1.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) ∧
              Hop2GsCoreInv ℓ Pt (done + 1) (envHd ρ6).2
          have hret : hctx'.OK P_cr3
              (.ret (.pair (.fst .v0)
                (let base6 := hstBase C K Dh encPt encT decT lam .v6
                 .pair
                   (stMk C K Dh encPt encT decT lam
                     (stS C K Dh encPt encT decT lam base6)
                     (.snd .v0)
                     (stAux C K Dh encPt encT decT lam base6)
                     (stChall C K Dh encPt encT decT lam base6))
                   (hstSessionTr C K Dh encPt encT decT lam .v6))))
              (fun _ v => Qcore v) 0 :=
            hctx_ret_pure_wt_zero hctx wt hwt
              ((ok_eval20 hctx.base _ rfl rfl).conseq (fun _ h => h)
                (fun ρ6 out ⟨⟨⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩, _⟩, hs1, hcorr, hgs'⟩ hout => by
                  have hcore := (hP (envTl (envTl (envTl (envTl (envTl (envTl ρ6)))))) hp).1.2
                  rcases ρ6 with _ | ⟨cro, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩⟩⟩
                  rw [hout]
                  refine ⟨?_, hcorr, hgs',
                    hop2AuxCoreInv_mono (Nat.le_succ done) hcore.2.1,
                    hop2TrCoreInv_mono (Nat.le_succ done) hcore.2.2.1,
                    hop2WiresCoreInv_mono (Nat.le_succ done) hcore.2.2.2⟩
                  intro _ hw; dsimp [Expr.eval, Expr.v0, Env.get, envHd] at hs1 hw
                  rw [hs1] at hw; exact nomatch hw) le_rfl) rfl rfl
          exact (hctx'.ok_bind hpack (hctx'.ok_bind hcr hret)).conseq
            (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bstep]; omega)

end Hop2StepTrackWt

/-! ## §4. Explicit `Hop2Reach`-Refined Runtime Bounds, Extra-Word Witnesses, & Closed S1 Specs -/

section ExplicitAndClosedS1

private def noIdPairLetE_s1 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr O Γ t → Bool
  | _, _, .pair a b => noIdPairLetE_s1 a && noIdPairLetE_s1 b
  | _, _, .fst a => noIdPairLetE_s1 a
  | _, _, .letE a b => (patchIdPairExpr a).isNone && noIdPairLetE_s1 a && noIdPairLetE_s1 b
  | _, _, _ => true

private theorem instDynExpr_patchIdsInExpr_of_noIdPairLet_s1 {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ t) (h : noIdPairLetE_s1 e = true) :
    instDynExpr L idA idB (patchIdsInExpr e) = e := by
  induction e with
  | pair a b iha ihb =>
      simp only [noIdPairLetE_s1, Bool.and_eq_true] at h
      simp only [patchIdsInExpr, instDynExpr, iha h.1, ihb h.2]
  | fst a iha =>
      simp only [noIdPairLetE_s1] at h
      simp only [patchIdsInExpr, instDynExpr, iha h]
  | letE a b iha ihb =>
      simp only [noIdPairLetE_s1, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      simp only [patchIdsInExpr, h.1.1, instDynExpr, iha h.1.2, ihb h.2]
  | _ => exact instDynExpr_liftStaticE L idA idB _

private theorem instDynComp_patch_hop2InitBodyTrackC_s1 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitBodyTrackC, drawBoolCoin, draw256Coin, atomicDraw256, liftTy, stMk, hstMk,
      hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE, eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet, idKeyPairLitE, idKeyLitE,
      liftExpr, renExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      wk1Expr, patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_s1 _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }

private theorem instDynComp_patch_hop2InitPrfTrackC_s1 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitPrfTrackC, compCoinToPrf, wk1Comp, renComp, drawBoolCoin, draw256Coin,
      atomicDraw256, liftTy, hop2InitBodyTrackC, stMk, hstMk, hop2InitGsE2EE, hop2InitAliceE2EE,
      initFixedSpkBobE, eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      idKeyPairLitE, idKeyLitE, liftExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      wk1Expr, Comp.renameM, renExpr, patchIdsInComp, patchIdsInExpr,
      patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_s1 _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }

private theorem noLIdsE_liftStaticE_s1 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      noLIdsE (liftStaticE e) = true
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a
  | _, _, .op _ a => noLIdsE_liftStaticE_s1 a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b =>
      Bool.and_eq_true_iff.mpr ⟨noLIdsE_liftStaticE_s1 a, noLIdsE_liftStaticE_s1 b⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c =>
      Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨noLIdsE_liftStaticE_s1 a, noLIdsE_liftStaticE_s1 b⟩,
         noLIdsE_liftStaticE_s1 c⟩

private theorem patchIdsInExpr_ind_s1 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (PE : ∀ {Γ t}, Expr (dynExtOps O) Γ t → Prop)
    (hStaticE : ∀ {Γ t} (e : Expr O Γ t), PE (liftStaticE e))
    (hPair : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) Γ b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.pair ea eb))
    (hFst : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ (.prod a b)),
      noLIdsE ea = true → PE ea → PE (.fst ea))
    (hLet : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) (a :: Γ) b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.letE ea eb))
    (hIds : ∀ {Γ}, PE (Γ := Γ) (.pair (dynIdKeyE false) (dynIdKeyE true))) :
    ∀ {Γ t} (e₀ : Expr O Γ t), PE (patchIdsInExpr e₀)
  | _, _, .pair a b =>
      hPair _ _ (noLIdsE_patchIdsInExpr a) (noLIdsE_patchIdsInExpr b)
        (patchIdsInExpr_ind_s1 PE hStaticE hPair hFst hLet hIds a)
        (patchIdsInExpr_ind_s1 PE hStaticE hPair hFst hLet hIds b)
  | _, _, .fst a =>
      hFst _ (noLIdsE_patchIdsInExpr a)
        (patchIdsInExpr_ind_s1 PE hStaticE hPair hFst hLet hIds a)
  | _, _, .letE a b => by
      dsimp only [patchIdsInExpr]
      cases hp : patchIdPairExpr a with
      | none =>
          exact hLet _ _ (noLIdsE_patchIdsInExpr a) (noLIdsE_patchIdsInExpr b)
            (patchIdsInExpr_ind_s1 PE hStaticE hPair hFst hLet hIds a)
            (patchIdsInExpr_ind_s1 PE hStaticE hPair hFst hLet hIds b)
      | some _ =>
          cases a with
          | pair p restE =>
              cases p with
              | pair _ _ =>
                  dsimp only [patchIdPairExpr, patchIdPairFst] at hp
                  unfold patchIdPairBound at hp
                  split at hp
                  · cases hp
                    exact hLet _ _
                      (Bool.and_eq_true_iff.mpr ⟨rfl, noLIdsE_liftStaticE_s1 restE⟩)
                      (noLIdsE_liftStaticE_s1 b)
                      (hPair _ _ rfl (noLIdsE_liftStaticE_s1 restE) hIds (hStaticE restE))
                      (hStaticE b)
                  · cases hp
              | _ => cases hp
          | _ => cases hp
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil
  | _, _, .mulK _ _ | _, _, .divK _ _ | _, _, .modK _ _ | _, _, .not _ | _, _, .snd _
  | _, _, .inl _ | _, _, .inr _ | _, _, .some _ | _, _, .len _ | _, _, .tconst _ | _, _, .op _ _
  | _, _, .add _ _ | _, _, .sub _ _ | _, _, .lt _ _ | _, _, .eqN _ _ | _, _, .and _ _
  | _, _, .cons _ _ | _, _, .take _ _ | _, _, .appendL _ _ _ | _, _, .findB _ _ _
  | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .tget _ _ | _, _, .ite _ _ _
  | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .foldrB _ _ _ _ | _, _, .tset _ _ _ =>
      hStaticE _

private theorem patchIdsInComp_ind_s1 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (PE : ∀ {Γ t}, Expr (dynExtOps O) Γ t → Prop)
    (PC : ∀ {Γ t}, Comp (dynExtOps O) I Γ t → Prop)
    (hStaticE : ∀ {Γ t} (e : Expr O Γ t), PE (liftStaticE e))
    (hPair : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) Γ b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.pair ea eb))
    (hFst : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ (.prod a b)),
      noLIdsE ea = true → PE ea → PE (.fst ea))
    (hLet : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) (a :: Γ) b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.letE ea eb))
    (hIds : ∀ {Γ}, PE (Γ := Γ) (.pair (dynIdKeyE false) (dynIdKeyE true)))
    (hStaticC : ∀ {Γ t} (c : Comp O I Γ t), PC (liftStaticC c))
    (hRet : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t), PE e → PC (.ret e))
    (hBind : ∀ {Γ a b} (c : Comp (dynExtOps O) I Γ a) (k : Comp (dynExtOps O) I (a :: Γ) b),
      PC c → PC k → PC (.bind c k)) :
    ∀ {Γ t} (c₀ : Comp O I Γ t), PC (patchIdsInComp c₀)
  | _, _, .ret e₀ => hRet _ (patchIdsInExpr_ind_s1 PE hStaticE hPair hFst hLet hIds e₀)
  | _, _, .bind c₁ c₂ =>
      hBind _ _
        (patchIdsInComp_ind_s1 PE PC hStaticE hPair hFst hLet hIds hStaticC hRet hBind c₁)
        (patchIdsInComp_ind_s1 PE PC hStaticE hPair hFst hLet hIds hStaticC hRet hBind c₂)
  | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .sample _ _
  | _, _, .query _ _ | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ =>
      hStaticC _

private theorem elimDyn_liftC_patchIdsInComp_wireEval_eq_s1 {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ι₀ ι₁ : Type}
    {T₀ : OracleSpec ι₀} {T₁ : OracleSpec ι₁}
    (I₀ : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T₁)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T₁)
    (hPure : ∀ p : AtomicPureOp,
      qFree tbl ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (stbl : SampQTbl (withAtomicSmp I₀) T₁)
    (hbad : ∀ s : (withAtomicSmp I₀).smp.Samp, isSamplePt s = true → (stbl s).isSome = true)
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (idA idB : IdentityKey) :
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let hnoC : ∀ {Δ u} (x : Comp _ (withAtomicSmp I₀) Δ u),
        noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl x) = true :=
      fun x => noSamp_liftC_local _ Emb tbl stbl isSamplePt hbad x
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I₀) Γ t)
      (ρ : Env Γ),
      wireEval
        (reSampC f (dropSamplePtC
          (liftC (withAtomicSmp I₀) Emb tbl stbl (elimDynComp L (patchIdsInComp c₀)))
          (hnoC _)))
        (appendEnv ρ (.cons (idA, idB) .nil)) =
      wireEval
        (reSampC f (dropSamplePtC
          (liftC (withAtomicSmp I₀) Emb tbl stbl (instDynComp L idA idB (patchIdsInComp c₀)))
          (hnoC _)))
        ρ := by
  intro L hnoC
  let J_pt := withOpQ (withAtomicSmp I₀) Emb tbl stbl
  let J_rs := reSampI (withBaseSmp J_pt) f
  let lReC : ∀ {Δ u}, Comp _ (withAtomicSmp I₀) Δ u → Comp _ J_rs Δ u :=
    fun c => reSampC f (dropSamplePtC (J := J_pt)
      (liftC (withAtomicSmp I₀) Emb tbl stbl c) (hnoC c))
  have hlReC_ren : ∀ {Δ Θ u} (c : Comp _ (withAtomicSmp I₀) Δ u)
      (ξ : ∀ ⦃r⦄, Var Δ r → Var Θ r),
      lReC (c.renameM ξ) = (lReC c).renameM ξ := fun c ξ => by
    dsimp only [lReC]
    have h1 := liftC_renameM_eq (withAtomicSmp I₀) Emb tbl stbl c ξ
    generalize hnoC (c.renameM ξ) = p
    revert p; rw [h1]; intro p
    exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J_pt) _ (hnoC c) ξ p)).trans
      (reSampC_renameM_eq f _ ξ)
  have hStaticC : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp _ (withAtomicSmp I₀) Γ t) (ρ : Env Γ),
      wireEval (lReC (elimDynComp L (liftStaticC c)))
        (appendEnv ρ (.cons (idA, idB) .nil)) =
      wireEval (lReC (instDynComp L idA idB (liftStaticC c))) ρ := by
    intro Γ t c ρ
    rw [elimDynComp_liftStaticC, instDynComp_liftStaticC, hlReC_ren]
    exact wireEval_renameM _ _ _ _ fun _ v =>
      appendEnv_get_wkBotVar (u := IdsT ℓ Pt) ρ (idA, idB) v
  have hQFreeBase : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t)
      (ρ : Env Γ),
      qFree tbl (instDynExpr L idA idB e) = true →
      wireEval (lReC (.ret (elimDynExpr L e))) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (lReC (.ret (instDynExpr L idA idB e))) ρ := by
    intro Γ t e ρ hqf
    have hqfe : qFree tbl (elimDynExpr L e) = true := by
      rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]; exact hqf
    have hli : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (instDynExpr L idA idB e)) =
        .ret (instDynExpr L idA idB e) :=
      liftE_of_qFree_local (withAtomicSmp I₀) Emb tbl stbl _ hqf
    have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L e)) =
        .ret (elimDynExpr L e) :=
      liftE_of_qFree_local (withAtomicSmp I₀) Emb tbl stbl _ hqfe
    have hce : lReC (.ret (elimDynExpr L e)) = .ret (elimDynExpr L e) := by
      dsimp only [lReC]
      generalize hnoC (.ret (elimDynExpr L e)) = p; revert p; rw [hle]; intro; rfl
    have hci : lReC (.ret (instDynExpr L idA idB e)) = .ret (instDynExpr L idA idB e) := by
      dsimp only [lReC]
      generalize hnoC (.ret (instDynExpr L idA idB e)) = p; revert p; rw [hli]; intro; rfl
    rw [hce, hci]
    exact congrArg pure (elimDynExpr_eval L idA idB e ρ)
  let PE : ∀ {Γ t},
      Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t → Prop :=
    fun e => ∀ ρ,
      wireEval (lReC (.ret (elimDynExpr L e))) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (lReC (.ret (instDynExpr L idA idB e))) ρ
  let PC : ∀ {Γ t},
      Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
        (withAtomicSmp I₀) Γ t → Prop :=
    fun c => ∀ ρ,
      wireEval (lReC (elimDynComp L c)) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (lReC (instDynComp L idA idB c)) ρ
  intro Γ t c₀
  exact patchIdsInComp_ind_s1 PE PC
    (fun e ρ => hStaticC (.ret e) ρ)
    (fun ae be _ _ iha ihb ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.pair ae be)) = true
      · exact hQFreeBase (.pair ae be) ρ hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.pair ae be)) = false := by
          rw [qFree_elimDynExpr_eq L tbl hPure idA idB (.pair ae be)]; exact hqf
        have hli : liftC (withAtomicSmp I₀) Emb tbl stbl
            (.ret (instDynExpr L idA idB (.pair ae be))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB ae))
              (.bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB be)).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [instDynExpr] at hqf
          dsimp only [liftC, instDynExpr, liftE, guardQ]
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L (.pair ae be))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L ae))
              (.bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L be)).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [elimDynExpr] at hqfe
          dsimp only [liftC, elimDynExpr, liftE, guardQ]
          simp only [hqfe, Bool.false_eq_true, ↓reduceIte]
        have hce : lReC (.ret (elimDynExpr L (.pair ae be))) =
            .bind (lReC (.ret (elimDynExpr L ae)))
              (.bind (lReC (.ret (elimDynExpr L be))).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (elimDynExpr L (.pair ae be))) = p; revert p; rw [hle]; intro
          dsimp only [dropSamplePtC, reSampC, Comp.wk1]
          congr 1; congr 1
          exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J_pt) _ _ _ _)).trans
            (reSampC_renameM_eq f _ _)
        have hci : lReC (.ret (instDynExpr L idA idB (.pair ae be))) =
            .bind (lReC (.ret (instDynExpr L idA idB ae)))
              (.bind (lReC (.ret (instDynExpr L idA idB be))).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (instDynExpr L idA idB (.pair ae be))) = p; revert p; rw [hli]
          intro
          dsimp only [dropSamplePtC, reSampC, Comp.wk1]
          congr 1; congr 1
          exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J_pt) _ _ _ _)).trans
            (reSampC_renameM_eq f _ _)
        rw [hce, hci]
        dsimp only [wireEval]
        rw [iha ρ]
        refine bind_congr fun va => ?_
        have hξe : ∀ ⦃r⦄ (vr : Var (_ ++ [IdsT ℓ Pt]) r),
            (Env.cons va (appendEnv ρ (.cons (idA, idB) .nil))).get (.succ vr) =
              (appendEnv ρ (.cons (idA, idB) .nil)).get vr := fun _ _ => rfl
        have hξi : ∀ ⦃r⦄ (vr : Var _ r),
            (Env.cons va ρ).get (.succ vr) = ρ.get vr := fun _ _ => rfl
        rw [(wireEval_renameM _ _ _ _ hξe).trans ((ihb ρ).trans (wireEval_renameM _ _ _ _ hξi).symm)]
        exact bind_congr fun _ => rfl)
    (fun ea _ iha ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.fst ea)) = true
      · exact hQFreeBase (.fst ea) ρ hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.fst ea)) = false := by
          rw [qFree_elimDynExpr_eq L tbl hPure idA idB (.fst ea)]; exact hqf
        have hli : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (instDynExpr L idA idB (.fst ea))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB ea))
              (.ret (.fst (.var .zero))) := by
          dsimp only [instDynExpr] at hqf
          dsimp only [liftC, instDynExpr, liftE, guardQ]
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L (.fst ea))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L ea))
              (.ret (.fst (.var .zero))) := by
          dsimp only [elimDynExpr] at hqfe
          dsimp only [liftC, elimDynExpr, liftE, guardQ]
          simp only [hqfe, Bool.false_eq_true, ↓reduceIte]
        have hce : lReC (.ret (elimDynExpr L (.fst ea))) =
            .bind (lReC (.ret (elimDynExpr L ea))) (.ret (.fst (.var .zero))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (elimDynExpr L (.fst ea))) = p; revert p; rw [hle]; intro; rfl
        have hci : lReC (.ret (instDynExpr L idA idB (.fst ea))) =
            .bind (lReC (.ret (instDynExpr L idA idB ea))) (.ret (.fst (.var .zero))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (instDynExpr L idA idB (.fst ea))) = p; revert p; rw [hli]
          intro; rfl
        rw [hce, hci]
        dsimp only [wireEval]; rw [iha ρ]
        exact bind_congr fun _ => rfl)
    (fun ea eb _ _ iha ihb ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.letE ea eb)) = true
      · exact hQFreeBase (.letE ea eb) ρ hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.letE ea eb)) = false := by
          rw [qFree_elimDynExpr_eq L tbl hPure idA idB (.letE ea eb)]; exact hqf
        have hli : liftC (withAtomicSmp I₀) Emb tbl stbl
            (.ret (instDynExpr L idA idB (.letE ea eb))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB ea))
              (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB eb)) := by
          dsimp only [instDynExpr] at hqf
          dsimp only [liftC, instDynExpr, liftE, guardQ]
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L (.letE ea eb))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L ea))
              (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L eb)) := by
          dsimp only [elimDynExpr] at hqfe
          dsimp only [liftC, elimDynExpr, liftE, guardQ]
          simp only [hqfe, Bool.false_eq_true, ↓reduceIte]
        have hce : lReC (.ret (elimDynExpr L (.letE ea eb))) =
            .bind (lReC (.ret (elimDynExpr L ea))) (lReC (.ret (elimDynExpr L eb))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (elimDynExpr L (.letE ea eb))) = p; revert p; rw [hle]; intro; rfl
        have hci : lReC (.ret (instDynExpr L idA idB (.letE ea eb))) =
            .bind (lReC (.ret (instDynExpr L idA idB ea)))
              (lReC (.ret (instDynExpr L idA idB eb))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (instDynExpr L idA idB (.letE ea eb))) = p; revert p; rw [hli]
          intro; rfl
        rw [hce, hci]
        dsimp only [wireEval]; rw [iha ρ]; exact bind_congr fun x => ihb (.cons x ρ))
    (fun {Γ₀} ρ => by
      have hIdsQ : qFree tbl (instDynExpr (Γ := Γ₀) L idA idB
          (.pair (dynIdKeyE false) (dynIdKeyE true))) = true := by
        dsimp only [instDynExpr, dynIdKeyE, qFree]
        rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure,
          L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure]
        rfl
      exact hQFreeBase _ ρ hIdsQ)
    (fun c ρ => hStaticC c ρ)
    (fun _ h => h)
    (fun _ _ ihc ihk ρ => by
      dsimp only [elimDynComp, instDynComp, lReC, liftC, dropSamplePtC, reSampC, wireEval]
      rw [ihc ρ]; exact bind_congr fun x => ihk (.cons x ρ))
    c₀

private theorem wireEval_dynPatchInit_eq_s1 {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ι₀ ι₁ : Type}
    {T₀ : OracleSpec ι₀} {T₁ : OracleSpec ι₁}
    (I₀ : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T₁)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T₁)
    (hPure : ∀ p : AtomicPureOp,
      qFree tbl ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (stbl : SampQTbl (withAtomicSmp I₀) T₁)
    (hbad : ∀ s : (withAtomicSmp I₀).smp.Samp, isSamplePt s = true → (stbl s).isSome = true)
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp I₀) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (init₁ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp I₀) [rIn] (.prod .unit R₀.σ))
    (idA' idB' : IdentityKey) (x₀ : rIn.denote)
    (hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
      (patchIdsInComp R₀.init) = init₁)
    (hnoDyn : noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).init) = true)
    (hnoStat : noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl init₁) = true) :
    wireEval
      (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp I₀) Emb tbl stbl
          (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).init)
        hnoDyn))
      (.cons ((idA', idB'), x₀) .nil) =
    wireEval
      (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp I₀) Emb tbl stbl init₁)
        hnoStat))
      (.cons x₀ .nil) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have htr := elimDyn_liftC_patchIdsInComp_wireEval_eq_s1 I₀ Emb tbl hPure stbl hbad f
    idA' idB' R₀.init (.cons x₀ .nil)
  rw [hInst] at htr
  let hno0 := noSamp_liftC_local (withAtomicSmp I₀) Emb tbl stbl isSamplePt hbad
    (elimDynComp L (patchIdsInComp R₀.init))
  let ce := reSampC f (dropSamplePtC
    (liftC (withAtomicSmp I₀) Emb tbl stbl (elimDynComp L (patchIdsInComp R₀.init))) hno0)
  let ren2₀ : ∀ ⦃u⦄, Var [rIn, IdsT ℓ Pt] u → Var [rIn, IdsT ℓ Pt, .prod (IdsT ℓ Pt) rIn] u :=
    ren2 (Γ := [.prod (IdsT ℓ Pt) rIn])
  have hren2 : ∀ {p}, reSampC f (dropSamplePtC
      (liftC (withAtomicSmp I₀) Emb tbl stbl
        ((elimDynComp L (patchIdsInComp R₀.init)).renameM ren2₀)) p) =
      ce.renameM ren2₀ := by
    intro p
    have h1 := liftC_renameM_eq (withAtomicSmp I₀) Emb tbl stbl
      (elimDynComp L (patchIdsInComp R₀.init)) ren2₀
    revert p; rw [h1]; intro p
    exact (congrArg (reSampC f)
      (dropSamplePtC_renameM_eq (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) _ hno0 ren2₀ p)).trans
      (reSampC_renameM_eq f _ ren2₀)
  have hDynInitEq :
      reSampC f (dropSamplePtC
        (liftC (withAtomicSmp I₀) Emb tbl stbl
          (dynPatchInitOnlyRed L R₀).init)
        hnoDyn) =
      .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1)) (ce.renameM ren2₀)) := by
    dsimp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, liftC]
    have hf0 : ∀ {p}, reSampC f (dropSamplePtC
        (liftE (withAtomicSmp I₀) Emb tbl stbl (Γ := [dynInTy rIn]) (.fst .v0)) p) =
        .ret (.fst .v0) := fun {_} => rfl
    have hs1 : ∀ {p}, reSampC f (dropSamplePtC
        (liftE (withAtomicSmp I₀) Emb tbl stbl (Γ := [IdsT ℓ Pt, dynInTy rIn]) (.snd .v1)) p) =
        .ret (.snd .v1) := fun {_} => rfl
    dsimp only [dropSamplePtC, reSampC]
    rw [hf0, hs1, hren2]
  have hξ2 : ∀ ⦃u⦄ (v : Var [rIn, IdsT ℓ Pt] u),
      (Env.cons x₀ (Env.cons (t := IdsT ℓ Pt) (idA', idB')
        (Env.cons (t := .prod (IdsT ℓ Pt) rIn) ((idA', idB'), x₀) .nil))).get (ren2₀ v) =
        (appendEnv (.cons x₀ .nil) (Env.cons (t := IdsT ℓ Pt) (idA', idB') .nil)).get v := by
    intro _ v; rcases v with _ | ⟨_ | w'⟩ <;> first | rfl | exact nomatch w'
  rw [hDynInitEq]
  dsimp only [wireEval, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
  simp only [pure_bind]
  exact (wireEval_renameM ce ren2₀ _ _ hξ2).trans htr

private theorem noPtEqE_elimDynExpr_liftStaticE_s1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    noPtEqE (elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (liftStaticE e)) =
      noPtEqE e := by
  have hc := elimDynComp_liftStaticC (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (Comp.ret (I := coinOnlyIface ℓ Pt) e)
  have he : elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (liftStaticE e) =
      e.renameM (Computational.Proofs.WordRAM.Session.DynIdBase.wkBotVar (u := IdsT ℓ Pt) Γ) := by
    injection hc
  rw [he, noPtEqE_renameM]

private theorem noPtEqE_elimDyn_patchIdsInExpr_s1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      noPtEqE e = true →
      noPtEqE (elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (patchIdsInExpr e)) = true
  | _, _, .pair a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [patchIdsInExpr, elimDynExpr, noPtEqE]
      rw [noPtEqE_elimDyn_patchIdsInExpr_s1 a ha, noPtEqE_elimDyn_patchIdsInExpr_s1 b hb]; rfl
  | _, _, .fst a, h => by
      dsimp only [patchIdsInExpr, elimDynExpr, noPtEqE]
      exact noPtEqE_elimDyn_patchIdsInExpr_s1 a h
  | _, _, .letE a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [patchIdsInExpr]
      cases hp : patchIdPairExpr a with
      | none =>
          dsimp only [elimDynExpr, noPtEqE]
          rw [noPtEqE_elimDyn_patchIdsInExpr_s1 a ha, noPtEqE_elimDyn_patchIdsInExpr_s1 b hb]; rfl
      | some _ =>
          cases a with
          | pair p restE =>
              cases p with
              | pair _ _ =>
                  dsimp only [patchIdPairExpr, patchIdPairFst] at hp
                  unfold patchIdPairBound at hp
                  split at hp
                  · cases hp
                    obtain ⟨_, hrest⟩ := Bool.and_eq_true_iff.mp ha
                    dsimp only [elimDynExpr, dynIdKeyE, noPtEqE, isPtEqOp]
                    rw [noPtEqE_elimDynExpr_liftStaticE_s1 restE, hrest,
                      noPtEqE_elimDynExpr_liftStaticE_s1 b, hb]
                    rfl
                  · cases hp
              | _ => cases hp
          | _ => cases hp
  | _, _, .var _, h | _, _, .unit, h | _, _, .bool _, h | _, _, .nat _, h
  | _, _, .none, h | _, _, .nil, h | _, _, .op _ _, h | _, _, .mulK _ _, h
  | _, _, .divK _ _, h | _, _, .modK _ _, h | _, _, .not _, h | _, _, .snd _, h
  | _, _, .inl _, h | _, _, .inr _, h | _, _, .some _, h | _, _, .len _, h
  | _, _, .tconst _, h | _, _, .add _ _, h | _, _, .sub _ _, h | _, _, .lt _ _, h
  | _, _, .eqN _ _, h | _, _, .and _ _, h | _, _, .cons _ _, h | _, _, .take _ _, h
  | _, _, .appendL _ _ _, h | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h
  | _, _, .mapB _ _ _, h | _, _, .tget _ _, h | _, _, .ite _ _ _, h
  | _, _, .caseOpt _ _ _, h | _, _, .caseSum _ _ _, h | _, _, .foldrB _ _ _ _, h
  | _, _, .tset _ _ _, h => by
      dsimp only [patchIdsInExpr]
      rw [noPtEqE_elimDynExpr_liftStaticE_s1]; exact h

private theorem noPtEqC_elimDyn_patchIdsInComp_s1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t),
      noPtEqC c = true →
      noPtEqC (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (patchIdsInComp c)) = true
  | _, _, .ret e, h => noPtEqE_elimDyn_patchIdsInExpr_s1 e h
  | _, _, .bind c k, h => by
      obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [patchIdsInComp, elimDynComp, noPtEqC]
      rw [noPtEqC_elimDyn_patchIdsInComp_s1 c hc, noPtEqC_elimDyn_patchIdsInComp_s1 k hk]; rfl
  | _, _, .sample _ _, h | _, _, .query _ _, h | _, _, .ite _ _ _, h
  | _, _, .caseOpt _ _ _, h | _, _, .caseSum _ _ _, h | _, _, .iter _ _ _, h
  | _, _, .findM _ _ _, h | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h
  | _, _, .consumeFirstM _ _ _ _, h | _, _, .foldM _ _ _ _, h => by
      dsimp only [patchIdsInComp]
      rw [elimDynComp_liftStaticC, noPtEqC_renameM]; exact h

private theorem noPtEqC_hop2InitBodyTrackC_s1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA' idB' : IdentityKey) (lam : Pt) (j : ℕ) :
    noPtEqC (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA' idB' lam j) =
      true := by
  let Γ6 : List (Ty (atomicSig ℓ Pt)) :=
    [BV256, BV256, BV256, BV256, BV256, .bool, .prod BV256 (hop2ChallTy ℓ Pt)]
  have hno_gs : noPtEqE
      (wk1Expr (Γ := Γ6)
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA' idB'))) =
        true := by
    rw [wk1Expr_eq_renameM, noPtEqE_renameM]
    exact noPtEqE_liftExpr _
  by_cases hj0 : j = 0
  · subst hj0
    simp only [hop2InitBodyTrackC, ↓reduceIte]
    dsimp only [drawBoolCoin, draw256Coin, hstMk, stMk, auxMk, initKemTrackAtomicE,
      initV1BraidStAtomicE, eLet, sPureOp, sessPureOp, sessSpqrKemOp, sGroupOp, sessGroupOp,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      noPtEqC, noPtEqE, isPtEqOp]
    rw [hno_gs]; rfl
  · simp only [hop2InitBodyTrackC, hj0, ↓reduceIte]
    dsimp only [drawBoolCoin, draw256Coin, hstMk, stMk, auxMk, initKemTrackAtomicE,
      initV1BraidStAtomicE, eLet, sPureOp, sessPureOp, sessSpqrKemOp, sGroupOp, sessGroupOp,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      noPtEqC, noPtEqE, isPtEqOp]
    rw [hno_gs]; rfl

private theorem noPtEqC_compCoinToPrf_s1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t),
      noPtEqC (compCoinToPrf c) = noPtEqC c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query q _ => Empty.elim q
  | _, _, .bind c k => by
      simp only [compCoinToPrf, noPtEqC, noPtEqC_compCoinToPrf_s1 c, noPtEqC_compCoinToPrf_s1 k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [compCoinToPrf, noPtEqC, noPtEqC_compCoinToPrf_s1 c, noPtEqC_compCoinToPrf_s1 d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp only [compCoinToPrf, noPtEqC, noPtEqC_compCoinToPrf_s1 b]

private theorem noPtEqC_hop2InitPrfTrackC_s1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA' idB' : IdentityKey) (lam : Pt) (j : ℕ) :
    noPtEqC (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA' idB' lam j) =
      true := by
  dsimp only [hop2InitPrfTrackC]
  rw [noPtEqC_compCoinToPrf_s1]
  dsimp only [draw256Coin, noPtEqC, noPtEqE]
  rw [wk1Comp_eq_renameM, noPtEqC_renameM, noPtEqC_hop2InitBodyTrackC_s1]
  rfl

private theorem exprOps_of_noPtEqE_s1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      noPtEqE e = true → ExprOps (fun o => isPtEqOp o = false) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
      fun _ => trivial
  | _, _, .op _ a => fun h => by
      obtain ⟨hno_o, ha⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨Bool.not_eq_true _ |>.mp (by simpa using hno_o), exprOps_of_noPtEqE_s1 a ha⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOps_of_noPtEqE_s1 a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => fun h =>
      ⟨exprOps_of_noPtEqE_s1 a (Bool.and_eq_true_iff.mp h).1,
        exprOps_of_noPtEqE_s1 b (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE_s1 a h1, exprOps_of_noPtEqE_s1 b h2, exprOps_of_noPtEqE_s1 c h3⟩

private theorem compOps_of_noPtEqC_s1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t),
      noPtEqC c = true → CompOps (fun o => isPtEqOp o = false) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOps_of_noPtEqE_s1 e
  | _, _, .bind c k => fun h =>
      ⟨compOps_of_noPtEqC_s1 c (Bool.and_eq_true_iff.mp h).1,
        compOps_of_noPtEqC_s1 k (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE_s1 b h1, compOps_of_noPtEqC_s1 c h2, compOps_of_noPtEqC_s1 d h3⟩
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => fun h =>
      ⟨exprOps_of_noPtEqE_s1 e (Bool.and_eq_true_iff.mp h).1,
        compOps_of_noPtEqC_s1 b (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .consumeFirstM _ l p mk => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE_s1 l h1, compOps_of_noPtEqC_s1 p h2, exprOps_of_noPtEqE_s1 mk h3⟩
  | _, _, .foldM _ l z f => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE_s1 l h1, exprOps_of_noPtEqE_s1 z h2, compOps_of_noPtEqC_s1 f h3⟩

private theorem queriesIn_true_s1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn (fun _ => True) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_true_s1 c, queriesIn_true_s1 k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true_s1 b

private theorem queriesIn_noPtEq_liftC_s1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T')
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (stbl : SampQTbl I T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t)
    (hno : noPtEqC c = true) :
    QueriesIn
      (fun g : (withOpQ I Emb tbl stbl).Tag =>
        match g with
        | .inl ⟨o, _⟩ => isPtEqOp o = false
        | _ => True)
      (liftC I Emb tbl stbl c) :=
  queriesIn_liftC
    (U := fun g : (withOpQ I Emb tbl stbl).Tag =>
      match g with
      | .inl ⟨o, _⟩ => isPtEqOp o = false
      | _ => True)
    (fun _ _ => trivial) c
    (CompOps.mono
      (P := fun o => isPtEqOp o = false)
      (Q := fun o => ∀ (h : (tbl o).isSome = true),
        (match (Sum.inl ⟨o, h⟩ : (withOpQ I Emb tbl stbl).Tag) with
         | .inl ⟨o', _⟩ => isPtEqOp o' = false
         | _ => True))
      (fun _ h _ => h) c (compOps_of_noPtEqC_s1 c hno))
    (queriesIn_true_s1 c)

private theorem unqueryPtEqC_eq_self_of_queriesIn_s1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      QueriesIn (fun g => (ptEqTag? g).isNone = true) cm →
      unqueryPtEqC ptEqTag? cm = cm
  | _, _, .ret _ | _, _, .sample _ _ => fun _ => rfl
  | _, _, .query g _ => fun h => by
      dsimp only [unqueryPtEqC]
      cases hp : ptEqTag? g with
      | none => rfl
      | some _ => simp [QueriesIn, hp] at h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      fun ⟨h1, h2⟩ => by
        dsimp only [unqueryPtEqC]
        rw [unqueryPtEqC_eq_self_of_queriesIn_s1 ptEqTag? c h1,
          unqueryPtEqC_eq_self_of_queriesIn_s1 ptEqTag? k h2]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      fun h => by
        dsimp only [unqueryPtEqC]
        rw [unqueryPtEqC_eq_self_of_queriesIn_s1 ptEqTag? b h]

private theorem queriesIn_dropSamplePtC_s1 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp J) Γ t)
      (hno : noSamp isSamplePt cm = true),
      QueriesIn (I := withAtomicSmp J) U cm →
      QueriesIn (I := withBaseSmp J) U (dropSamplePtC cm hno)
  | _, _, .ret _ => fun _ _ => trivial
  | _, _, .sample s _ => by
      rcases s with _ | _ | (_ | _ | _ | _) <;>
        exact fun hno _ => by first | exact Bool.noConfusion hno | exact trivial
  | _, _, .query _ _ => fun _ h => h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      fun _ h => ⟨queriesIn_dropSamplePtC_s1 c _ h.1, queriesIn_dropSamplePtC_s1 k _ h.2⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      fun _ h => queriesIn_dropSamplePtC_s1 b _ h

private theorem unqueryPtEqC_coin_of_noPtEqC_s1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t)
    (hno : noPtEqC c = true) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    unqueryPtEqC (J := reSampI _ f) ptEqTagCoin?
      (reSampC f (dropSamplePtC
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c))) =
    reSampC f (dropSamplePtC
      (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c)
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c)) := by
  intro f
  apply unqueryPtEqC_eq_self_of_queriesIn_s1
  refine (queriesIn_reSampC f (fun g => (ptEqTagCoin? g).isNone = true) _).mpr ?_
  apply queriesIn_dropSamplePtC_s1 (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
  refine QueriesIn.mono ?_ _ (queriesIn_noPtEq_liftC_s1 (coinOnlyIface ℓ Pt) _ _ _ c hno)
  rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) h
  · exact rfl
  · exact rfl
  · cases o <;> first | exact Bool.noConfusion h | exact rfl
  · exact rfl
  · exact rfl
  · exact rfl

private theorem unqueryPtEqC_base_of_noPtEqC_s1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ t)
    (hno : noPtEqC c = true) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    unqueryPtEqC (J := reSampI _ f) ptEqTagBase?
      (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) c)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) c))) =
    reSampC f (dropSamplePtC
      (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) c)
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) c)) := by
  intro f
  apply unqueryPtEqC_eq_self_of_queriesIn_s1
  refine (queriesIn_reSampC f (fun g => (ptEqTagBase? g).isNone = true) _).mpr ?_
  apply queriesIn_dropSamplePtC_s1
    (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
  refine QueriesIn.mono ?_ _
    (queriesIn_noPtEq_liftC_s1 (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) _ _ _ c hno)
  rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) h
  · exact rfl
  · exact rfl
  · cases o <;> first | exact Bool.noConfusion h | exact rfl
  · exact rfl
  · exact rfl
  · exact rfl

private theorem ok_hop2InitPrfTrackC_tight_s1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q j : ℕ) {P : Env [BV256] → Prop} :
    let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    hctx.OK P
      (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j)
      (fun _ v => Hop2Reach ℓ w Pt q q v.2)
      (2 ^ 38) := by
  intro hctx
  dsimp only [hop2InitPrfTrackC]
  rw [← embedAtomicSmp_prf_eq]
  dsimp only [embedAtomicSmp]
  rw [embedAtomicSmp_wk1Comp]
  have harg : ∀ {P0 : Env [BV256, BV256, BV256] → Prop},
      hctx.OK P0 (.ret (.pair .v2 (.pair .v1 .v0))) (fun _ _ => True) (2 ^ 20) :=
    fun {_} => hctx.of_noPtEqC rfl (ok_trivial20 hctx.base _ rfl rfl)
  exact (hctx.ok_bind (ok_draw256_embed hctx)
    (hctx.ok_bind (ok_draw256_embed hctx)
      (hctx.ok_bind harg
        (hctx.ok_wk1Comp
          (a := .prod BV256 (hop2ChallTy ℓ Pt))
          (b := .prod .unit (hop2HaltedStTy ℓ Pt))
          (P := fun _ => True)
          (Q := fun _ (v : Unit × (hop2HaltedStTy ℓ Pt).denote) => Hop2Reach ℓ w Pt q q v.2) _
          (ok_hop2InitBodyTrackC_tight hctx idA idB q j)
          (fun _ _ => trivial) (fun _ _ _ h => h))))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by decide)

private theorem dynHop2PrgRedKTier1_eq_real_s1 {ℓ qep q j : ℕ}
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hℓ : ℓ < 10 ^ 6) (hj : j < spkSwapHybridCount)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j =
      dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        { σ := hop2HaltedStTy ℓ Pt
          init := hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
            defaultIdKey defaultIdKey lam j
          handle := hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
            prgCoinMode q (qepClamp qep q) j
          finish := (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
            defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish } := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  refine congrArg (dynPatchInitOnlyRed _) ?_
  unfold spkHop2PrgProgHaltedTier1
  simp only [hℓ, hj16, and_self, ↓reduceIte]
  rfl

private theorem dynHop2PrfRedKTier1_eq_real_s1 {ℓ qep q j : ℕ}
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hℓ : ℓ < 10 ^ 6) (hj : j < spkSwapHybridCount)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j =
      dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        { σ := hop2HaltedStTy ℓ Pt
          init := hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
            defaultIdKey defaultIdKey lam j
          handle := hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
            prfOracleMode q (qepClamp qep q) j
          finish := (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
            defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish } := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  refine congrArg (dynPatchInitOnlyRed _) ?_
  unfold spkHop2PrfProgHaltedTier1
  simp only [hℓ, hj16, and_self, ↓reduceIte]
  rfl

private theorem coin_withAtomicSmp_liftRe_eq_s1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t) :
    reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
      (dropSamplePtC
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)) =
    reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
      (dropSamplePtC
        (liftC (withAtomicSmp (coinOnlyIface ℓ Pt)) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)) := rfl

private theorem hop2CoinLiftCtx_liftReC_eq_s1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t) :
    reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (dropSamplePtC
        (liftC (withAtomicSmp (coinOnlyIface ℓ Pt)) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)) =
    (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit
      C K Dh encPt encT decT lam).base.liftReC cm := rfl

private theorem hop2PtPrfLiftCtx_liftReC_eq_s1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ t) :
    reSampC (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))
      (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) cm)) =
    (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit
      C K Dh encPt encT decT lam).base.liftReC cm := rfl

/-- Opaque `init_id` / `hdl₀` / `fin₀` wireEval bridge across `dynPatchInitOnlyRed` on
`coinOnlyIface` (`0` concrete Hop-2 AST nodes in type or proof). -/
private theorem dynPatch_coin_init_wireEval_eq_s1 {ℓ w : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn σ : Ty (atomicSig ℓ Pt)}
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
        [rIn] (.prod .unit σ))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [σ, .bool] .bool)
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (idA idB : IdentityKey) (x₀ : rIn.denote) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
      { σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
    let R := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
    let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    wireEval R_uq.init (.cons ((idA, idB), x₀) .nil) =
      wireEval (hctx.liftUqC (embedAtomicSmp hctx.base.I₀ (init_id idA idB))) (.cons x₀ .nil) := by
  intro hw0 f R₀ R R_uq hctx
  let init1 := init_id idA idB
  have hNoDyn : noPtEqC R.init = true := by
    dsimp only [R, R₀, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, noPtEqC, noPtEqE]
    rw [noPtEqC_renameM, noPtEqC_elimDyn_patchIdsInComp_s1 _
      (hNoPtStatic defaultIdKey defaultIdKey)]
    rfl
  have hUqDyn := unqueryPtEqC_coin_of_noPtEqC_s1 hw0 R.init hNoDyn
  have hbad : ∀ s : (withAtomicSmp (coinOnlyIface ℓ Pt)).smp.Samp,
      isSamplePt s = true → (ptStblC ℓ Pt s).isSome = true := by
    rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
  have hwEq := wireEval_dynPatchInit_eq_s1 (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
    (sessTblC ℓ Pt C K Dh encPt encT decT lam) (fun _ => rfl) (ptStblC ℓ Pt) hbad f
    R₀ init1 idA idB x₀
    (hInstPatch idA idB)
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam R.init)
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam init1)
  have hUqStat := unqueryPtEqC_coin_of_noPtEqC_s1 hw0 init1 (hNoPtStatic idA idB)
  have hTag : hctx.ptEqTag? =
      ptEqTagCoin? (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) := by
    funext g
    rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
    cases o <;> rfl
  have h1 := (congrArg (fun cm => wireEval cm (.cons ((idA, idB), x₀) .nil)) hUqDyn).trans
    (congrArg (fun cm => wireEval cm (.cons ((idA, idB), x₀) .nil))
      (coin_withAtomicSmp_liftRe_eq_s1 hw0 C K Dh encPt encT decT lam R.init))
  have hemb : embedAtomicSmp hctx.base.I₀ init1 = init1 := embedAtomicSmp_empty_eq init1
  have h3a := congrArg (fun cm => wireEval cm (.cons x₀ .nil))
    (coin_withAtomicSmp_liftRe_eq_s1 hw0 C K Dh encPt encT decT lam init1).symm
  have h3b := congrArg (fun cm => wireEval cm (.cons x₀ .nil)) hUqStat.symm
  have h3c := congrArg
    (fun cm => wireEval (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin? cm) (.cons x₀ .nil))
    ((coin_withAtomicSmp_liftRe_eq_s1 hw0 C K Dh encPt encT decT lam init1).trans
      (hop2CoinLiftCtx_liftReC_eq_s1 hLaw hWin hPt768 hCapFit
        C K Dh encPt encT decT lam init1))
  have h3d := congrArg
    (fun tag => wireEval (unqueryPtEqC (J := hctx.base.J_rs) tag (hctx.base.liftReC init1))
      (.cons x₀ .nil)) hTag.symm
  have h3e := congrArg (fun cm => wireEval (hctx.liftUqC cm) (.cons x₀ .nil)) hemb.symm
  exact h1.trans (hwEq.trans (h3a.trans (h3b.trans (h3c.trans (h3d.trans h3e)))))

private theorem unqueryPtEqR_base_init_of_noPtEqC_s1 {ℓ w : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hNo : noPtEqC R.init = true) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    (unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R))).init =
    reSampC f (dropSamplePtC
      (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) R.init)
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R.init)) :=
  unqueryPtEqC_base_of_noPtEqC_s1 hw0 R.init hNo

private theorem liftUqC_ptPrf_eq_of_noPtEqC_s1 {ℓ w : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ t)
    (hNo : noPtEqC c = true) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    reSampC f (dropSamplePtC
      (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) c)
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) c)) =
    hctx.liftUqC c := by
  intro hw0 f hctx
  have hUq := unqueryPtEqC_base_of_noPtEqC_s1 hw0 c hNo
  have hTag : hctx.ptEqTag? =
      ptEqTagBase? (ℓ := ℓ) (Pt := Pt) (W := PtPrfG Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (I := extractPtPrfBaseIface ℓ Pt) := by
    funext g
    rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
    cases o <;> rfl
  have hLift := hop2PtPrfLiftCtx_liftReC_eq_s1 hLaw hWin hPt768 hCapFit
    C K Dh encPt encT decT lam c
  dsimp only [Hop2LiftCtx.liftUqC]
  rw [← hUq, hLift, ← hTag]
  rfl

/-- Opaque `init_id` / `hdl₀` / `fin₀` wireEval bridge across `dynPatchInitOnlyRed` on
`extractPtPrfBaseIface` (`0` concrete Hop-2 AST nodes in type or proof). -/
private theorem dynPatch_base_init_wireEval_eq_s1 {ℓ w : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn σ : Ty (atomicSig ℓ Pt)}
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [rIn] (.prod .unit σ))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [σ, .bool] .bool)
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (idA idB : IdentityKey) (x₀ : rIn.denote) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        rIn .unit .bool .bool :=
      { σ := σ, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
    let R := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R))
    let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    wireEval R_uq.init (.cons ((idA, idB), x₀) .nil) =
      wireEval (hctx.liftUqC (init_id idA idB)) (.cons x₀ .nil) := by
  intro hw0 f R₀ R R_uq hctx
  let init1 := init_id idA idB
  have hNoDyn : noPtEqC R.init = true := by
    dsimp only [R, R₀, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, noPtEqC, noPtEqE]
    rw [noPtEqC_renameM, noPtEqC_elimDyn_patchIdsInComp_s1 _
      (hNoPtStatic defaultIdKey defaultIdKey)]
    rfl
  have hbad : ∀ s : (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)).smp.Samp,
      isSamplePt s = true →
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt) s).isSome = true := by
    rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
  have h1 := congrArg (fun cm => wireEval cm (Env.cons (t := dynInTy rIn) ((idA, idB), x₀) .nil))
    (unqueryPtEqR_base_init_of_noPtEqC_s1 hw0 R hNoDyn)
  have h2 := wireEval_dynPatchInit_eq_s1 (extractPtPrfBaseIface ℓ Pt)
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) (fun _ => rfl)
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) hbad f
    R₀ init1 idA idB x₀
    (hInstPatch idA idB)
    (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R.init)
    (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) init1)
  have h3 := congrArg (fun cm => wireEval cm (.cons x₀ .nil))
    (liftUqC_ptPrf_eq_of_noPtEqC_s1 hLaw hPt768 hWin hCapFit init1 (hNoPtStatic idA idB))
  exact h1.trans (h2.trans h3)

private def refineHop2CoinRuntimeBounds_s1 {ℓ w n_red q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRun₀ : Hop2CoinRuntimeBounds n_red q hLaw hPt768 hWin R)
    (P : ℕ → R.σ.denote → Prop)
    (hInit : ∀ x v,
      v ∈ gsupp
        (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)))
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval (unqueryPtEqR
          (J := reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w
            (pos_of_ramWordWindow hWin)))
          ptEqTagCoin?
          (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w
              (pos_of_ramWordWindow hWin))
            (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).init (.cons x .nil)) →
      P q v.2)
    (hStep : ∀ k s, k < q → P (k + 1) s → ∀ t, (BitCodec.encode t).length ≤ n_red → ∀ v,
      v ∈ gsupp
        (reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)))
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval (unqueryPtEqR
          (J := reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w
            (pos_of_ramWordWindow hWin)))
          ptEqTagCoin?
          (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w
              (pos_of_ramWordWindow hWin))
            (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) →
      P k v.2) :
    Hop2CoinRuntimeBounds n_red q hLaw hPt768 hWin R where
  Reach := fun x k s => hRun₀.Reach x k s ∧ P k s
  hio := fun x =>
    { sitesInit := (hRun₀.hio x).sitesInit
      dynInit := (hRun₀.hio x).dynInit
      sitesStep := fun k t s hk ht hR => (hRun₀.hio x).sitesStep k t s hk ht hR.1
      dynStep := fun k t s hk ht hR => (hRun₀.hio x).dynStep k t s hk ht hR.1
      sitesFin := fun k s b hk hR => (hRun₀.hio x).sitesFin k s b hk hR.1
      dynFin := fun k s b hk hR => (hRun₀.hio x).dynFin k s b hk hR.1 }
  smR := fun x k t s hk ht hR v hv => hRun₀.smR x k t s hk ht hR.1 v hv
  fitsInit := hRun₀.fitsInit
  fitsStep := fun x k t s hk ht hR => hRun₀.fitsStep x k t s hk ht hR.1
  fitsFin := fun x k s b hk hR => hRun₀.fitsFin x k s b hk hR.1
  reachInit := fun x v hv => ⟨hRun₀.reachInit x v hv, hInit x v hv⟩
  reachStep := fun x k s hk hR t ht v hv =>
    ⟨hRun₀.reachStep x k s hk hR.1 t ht v hv, hStep k s hk hR.2 t ht v hv⟩

private def refineHop2BaseRuntimeBounds_s1 {ℓ w n_red q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (ReductionDsl.extractPtPrfIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRun₀ : Hop2BaseRuntimeBounds n_red q hLaw hPt768 hWin R)
    (P : ℕ → R.σ.denote → Prop)
    (hInit : ∀ x v,
      v ∈ gsupp
        (reSampI _ (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)))
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval (unqueryPtEqR
          (J := reSampI _ (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)))
          ptEqTagBase?
          (reSampR (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
              (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))
            (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
              (extractPtPrfBaseIface ℓ Pt) R))).init (.cons x .nil)) →
      P q v.2)
    (hStep : ∀ k s, k < q → P (k + 1) s → ∀ t, (BitCodec.encode t).length ≤ n_red → ∀ v,
      v ∈ gsupp
        (reSampI _ (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)))
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval (unqueryPtEqR
          (J := reSampI _ (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)))
          ptEqTagBase?
          (reSampR (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
              (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))
            (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
              (extractPtPrfBaseIface ℓ Pt) R))).handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) →
      P k v.2) :
    Hop2BaseRuntimeBounds n_red q hLaw hPt768 hWin R where
  Reach := fun x k s => hRun₀.Reach x k s ∧ P k s
  hio := fun x =>
    { sitesInit := (hRun₀.hio x).sitesInit
      dynInit := (hRun₀.hio x).dynInit
      sitesStep := fun k t s hk ht hR => (hRun₀.hio x).sitesStep k t s hk ht hR.1
      dynStep := fun k t s hk ht hR => (hRun₀.hio x).dynStep k t s hk ht hR.1
      sitesFin := fun k s b hk hR => (hRun₀.hio x).sitesFin k s b hk hR.1
      dynFin := fun k s b hk hR => (hRun₀.hio x).dynFin k s b hk hR.1 }
  smR := fun x k t s hk ht hR v hv => hRun₀.smR x k t s hk ht hR.1 v hv
  fitsInit := hRun₀.fitsInit
  fitsStep := fun x k t s hk ht hR => hRun₀.fitsStep x k t s hk ht hR.1
  fitsFin := fun x k s b hk hR => hRun₀.fitsFin x k s b hk hR.1
  reachInit := fun x v hv => ⟨hRun₀.reachInit x v hv, hInit x v hv⟩
  reachStep := fun x k s hk hR t ht v hv =>
    ⟨hRun₀.reachStep x k s hk hR.1 t ht v hv, hStep k s hk hR.2 t ht v hv⟩

/-- Opaque `dynPatchInitOnlyRed` `Hop2CoinRuntimeBounds` refiner (`0` concrete Hop-2 ASTs). -/
private noncomputable def dynPatch_coin_runtimeBounds_s1 {ℓ w n_red q BStep : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (hℓ : ℓ < 10 ^ 6)
    (hnFit : Fits w n_red)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R_tier : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy rIn) .unit .bool .bool)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
        [rIn] (.prod .unit (hop2HaltedStTy ℓ Pt)))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [hop2HaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q]
      (.prod (e2eSessionCodec ℓ Pt).R (hop2HaltedStTy ℓ Pt)))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [hop2HaltedStTy ℓ Pt, .bool] .bool)
    (hTier : R_tier =
      dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey,
          handle := hdl₀, finish := fin₀ })
    (hRun_tier : Hop2CoinRuntimeBounds n_red q hLaw hPt768 hWin R_tier)
    (hInFit : ∀ x₀ : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x₀)
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hInitOK : ∀ idA' idB',
      let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hctx.OK (fun _ => True) (embedAtomicSmp hctx.base.I₀ (init_id idA' idB'))
        (fun _ v => Hop2Reach ℓ w Pt q q v.2) (2 ^ 37))
    (hStepReach : ∀ k t, k < q → (BitCodec.encode t).length ≤ n_red →
      let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hctx.OK
        (fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        hdl₀ (fun _ v => Hop2Reach ℓ w Pt q k v.2) BStep) :
    Hop2CoinRuntimeBounds n_red q hLaw hPt768 hWin R_tier := by
  cases hTier
  let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  refine refineHop2CoinRuntimeBounds_s1 hLaw hPt768 hWin _ hRun_tier (Hop2Reach ℓ w Pt q) ?_ ?_
  · rintro ⟨⟨idA, idB⟩, x₀⟩ v hv
    have heq := dynPatch_coin_init_wireEval_eq_s1 hLaw hPt768 hWin hCapFit
      init_id hdl₀ fin₀ hNoPtStatic hInstPatch idA idB x₀
    dsimp only at heq
    rw [heq] at hv
    exact (hInitOK idA idB).post (.cons x₀ .nil) trivial ⟨hInFit x₀, trivial⟩ v hv
  · intro k s hk hR t ht v hv
    have hTag : hctx.ptEqTag? =
        ptEqTagCoin? (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) := by
      funext g
      rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
      cases o <;> rfl
    have hHdlEq :
        (unqueryPtEqR
          (J := reSampI _ (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w
            (pos_of_ramWordWindow hWin)))
          ptEqTagCoin?
          (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w
              (pos_of_ramWordWindow hWin))
            (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
              (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
                { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey,
                  handle := hdl₀, finish := fin₀ })))).handle =
        hctx.liftUqC hdl₀ := by
      dsimp only [Hop2LiftCtx.liftUqC]
      rw [← hTag]
      exact congrArg (unqueryPtEqC hctx.ptEqTag?)
        ((coin_withAtomicSmp_liftRe_eq_s1 (pos_of_ramWordWindow hWin)
          C K Dh encPt encT decT lam hdl₀).trans
          (hop2CoinLiftCtx_liftReC_eq_s1 hLaw hWin hPt768 hCapFit
            C K Dh encPt encT decT lam hdl₀))
    rw [hHdlEq] at hv
    exact (hStepReach k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
      ⟨hR, rfl⟩ ⟨hR.1, (valFitsW_smQT Pt hWin.1 hℓ hnFit t ht).1, trivial⟩ v hv

/-- Opaque `dynPatchInitOnlyRed` `Hop2BaseRuntimeBounds` refiner (`0` concrete Hop-2 ASTs). -/
private noncomputable def dynPatch_base_runtimeBounds_s1 {ℓ w n_red q BStep : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (hℓ : ℓ < 10 ^ 6)
    (hnFit : Fits w n_red)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R_tier : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (ReductionDsl.extractPtPrfIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      (dynInTy rIn) .unit .bool .bool)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        [rIn] (.prod .unit (hop2HaltedStTy ℓ Pt)))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      [hop2HaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q]
      (.prod (e2eSessionCodec ℓ Pt).R (hop2HaltedStTy ℓ Pt)))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      [hop2HaltedStTy ℓ Pt, .bool] .bool)
    (hTier : R_tier =
      dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey,
          handle := hdl₀, finish := fin₀ })
    (hRun_tier : Hop2BaseRuntimeBounds n_red q hLaw hPt768 hWin R_tier)
    (hInFit : ∀ x₀ : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x₀)
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hInitOK : ∀ idA' idB',
      let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hctx.OK (fun _ => True) (init_id idA' idB')
        (fun _ v => Hop2Reach ℓ w Pt q q v.2) (2 ^ 38))
    (hStepReach : ∀ k t, k < q → (BitCodec.encode t).length ≤ n_red →
      let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hctx.OK
        (fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        hdl₀ (fun _ v => Hop2Reach ℓ w Pt q k v.2) BStep) :
    Hop2BaseRuntimeBounds n_red q hLaw hPt768 hWin R_tier := by
  cases hTier
  let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  refine refineHop2BaseRuntimeBounds_s1 hLaw hPt768 hWin _ hRun_tier (Hop2Reach ℓ w Pt q) ?_ ?_
  · rintro ⟨⟨idA, idB⟩, x₀⟩ v hv
    have heq := dynPatch_base_init_wireEval_eq_s1 hLaw hPt768 hWin hCapFit
      init_id hdl₀ fin₀ hNoPtStatic hInstPatch idA idB x₀
    dsimp only at heq
    rw [heq] at hv
    exact (hInitOK idA idB).post (.cons x₀ .nil) trivial ⟨hInFit x₀, trivial⟩ v hv
  · intro k s hk hR t ht v hv
    have hTag : hctx.ptEqTag? =
        ptEqTagBase? (ℓ := ℓ) (Pt := Pt) (W := PtPrfG Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (I := extractPtPrfBaseIface ℓ Pt) := by
      funext g
      rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
      cases o <;> rfl
    have hHdlEq :
        (unqueryPtEqR
          (J := reSampI _ (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)))
          ptEqTagBase?
          (reSampR (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
              (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))
            (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
              (extractPtPrfBaseIface ℓ Pt)
              (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
                { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey,
                  handle := hdl₀, finish := fin₀ })))).handle =
        hctx.liftUqC hdl₀ := by
      dsimp only [Hop2LiftCtx.liftUqC]
      rw [← hTag]
      exact congrArg (unqueryPtEqC hctx.ptEqTag?)
        (hop2PtPrfLiftCtx_liftReC_eq_s1 hLaw hWin hPt768 hCapFit
          C K Dh encPt encT decT lam hdl₀)
    rw [hHdlEq] at hv
    exact (hStepReach k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
      ⟨hR, rfl⟩ ⟨hR.1, (valFitsW_smQT Pt hWin.1 hℓ hnFit t ht).1, trivial⟩ v hv

/-- Opaque `dynPatchInitOnlyRed` `coinOnlyIface` extra-word `WCost` theorem (`0` concrete ASTs). -/
private theorem dynPatch_coin_extraWords_s1 {ℓ w n_red qep q BStep : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (hℓ : ℓ < 10 ^ 6)
    (hnFit : Fits w n_red)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R_tier : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy rIn) .unit .bool .bool)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
        [rIn] (.prod .unit (hop2HaltedStTy ℓ Pt)))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [hop2HaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q]
      (.prod (e2eSessionCodec ℓ Pt).R (hop2HaltedStTy ℓ Pt)))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      [hop2HaltedStTy ℓ Pt, .bool] .bool)
    (hTier : R_tier =
      dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey,
          handle := hdl₀, finish := fin₀ })
    (hRun_tier : Hop2CoinRuntimeBounds n_red q hLaw hPt768 hWin R_tier)
    (hInFit : ∀ x₀ : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x₀)
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hInitOK : ∀ idA' idB',
      let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hctx.OK (fun _ => True) (embedAtomicSmp hctx.base.I₀ (init_id idA' idB'))
        (fun _ v => Hop2Reach ℓ w Pt q q v.2) (2 ^ 37))
    (hStepReach : ∀ k t, k < q → (BitCodec.encode t).length ≤ n_red →
      let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hctx.OK
        (fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        hdl₀ (fun _ v => Hop2Reach ℓ w Pt q k v.2) BStep)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    (hStepWT : ∀ (wt : (wireSpec (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit
        C K Dh encPt encT decT lam).base.J_rs).Domain → ℕ)
      (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤
        (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).base.W.q g x)
      k gq, k < q → (BitCodec.encode gq).length ≤ n_red →
      (hop2LiftCtxWithWt
        (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) wt hwt).OK
        (fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc gq)
        hdl₀ (fun _ _ => True) (4 * n_red + 16 * ℓ + 775000000)) :
    let hw0 := pos_of_ramWordWindow hWin
    let hRun := dynPatch_coin_runtimeBounds_s1 hLaw hPt768 hWin hCapFit hℓ hnFit
      R_tier init_id hdl₀ fin₀ hTier hRun_tier hInFit hNoPtStatic hInstPatch hInitOK hStepReach
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R_tier))
    ∃ wExI wExS : ℕ,
      wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost
        (fun q' y => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
        (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
        (wireEval R_uq.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
        WCost
          (fun q' y => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
          (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
          (wireEval R_uq.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) := by
  cases hTier
  intro hw0 hRun f BR R_uq
  have hfin : GsuppFiniteAll _ _ :=
    fun {α} => sessCoinBase_gsuppFiniteAll_tight (ℓ := ℓ) (Pt := Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (α := α) hLaw w hw0
  let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let wt : (wireSpec hctx.base.J_rs).Domain → ℕ :=
    fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512
  have hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x := fun g x =>
    (mul_1024_primExtra_le_coinTight_XQ hWin.1 hw0 hbPrimHi g x).trans (Nat.le_add_right _ 6)
  refine ⟨2 ^ 28, 4 * n_red + 16 * ℓ + 775000000, ?_, ?_, ?_⟩
  · have hbud := spkHopBudgetN_mul_64_ge q qep ℓ
    have hq_step : q * (4 * n_red + 16 * ℓ + 775000000) ≤
        q * (4 * n_red + 791000000) :=
      Nat.mul_le_mul_left q (by omega)
    nlinarith
  · intro ⟨⟨idA, idB⟩, x₀⟩
    have heq := dynPatch_coin_init_wireEval_eq_s1 hLaw hPt768 hWin hCapFit
      init_id hdl₀ fin₀ hNoPtStatic hInstPatch idA idB x₀
    dsimp only at heq
    rw [heq]
    have hi := hctx_to_wt_div hctx hfin wt hwt (hInitOK idA idB)
    have hd' := hop2LiftCtxWithWt_dynX_le hctx wt hwt
      (hi.dyn (.cons x₀ .nil) trivial ⟨hInFit x₀, trivial⟩)
    exact wCost_mono_rem
      (wCost_of_dynX_wt hfin wt _ (.cons x₀ .nil))
      (hd'.trans (by decide))
  · intro _ k gq s hk hgq hR
    have hTag : hctx.ptEqTag? =
        ptEqTagCoin? (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) := by
      funext g
      rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
      cases o <;> rfl
    have hHdlEq : R_uq.handle = hctx.liftUqC hdl₀ := by
      dsimp only [R_uq, Hop2LiftCtx.liftUqC]
      rw [← hTag]
      exact congrArg (unqueryPtEqC hctx.ptEqTag?)
        ((coin_withAtomicSmp_liftRe_eq_s1 hw0 C K Dh encPt encT decT lam hdl₀).trans
          (hop2CoinLiftCtx_liftReC_eq_s1 hLaw hWin hPt768 hCapFit
            C K Dh encPt encT decT lam hdl₀))
    rw [hHdlEq]
    have hs := hStepWT wt hwt k gq hk hgq
    have hd' := hop2LiftCtxWithWt_dynX_le hctx wt hwt
      (hs.dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))
        ⟨hR.2, rfl⟩ ⟨hR.2.1, (valFitsW_smQT Pt hWin.1 hℓ hnFit gq hgq).1, trivial⟩)
    exact wCost_mono_rem
      (wCost_of_dynX_wt hfin wt _ (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)))
      hd'

/-- Opaque `dynPatchInitOnlyRed` `extractPtPrfBaseIface` extra-word `WCost` theorem (`0` concrete
ASTs). -/
private theorem dynPatch_base_extraWords_s1 {ℓ w n_red qep q BStep : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (hℓ : ℓ < 10 ^ 6)
    (hnFit : Fits w n_red)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R_tier : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (ReductionDsl.extractPtPrfIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      (dynInTy rIn) .unit .bool .bool)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        [rIn] (.prod .unit (hop2HaltedStTy ℓ Pt)))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      [hop2HaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q]
      (.prod (e2eSessionCodec ℓ Pt).R (hop2HaltedStTy ℓ Pt)))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      [hop2HaltedStTy ℓ Pt, .bool] .bool)
    (hTier : R_tier =
      dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey,
          handle := hdl₀, finish := fin₀ })
    (hRun_tier : Hop2BaseRuntimeBounds n_red q hLaw hPt768 hWin R_tier)
    (hInFit : ∀ x₀ : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x₀)
    (hNoPtStatic : ∀ idA' idB', noPtEqC (init_id idA' idB') = true)
    (hInstPatch : ∀ idA' idB',
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA' idB'
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA' idB')
    (hInitOK : ∀ idA' idB',
      let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hctx.OK (fun _ => True) (init_id idA' idB')
        (fun _ v => Hop2Reach ℓ w Pt q q v.2) (2 ^ 38))
    (hStepReach : ∀ k t, k < q → (BitCodec.encode t).length ≤ n_red →
      let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hctx.OK
        (fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        hdl₀ (fun _ v => Hop2Reach ℓ w Pt q k v.2) BStep)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    (hStepWT : ∀ (wt : (wireSpec (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit
        C K Dh encPt encT decT lam).base.J_rs).Domain → ℕ)
      (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤
        (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).base.W.q g x)
      k gq, k < q → (BitCodec.encode gq).length ≤ n_red →
      (hop2LiftCtxWithWt
        (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) wt hwt).OK
        (fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc gq)
        hdl₀ (fun _ _ => True) (4 * n_red + 16 * ℓ + 775000000)) :
    let hw0 := pos_of_ramWordWindow hWin
    let hRun := dynPatch_base_runtimeBounds_s1 hLaw hPt768 hWin hCapFit hℓ hnFit
      R_tier init_id hdl₀ fin₀ hTier hRun_tier hInFit hNoPtStatic hInstPatch hInitOK hStepReach
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R_tier))
    ∃ wExI wExS : ℕ,
      wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost
        (fun q' y => sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
        (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
        (wireEval R_uq.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
        WCost
          (fun q' y => sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
          (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
          (wireEval R_uq.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) := by
  cases hTier
  intro hw0 hRun f BR R_uq
  have hfin : GsuppFiniteAll _ _ :=
    fun {α} => sessBasePtPrf_gsuppFiniteAll_tight (ℓ := ℓ) (Pt := Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (α := α) hLaw w hw0
  let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let wt : (wireSpec hctx.base.J_rs).Domain → ℕ :=
    fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2)
  have hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x := fun g x =>
    (mul_1024_wtStageExtra_le_baseTight_XQ hWin.1 hw0 hbPrimHi g x).trans (Nat.le_add_right _ 6)
  refine ⟨2 ^ 28, 4 * n_red + 16 * ℓ + 775000000, ?_, ?_, ?_⟩
  · have hbud := spkHopBudgetN_mul_64_ge q qep ℓ
    have hq_step : q * (4 * n_red + 16 * ℓ + 775000000) ≤
        q * (4 * n_red + 791000000) :=
      Nat.mul_le_mul_left q (by omega)
    nlinarith
  · intro ⟨⟨idA, idB⟩, x₀⟩
    have heq := dynPatch_base_init_wireEval_eq_s1 hLaw hPt768 hWin hCapFit
      init_id hdl₀ fin₀ hNoPtStatic hInstPatch idA idB x₀
    dsimp only at heq
    rw [heq]
    have hi := hctx_to_wt_div hctx hfin wt hwt (hInitOK idA idB)
    have hd' := hop2LiftCtxWithWt_dynX_le hctx wt hwt
      (hi.dyn (.cons x₀ .nil) trivial ⟨hInFit x₀, trivial⟩)
    exact wCost_mono_rem
      (wCost_of_dynX_wt hfin wt _ (.cons x₀ .nil))
      (hd'.trans (by decide))
  · intro _ k gq s hk hgq hR
    have hTag : hctx.ptEqTag? =
        ptEqTagBase? (ℓ := ℓ) (Pt := Pt) (W := PtPrfG Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (I := extractPtPrfBaseIface ℓ Pt) := by
      funext g
      rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
      cases o <;> rfl
    have hHdlEq : R_uq.handle = hctx.liftUqC hdl₀ := by
      dsimp only [R_uq, Hop2LiftCtx.liftUqC]
      rw [← hTag]
      exact congrArg (unqueryPtEqC hctx.ptEqTag?)
        (hop2PtPrfLiftCtx_liftReC_eq_s1 hLaw hWin hPt768 hCapFit
          C K Dh encPt encT decT lam hdl₀)
    rw [hHdlEq]
    have hs := hStepWT wt hwt k gq hk hgq
    have hd' := hop2LiftCtxWithWt_dynX_le hctx wt hwt
      (hs.dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))
        ⟨hR.2, rfl⟩ ⟨hR.2.1, (valFitsW_smQT Pt hWin.1 hℓ hnFit gq hgq).1, trivial⟩)
    exact wCost_mono_rem
      (wCost_of_dynX_wt hfin wt _ (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)))
      hd'

private theorem hop2_bv256_fit_s1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (b : BitVec 256) :
    ValFitsW w (aEnc ℓ Pt) (BV256 (ℓ := ℓ) (Pt := Pt)) b := by
  change Fits w (BitCodec.encode b).length
  rw [encode_bv_length]
  exact fits_of_lt64 hw64 256 (by decide)

private theorem hop2_chall_fit_s1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (x₀ : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (hop2ChallTy ℓ Pt)).denote) :
    ValFitsW w (aEnc ℓ Pt) (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (hop2ChallTy ℓ Pt)) x₀ :=
  ⟨hop2_bv256_fit_s1 hw64 x₀.1, hop2_bv256_fit_s1 hw64 x₀.2.1, hop2_bv256_fit_s1 hw64 x₀.2.2⟩

private theorem hop2Prg_stepReach_s1 {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {j : ℕ} (hj : j < spkSwapHybridCount)
    (k : ℕ) (t : (SessG ℓ).Domain) (hk : k < q) (ht : (BitCodec.encode t).length ≤ n_red) :
    let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768
      (hop2_fits_bundle hWin hWRAM hℓ).2.2.1 C K Dh encPt encT decT lam
    hctx.OK
      (fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
        ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
      (hop2StepTrackC C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) j)
      (fun _ v => Hop2Reach ℓ w Pt q k v.2)
      (Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessXS ℓ q n_red) := by
  intro hctx
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  obtain ⟨h2qFit, h2q144, hCapFit, _, hqepFit, hnFit⟩ := hop2_fits_bundle hWin hWRAM hℓ
  exact (Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK.ok_hop2StepTrackC
    hctx (hop2PrgModeCerts hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
    (drSimFullCerts_inst hctx.base) (hop2RecvExprCerts_inst hctx)
    hℓ hj16 hk h2qFit h2q144 (hop2_wire4096_fit hWin hℓ hWRAM) hqepFit hnFit t ht
    (P := fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
      ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
    (fun _ h => h)).conseq (fun _ h => h) (fun _ _ _ h => h.2) le_rfl

private theorem hop2Prf_stepReach_s1 {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {j : ℕ} (hj : j < spkSwapHybridCount)
    (k : ℕ) (t : (SessG ℓ).Domain) (hk : k < q) (ht : (BitCodec.encode t).length ≤ n_red) :
    let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768
      (hop2_fits_bundle hWin hWRAM hℓ).2.2.1 C K Dh encPt encT decT lam
    hctx.OK
      (fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
        ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
      (hop2StepTrackC C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) j)
      (fun _ v => Hop2Reach ℓ w Pt q k v.2)
      (Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessXS ℓ q n_red) := by
  intro hctx
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  obtain ⟨h2qFit, h2q144, hCapFit, _, hqepFit, hnFit⟩ := hop2_fits_bundle hWin hWRAM hℓ
  exact (Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK.ok_hop2StepTrackC
    hctx (hop2PrfModeCerts hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
    (drSimFullCerts_inst hctx.base) (hop2RecvExprCerts_inst hctx)
    hℓ hj16 hk h2qFit h2q144 (hop2_wire4096_fit hWin hℓ hWRAM) hqepFit hnFit t ht
    (P := fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
      ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
    (fun _ h => h)).conseq (fun _ h => h) (fun _ _ _ h => h.2) le_rfl

private theorem hop2Prg_stepWT_s1 {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {j : ℕ} (hj : j < spkSwapHybridCount)
    (wt : (wireSpec (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768
      (hop2_fits_bundle hWin hWRAM hℓ).2.2.1 C K Dh encPt encT decT lam).base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤
      (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 (hop2_fits_bundle hWin hWRAM hℓ).2.2.1
        C K Dh encPt encT decT lam).base.W.q g x)
    (k : ℕ) (gq : (SessG ℓ).Domain) (hk : k < q) (hgq : (BitCodec.encode gq).length ≤ n_red) :
    (hop2LiftCtxWithWt
      (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 (hop2_fits_bundle hWin hWRAM hℓ).2.2.1
        C K Dh encPt encT decT lam) wt hwt).OK
      (fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
        ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc gq)
      (hop2StepTrackC C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) j)
      (fun _ _ => True)
      (4 * n_red + 16 * ℓ + 775000000) := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  obtain ⟨h2qFit, h2q144, hCapFit, _, hqepFit, hnFit⟩ := hop2_fits_bundle hWin hWRAM hℓ
  have hfin : GsuppFiniteAll _ _ :=
    fun {α} => sessCoinBase_gsuppFiniteAll_tight (ℓ := ℓ) (Pt := Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (α := α) hLaw w (pos_of_ramWordWindow hWin)
  let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  exact (ok_hop2StepTrackC_wt hctx hfin
    (hop2PrgModeCerts hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
    (drSimFullCerts_inst hctx.base) (hop2RecvExprCerts_inst hctx)
    wt hwt hℓ hj16 hk h2qFit h2q144 (hop2_wire4096_fit hWin hℓ hWRAM) hqepFit hnFit gq hgq
    (P := fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
      ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc gq)
    (fun _ h => h)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

private theorem hop2Prf_stepWT_s1 {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {j : ℕ} (hj : j < spkSwapHybridCount)
    (wt : (wireSpec (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768
      (hop2_fits_bundle hWin hWRAM hℓ).2.2.1 C K Dh encPt encT decT lam).base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤
      (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 (hop2_fits_bundle hWin hWRAM hℓ).2.2.1
        C K Dh encPt encT decT lam).base.W.q g x)
    (k : ℕ) (gq : (SessG ℓ).Domain) (hk : k < q) (hgq : (BitCodec.encode gq).length ≤ n_red) :
    (hop2LiftCtxWithWt
      (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 (hop2_fits_bundle hWin hWRAM hℓ).2.2.1
        C K Dh encPt encT decT lam) wt hwt).OK
      (fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
        ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc gq)
      (hop2StepTrackC C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) j)
      (fun _ _ => True)
      (4 * n_red + 16 * ℓ + 775000000) := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  obtain ⟨h2qFit, h2q144, hCapFit, _, hqepFit, hnFit⟩ := hop2_fits_bundle hWin hWRAM hℓ
  have hfin : GsuppFiniteAll _ _ :=
    fun {α} => sessBasePtPrf_gsuppFiniteAll_tight (ℓ := ℓ) (Pt := Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (α := α) hLaw w (pos_of_ramWordWindow hWin)
  let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  exact (ok_hop2StepTrackC_wt hctx hfin
    (hop2PrfModeCerts hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
    (drSimFullCerts_inst hctx.base) (hop2RecvExprCerts_inst hctx)
    wt hwt hℓ hj16 hk h2qFit h2q144 (hop2_wire4096_fit hWin hℓ hWRAM) hqepFit hnFit gq hgq
    (P := fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧
      ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc gq)
    (fun _ h => h)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl


public section

/-- **Explicit `Hop2Reach`-refined `Hop2CoinRuntimeBounds` for `#28` (`dynHop2PrgRedKTier1`)**. -/
noncomputable def dynHop2PrgRedK_runtimeBounds_explicit {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {j : ℕ} (hj : j < spkSwapHybridCount) :
    Hop2CoinRuntimeBounds n_red q hLaw hPt768 hWin
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j) :=
  dynPatch_coin_runtimeBounds_s1 hLaw hPt768 hWin
    (hop2_fits_bundle hWin hWRAM hℓ).2.2.1 hℓ (hop2_fits_bundle hWin hWRAM hℓ).2.2.2.2.2
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)
    (fun idA' idB' => hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA' idB' lam j)
    (hop2StepTrackC C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) j)
    (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) j).finish
    (dynHop2PrgRedKTier1_eq_real_s1 (Pt := Pt) (qep := qep) (q := q) hℓ hj
      C K Dh encPt encT decT lam)
    (dynHop2PrgRedKTier1_runtimeBounds hLaw hPt768 hWin hWRAM hℓ
      C K Dh encPt encT decT lam hj)
    (hop2_chall_fit_s1 hWin.1)
    (fun idA' idB' => noPtEqC_hop2InitBodyTrackC_s1 (ℓ := ℓ) C K Dh encPt encT decT idA' idB' lam j)
    (fun idA' idB' => instDynComp_patch_hop2InitBodyTrackC_s1 ℓ C K Dh encPt encT decT lam idA' idB' j)
    (fun idA' idB' => ok_hop2InitBodyTrackC_tight
      (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 (hop2_fits_bundle hWin hWRAM hℓ).2.2.1
        C K Dh encPt encT decT lam) idA' idB' q j (P := fun _ => True))
    (hop2Prg_stepReach_s1 hLaw hPt768 hWin hWRAM hℓ C K Dh encPt encT decT lam hj)

/-- **Explicit `Hop2Reach`-refined `Hop2BaseRuntimeBounds` for `#29` (`dynHop2PrfRedKTier1`)**. -/
noncomputable def dynHop2PrfRedK_runtimeBounds_explicit {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {j : ℕ} (hj : j < spkSwapHybridCount) :
    Hop2BaseRuntimeBounds n_red q hLaw hPt768 hWin
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j) :=
  dynPatch_base_runtimeBounds_s1 hLaw hPt768 hWin
    (hop2_fits_bundle hWin hWRAM hℓ).2.2.1 hℓ (hop2_fits_bundle hWin hWRAM hℓ).2.2.2.2.2
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)
    (fun idA' idB' => hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA' idB' lam j)
    (hop2StepTrackC C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) j)
    (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) j).finish
    (dynHop2PrfRedKTier1_eq_real_s1 (Pt := Pt) (qep := qep) (q := q) hℓ hj
      C K Dh encPt encT decT lam)
    (dynHop2PrfRedKTier1_runtimeBounds hLaw hPt768 hWin hWRAM hℓ
      C K Dh encPt encT decT lam hj)
    (hop2_bv256_fit_s1 hWin.1)
    (fun idA' idB' => noPtEqC_hop2InitPrfTrackC_s1 (ℓ := ℓ) C K Dh encPt encT decT idA' idB' lam j)
    (fun idA' idB' => instDynComp_patch_hop2InitPrfTrackC_s1 ℓ C K Dh encPt encT decT lam idA' idB' j)
    (fun idA' idB' => ok_hop2InitPrfTrackC_tight_s1 hLaw hWin hPt768
      (hop2_fits_bundle hWin hWRAM hℓ).2.2.1 C K idA' idB' Dh encPt encT decT lam q j
      (P := fun _ => True))
    (hop2Prf_stepReach_s1 hLaw hPt768 hWin hWRAM hℓ C K Dh encPt encT decT lam hj)

/-- **`#28` (`dynHop2PrgRedKTier1`) extra-word `WCost` witness** for arbitrary `bPrim ≤ spkOpCapTight`,
directly matching `hop2Coin_s1Phases` / `hop2Coin_s1Phases_at` under
`dynHop2PrgRedK_runtimeBounds_explicit`. -/
theorem dynHop2PrgRedK_s1ExtraWords_of_cap {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (_hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    {j : ℕ} (hj : j < spkSwapHybridCount) :
    let hw0 := pos_of_ramWordWindow hWin
    let R := dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j
    let hRun := dynHop2PrgRedK_runtimeBounds_explicit hLaw hPt768 hWin hWRAM hℓ
      C K Dh encPt encT decT lam hj
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
    ∃ wExI wExS : ℕ,
      wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost
        (fun q' y => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
        (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
        (wireEval R_uq.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
        WCost
          (fun q' y => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
          (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
          (wireEval R_uq.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) :=
  dynPatch_coin_extraWords_s1 (qep := qep) hLaw hPt768 hWin
    (hop2_fits_bundle hWin hWRAM hℓ).2.2.1 hℓ (hop2_fits_bundle hWin hWRAM hℓ).2.2.2.2.2
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)
    (fun idA' idB' => hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA' idB' lam j)
    (hop2StepTrackC C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) j)
    (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) j).finish
    (dynHop2PrgRedKTier1_eq_real_s1 (Pt := Pt) (qep := qep) (q := q) hℓ hj
      C K Dh encPt encT decT lam)
    (dynHop2PrgRedKTier1_runtimeBounds hLaw hPt768 hWin hWRAM hℓ
      C K Dh encPt encT decT lam hj)
    (hop2_chall_fit_s1 hWin.1)
    (fun idA' idB' => noPtEqC_hop2InitBodyTrackC_s1 (ℓ := ℓ) C K Dh encPt encT decT idA' idB' lam j)
    (fun idA' idB' => instDynComp_patch_hop2InitBodyTrackC_s1 ℓ C K Dh encPt encT decT lam idA' idB' j)
    (fun idA' idB' => ok_hop2InitBodyTrackC_tight
      (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 (hop2_fits_bundle hWin hWRAM hℓ).2.2.1
        C K Dh encPt encT decT lam) idA' idB' q j (P := fun _ => True))
    (hop2Prg_stepReach_s1 hLaw hPt768 hWin hWRAM hℓ C K Dh encPt encT decT lam hj)
    bPrim hbPrimHi
    (hop2Prg_stepWT_s1 hLaw hPt768 hWin hWRAM hℓ C K Dh encPt encT decT lam hj)


/-- **`#29` (`dynHop2PrfRedKTier1`) extra-word `WCost` witness** for arbitrary `bPrim ≤ spkOpCapTight`,
directly matching `hop2PtPrf_s1Phases` / `hop2PtPrf_s1Phases_at` under
`dynHop2PrfRedK_runtimeBounds_explicit`. -/
theorem dynHop2PrfRedK_s1ExtraWords_of_cap {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (_hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    {j : ℕ} (hj : j < spkSwapHybridCount) :
    let hw0 := pos_of_ramWordWindow hWin
    let R := dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j
    let hRun := dynHop2PrfRedK_runtimeBounds_explicit hLaw hPt768 hWin hWRAM hℓ
      C K Dh encPt encT decT lam hj
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R))
    ∃ wExI wExS : ℕ,
      wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost
        (fun q' y => sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
        (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
        (wireEval R_uq.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
        WCost
          (fun q' y => sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
          (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
          (wireEval R_uq.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) :=
  dynPatch_base_extraWords_s1 (qep := qep) hLaw hPt768 hWin
    (hop2_fits_bundle hWin hWRAM hℓ).2.2.1 hℓ (hop2_fits_bundle hWin hWRAM hℓ).2.2.2.2.2
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)
    (fun idA' idB' => hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA' idB' lam j)
    (hop2StepTrackC C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) j)
    (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) j).finish
    (dynHop2PrfRedKTier1_eq_real_s1 (Pt := Pt) (qep := qep) (q := q) hℓ hj
      C K Dh encPt encT decT lam)
    (dynHop2PrfRedKTier1_runtimeBounds hLaw hPt768 hWin hWRAM hℓ
      C K Dh encPt encT decT lam hj)
    (hop2_bv256_fit_s1 hWin.1)
    (fun idA' idB' => noPtEqC_hop2InitPrfTrackC_s1 (ℓ := ℓ) C K Dh encPt encT decT idA' idB' lam j)
    (fun idA' idB' => instDynComp_patch_hop2InitPrfTrackC_s1 ℓ C K Dh encPt encT decT lam idA' idB' j)
    (fun idA' idB' => ok_hop2InitPrfTrackC_tight_s1 hLaw hWin hPt768
      (hop2_fits_bundle hWin hWRAM hℓ).2.2.1 C K idA' idB' Dh encPt encT decT lam q j
      (P := fun _ => True))
    (hop2Prf_stepReach_s1 hLaw hPt768 hWin hWRAM hℓ C K Dh encPt encT decT lam hj)
    bPrim hbPrimHi
    (hop2Prf_stepWT_s1 hLaw hPt768 hWin hWRAM hℓ C K Dh encPt encT decT lam hj)

end -- public section

end ExplicitAndClosedS1

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1SpkExtra
