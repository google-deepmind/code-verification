/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs  -- proof-setup: allow-public-import BucketPRNGAuthDefs hooks and init appear in exported SessOK theorems
public import Computational.Proofs.ReductionDsl.SM.RedPRNG  -- proof-setup: allow-public-import RedPRNG hooks and init appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers  -- proof-setup: allow-public-import Engine invariants and PureAuxBundle helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK  -- proof-setup: allow-public-import PRNG hook budgets and prngPureAuxBundle helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimPrngHooks  -- proof-setup: allow-public-import PrngShallowIface, prngMB, and hook state types appear in shared callback signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimPrngOps  -- proof-setup: allow-public-import prngSiteD, prngReAns, and PRNG cap definitions appear in shared combinator signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import Fig8SimPkg and SessAdvUnliftSimHoles target types for #45 and #46
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.Notation
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift
import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka
import Computational.Proofs.WordRAM.Session.Fig8SimHCost
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.KitLiftRe
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# Shared PRNG Engine First-Order Combinators, Hook Callbacks, & `#46 redPRNGPriv` Package
(`Session/Fig8SimPrngPriv`, C7C-PF)

**Not trusted.** Provides the first-order `prngE` / `prngC` combinators, free-variable `cpaC_M ↔
PrngMkCSOK` kernel bridges, extracted `#46` & `#45` hook callbacks, step-budget lemmas, and the
closed `#46` (`redPRNGPriv`) `Fig8SimPkg` and `SessAdvUnliftSimHoles` implementations (re-exported
verbatim from `Fig8SimPrngInst`).

LEAVES: #45 (`redPRNGAuth`), #46 (`redPRNGPriv`).
-/
public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaSMQ ckaSMR)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.PRFPRNG (PRNGTag prngIface prngOps prngSig)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (admissibleLastLeakGuesses isSomeE maxN orE otherE pGet posEpoch posIdx posTy
  sendsInE validGuessE)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy authOutE cAfterCorrE cAuthOKE cChallContainsE
  cCorrAllowedE cEpMgmtE cGsB cGsEpoch cGsIdx cGsSetWin cGsSt cGsTy cGsWin cInTransitE
  cMustBeCorrectE cRecMsg cRecPos cRecTy cRecordE cSafeInjE cTrivialE challEC commitEC corrDoomE
  corrEC deliverEC esAbort esG esH esMk esSetG esSetH esTy implEC injectEC leakDoomE modeCfgEC
  optNatLit privOutC transmitEC vRecvC vRecvStep1C vSendC vpId vpRoot vpSetVR vpTcur vpTcurNat
  vpTblTy vpTy vpVR vpVS vpΓ)
open CryptoGames.SM.Construction (Mode bucketAuthCfgEC healEpoch hooksPRNGC initPRNGEStateC
  prngCommitC prngEsTy prngFsRecvC prngFsSendC prngHsTy prngRevealC prngStartRecvC prngStartSendC
  prngVpTy redPRNGPrivProg)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped vecU8)
open CryptoVerification.E2E.RAM (Fig8G PrngG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (Fig8CostedReds)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp BV256 Comp CostedReduction Env Expr IdKey Iface Ops PlainT PtT Sig
  Ty Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig boolToParty ckaStOfV ckaStT
  fig8CtT fig8HdrT fig8SmCodec fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT lctOfV lctT liftRen
  lpubOfV lpubT prngTargetIface toLEBytes wireSaltCtT)
open SessionPrim (sessPrimSpec)


namespace Computational.Proofs.WordRAM.Session.Fig8SimPrngPriv

open scoped Computational.Proofs.ReductionDsl.Notation
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (hooksPRNGBucketAuthForgedHdrC hooksPRNGBucketAuthMainC initPRNGBucketAuthEStateC
   isHonestHdrPRNGBucketE prngBucketAuthCommitC prngBucketAuthEsTy
   prngBucketAuthForgedHdrRevealC prngBucketAuthFsRecvC prngBucketAuthFsSendC
   prngBucketAuthHsTy prngBucketAuthMainStartRecvC prngBucketAuthRevealC
   prngBucketAuthStage2RedEsTy prngBucketAuthStartRecvC prngBucketAuthStartSendC
   redPRNGAuthBucketHybridProg)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr chainGenExpr
  ckaInitAExpr ckaInitBExpr ckaRecvExpr ckaSendExpr defaultEExpr dhSchemeFb eqEExpr eqMExpr
  eqPtExpr fsAtomicB fsInitRecvExpr fsInitSendExpr fsRecvExpr fsSendExpr lPubOfExpr lamIExpr
  opPtEncPk pkLitExpr prngInitExpr prngUpExpr toLEBytes8_length unitsPowExpr)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar dummyRed guardRed mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro ckaToFig8Adapters
  compilePrngAtomic fSortCKA fig8CkaOpsShallow fig8RedsInst fig8SplitIn fig8SrcQT fig8SrcRT
  prngPureAuxBundle)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_bv8_list_len
  encode_option_none_len encode_option_some_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (loopX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le encode_fsRecvStOfV_len_le encode_fsSendStOfV_len_eq encode_lctOfV_len_eq encode_lpubOfV_len_eq encode_nat_len_le_of_lt_pow encode_optRecv_list_len_eq encode_opt_pt_len_le fig8SmRTSer_bits_arm0_some_le_of_lct fig8SmRTSer_bits_arm2_some_eq fig8SplitIn_sessOK_sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (fig8RedsInst_redPRNGAuth_redOps
  fig8RedsInst_redPRNGPriv_redOps redOps_compilePrngAtomic sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal adaptRVal ckaCompilePureAuxRed_finish_sessOK ckaCompilePureAuxRed_handle_sessOK ckaCompilePureAuxRed_init_sessOK fig8AdaptR_match_and_outBound fig8ROutBound_arm0_of_le fig8ROutBound_arm1_rejected)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (deliverEC_hsMid_sessOK injectEC_hsMid_sessOK CES CPS CRR CSMQ CSMR CVP EsInv
  InvMono VpInv cpaC_bind cpaC_caseOpt cpaC_caseSum cpaC_ite cpaC_ite_u cpaC_let cpaC_ret
  cpaE_pair cpaMB_and₀ cpaMB_bind₀ cpaMB_bool₀ cpaMB_caseOpt₀ cpaMB_caseSum₀ cpaMB_inl₀ cpaMB_inr₀
  cpaMB_iteE_u₀ cpaMB_ite_u₀ cpaMB_ite₀ cpaMB_let₀ cpaMB_noOp_eq₀ cpaMB_noOp₀ cpaMB_none₀
  cpaMB_not₀ cpaMB_orE₀ cpaMB_pair₀ cpaMB_ret₀ cpaMB_some₀ cpaMB_unit₀ challEC_sessOK
  commitEC_sessOK corrEC_sessOK deliverEC_sessOK esMk_sessOK esSetAbort_esInv esSetAbort_sessOK
  esSetG_sessOK esSetH_sessOK exposeGoalP implEC_sessOK injectEC_sessOK modeCfgEC_challMsgE_sessOK
  modeCfgEC_challOKE_sessOK modeCfgEC_injectFullE_sessOK sessOK_conseqQE₀ sessOK_conseqQ₀
  sessOK_leE₀ sessOK_le₀ transmitEC_sessOK vSendC_sessOK validGuessE_optNatLit_sessOK vpSetVR_sessOK
  vrCostSum vrCostSum_tset_le vrCostSum_tset_succ_zero vrCostSum_zero_none vrCostSum_zero_tset0)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (CGs CHdrCt CM CRec CgsInv EngineFits
  Fig8CkaSig RecInv authOutE_sessOK cAfterCorrE_sessOK cAuthOKE_sessOK cChallContainsE_sessOK
  cCorrAllowedE_sessOK cEpMgmtE_sessOK cGsSetWin_sessOK cInTransitE_sessOK cMustBeCorrectE_sessOK
  cRecordE_sessOK cSafeInjE_sessOK cTrivialE_sessOK corrDoomE_sessOK cpaC cpaE cpaE_orE cpaE_orE_eq
  exprFitsW_optNatLit_cpa exprFitsW_pGet_eval exprFitsW_sendsInE exprHasNoOps fits_small_of_hw64
  leakDoomE_sessOK liftReE_cpa_noOp mkCkaBundle optNatLit_compile_eval optNatLit_hasNoOps
  privOutC_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (aeadDecExpr_sessOK
  eqEExpr_sessOK_asym eqMExpr_sessOK_asym fsRecvExpr_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReC_caseOpt liftReC_caseSum
  liftReC_compilePureAuxComp_sample liftReC_ite liftReE_and liftReE_bool liftReE_caseOpt
  liftReE_compilePureAuxExpr_op liftReE_eqN liftReE_findB liftReE_foldrB liftReE_fst liftReE_inl
  liftReE_inr liftReE_ite liftReE_ite_u liftReE_letE liftReE_nat liftReE_none liftReE_not
  liftReE_of_qFree liftReE_pair liftReE_snd liftReE_some liftReE_take liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bits_le_of_fits chainGenExpr_sessOK
  ckaInitAExpr_sessOK ckaInitBExpr_sessOK ckaRecvExpr_sessOK ckaSendExpr_sessOK ckaStBitsLe
  defaultEExpr_sessOK eqPtExpr_sessOK fsInitRecvExpr_sessOK fsInitSendExpr_sessOK
  fsSendExpr_sessOK grpTag lPubOfExpr_sessOK lamIExpr_sessOK liftReE_appAux optPtBitsLe
  prngInitExpr_sessOK prngUpExpr_sessOK ptEncTag pureOpSite symTag unitsPowExpr_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC fig8ToSessOps inlOpsC inlOpsE
  isSamplePt noSamp ptStbl sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (Fig8SimPkg.of_sessOK
  dummyFig8SmRed_fig8SimPkg dummyRed_inlNone_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch
  fig8RMatch_inl_none fig8SmRTSer fig8SmRTSer_bits_arm1)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (clamped_fig8_cases)
open Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK (fits_zero initPRNGBucketAuthEStateC_sessOK initPRNGEStateC_sessOK isHonestHdrPRNGBucketE_sessOK liftReC_eq_kitLiftC liftReE_eq_kitLiftE pbaRootBudget pbaStartRecvBranchBudget prngBucketAuthCommitC_sessOK prngBucketAuthForgedHdrRevealC_sessOK prngBucketAuthFsRecvC_sessOK prngBucketAuthFsSendC_sessOK prngBucketAuthMainStartRecvC_sessOK prngBucketAuthRevealC_sessOK prngBucketAuthStartRecvC_sessOK prngBucketAuthStartSendC_sessOK prngCommitC_sessOK prngFsRecvC_sessOK prngFsSendC_sessOK prngRevealC_sessOK prngStartRecvC_sessOK prngStartSendC_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts (prngCertAns_gsuppFiniteAll
  prngChalXQBound prngQueryMacro_sessOK_prngQC_opCap prngReI prngSampMacro_sessOK_prngQC_opCap
  toTargetPRNGTag)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8RedParamsInst
  fig8XF fig8XI fig8XS prngQC witness_regimeA_fig8XS witness_regimeB_fig8XS)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg
  fig8RMatch_inr_inl_none fig8RMatch_inr_inr_none fig8ROutBound_inl_none fig8ROutBound_inr_inl_none
  fig8ROutBound_inr_inr_none fig8_valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (prngCertAns)
open Computational.Proofs.WordRAM.Session.Fig8SimHCost (fig8SimHCost_redPRNGAuth
  fig8SimHCost_redPRNGPriv)
open Computational.Proofs.WordRAM.Session.Fig8SimResidualInst (fig8SimInst_redPRNGPriv)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (prngWireBij)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC kitLiftE)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8QueryFit sessQueryMaxF8
  sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48 sessSendMaxF8 sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimAnsOk PrimQueryBnd
  bytesEq_work_le ckaInitAExpr_ok ckaInitBExpr_ok ckaRecvExpr_ok ckaSendExpr_ok
  defaultEExpr_ok eqPtExpr_ok fsInitRecvExpr_ok fsInitSendExpr_ok lamIExpr_ok prngInitExpr_ok
  prngUpExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primAnsOk_prng_opCap
  primQueryBnd_of_sessDynKit_opCap primQueryBnd_opCap_eqs primQueryBnd_prng_opCap sessOpByteCap
  sessOpByteCap_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.Fig8SimPrngOps (adaptQVal_qenc_bounds
  engineFits_of_prngSlice fig8QinOf_valFitsW fig8ROutBound_arm0_lt192
  fig8ROutBound_arm1_accepted_lt192 fig8ROutBound_arm2_lt192 fig8SplitIn_sessOK_prngQC
  fits_prngBmax_head fits_prngRecv_and_eq prngBmax prngBmax_eq prngFsRecvBudget prngFsSendBudget
  prngMCap prngMOutCap prngRawCap prngReAns prngRrMsgOK prngRsvCost prngRsvOK
  prngSamp_bit_sessOK_prngQC prngSiteD prngSiteD_bytesEq_msg_le prngSiteD_bytesEq_ser_le
  prngSiteD_eq prngSiteD_pure_lit_bounds prngSsvOK prngWLen q_le_prngBmax sessOK_le
  sessOK_withValFitsW)
open Computational.Proofs.WordRAM.Session.Fig8SimPrngHooks (PbaHsTy PrngEsTy PrngHdrCtTy PrngHdrTy
  PrngHsTy PrngRecTy PrngShallowIface PrngVpTy healEpoch_le_of_admissible
  initPRNGEStateC_sessOK_prngQC opt_tL_le_of_admissible pbaHsOK pbaInvMono
  prngBucketAuthCommitC_sessOK_prngQC prngBucketAuthFsRecvC_sessOK_prngQC
  prngBucketAuthFsSendC_sessOK_prngQC prngBucketAuthMainStartRecvC_sessOK_prngQC
  prngBucketAuthStartRecvC_sessOK_prngQC prngBucketAuthStartSendC_sessOK_prngQC
  prngCommitC_sessOK_prngQC prngCtOK prngFsRecvC_sessOK_prngQC prngFsSendC_sessOK_prngQC prngHsOK
  prngInvMono prngMB prngMOK prngPsOK prngRevealC_sessOK_prngQC prngSpecReI
  prngStartRecvC_sessOK_prngQC prngStartSendC_sessOK_prngQC sessOK_of_spec sessOK_to_spec)

attribute [local irreducible] prngSiteD

/-! ## §3. Concrete `Fig8SimPkg` & `SessAdvUnliftSimHoles` for `#46 redPRNGPriv` & `#45 redPRNGAuth` -/

section PrngSimPackages

/-- Five-arm source `handle` reply invariant shared by `#46 redPRNGPriv` and `#45 redPRNGAuth`
at `Bmax = prngBmax q` (SAUD-9). -/
@[expose] def prngHandleOutOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (q n : ℕ) (r : CSMR ℓ Pt) : Prop :=
  (∀ hc, r = .inl (.inl (.inl (.inl (some hc)))) →
    hc.1.1 ≤ q ∧ optPtBitsLe 512 hc.1.2 ∧ prngCtOK hc.2) ∧
  (∀ hc, r = .inl (.inl (.inl (.inr (some hc)))) →
    hc.1.1 ≤ q ∧ optPtBitsLe 512 hc.1.2 ∧ prngCtOK hc.2) ∧
  (∀ rr t' i' mo', r = .inl (.inl (.inr (some rr))) → rr = .inr (t', i', mo') →
    t' ≤ q ∧ i' ≤ prngBmax q ∧ (∀ m', mo' = some m' → prngRrMsgOK q ℓ n (i', m'))) ∧
  (∀ rr t' i' mo', r = .inl (.inr (some rr)) → rr = .inr (t', i', mo') →
    t' ≤ q ∧ i' ≤ prngBmax q ∧ (∀ m', mo' = some m' → prngRrMsgOK q ℓ n (i', m'))) ∧
  (∀ st, r = .inr (some st) → prngPsOK q st)

/-- Unified `Fig8RMatch` + `Fig8ROutBound` bridge for `#46` and `#45`, deriving `< 2 ^ 192`
on all `.nat` leaves directly from `ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) r` + `w ≤ 192`. -/
theorem prng_adaptR_match_and_outBound {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8G Pt ℓ).Domain) (r : CSMR ℓ Pt)
    (hOut : prngHandleOutOK q n r)
    (hVal : ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) r) :
    Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) := by
  have hpow : (2 : ℕ) ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  refine fig8AdaptR_match_and_outBound t r ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨ep, t?⟩, lc⟩ hr
    subst hr
    have h1 := hOut.1 ((ep, t?), lc) rfl
    exact fig8ROutBound_arm0_lt192 hPt t? lc
      (lt_of_lt_of_le hVal.1.1 hpow) (lt_of_lt_of_le hVal.2.1 hpow) h1.2.2
  · rintro ⟨⟨ep, t?⟩, lc⟩ hr
    subst hr
    have h2 := hOut.2.1 ((ep, t?), lc) rfl
    exact fig8ROutBound_arm0_lt192 hPt t? lc
      (lt_of_lt_of_le hVal.1.1 hpow) (lt_of_lt_of_le hVal.2.1 hpow) h2.2.2
  · rintro (_ | ⟨ep, i, mo'⟩) hr
    · exact fig8ROutBound_arm1_rejected w n q
    · subst hr
      have h3 := hOut.2.2.1 (.inr (ep, i, mo')) ep i mo' rfl rfl
      exact fig8ROutBound_arm1_accepted_lt192 mo'
        (lt_of_lt_of_le hVal.1 hpow) (lt_of_lt_of_le hVal.2.1 hpow)
        (fun m' hm' => (h3.2.2 m' hm').2)
  · rintro (_ | ⟨ep, i, mo'⟩) hr
    · exact fig8ROutBound_arm1_rejected w n q
    · subst hr
      have h4 := hOut.2.2.2.1 (.inr (ep, i, mo')) ep i mo' rfl rfl
      exact fig8ROutBound_arm1_accepted_lt192 mo'
        (lt_of_lt_of_le hVal.1 hpow) (lt_of_lt_of_le hVal.2.1 hpow)
        (fun m' hm' => (h4.2.2 m' hm').2)
  · rintro ⟨p, rk, vs?, vrTbl, γv, cur?, (tc : ℕ)⟩ hr
    subst hr
    obtain ⟨htcQ, hvrNone, hSkSum⟩ := hOut.2.2.2.2 _ rfl
    have htcQ' : tc ≤ q := htcQ
    have htcFit : Fits w tc := hVal.2.2.2.2.2.2
    refine ⟨hvrNone, fig8ROutBound_arm2_lt192 hPt ?_ (by omega)
      (lt_of_lt_of_le htcFit hpow) ?_ hSkSum⟩
    · intro ss hss
      have hv : ValFitsW w (aEnc ℓ Pt) (.opt fsSendStT) vs? := hVal.2.2.1
      rw [hss] at hv
      exact lt_of_lt_of_le hv.2 hpow
    · intro k hk rck (ri : ℕ) sk hvr
      have hkFit : Fits w k := lt_of_le_of_lt hk htcFit
      have hv : ValFitsW w (aEnc ℓ Pt) (.opt fsRecvStT) (vrTbl k) := hVal.2.2.2.1 k hkFit
      rw [hvr] at hv
      exact ⟨lt_of_lt_of_le hv.2.1 hpow,
        fun e he => lt_of_lt_of_le (hv.2.2.2 e he).1 hpow⟩

/-- Reachable state invariant for `#46` (`redPRNGPrivProg`) at countdown fuel `m ≤ q`
(`q - m` queries elapsed) and `Bmax = prngBmax q` (`= (q + 1) * (maxForwardJumps + 1)`, SAUD-9). -/
def redPRNGPrivReach (ℓ w qep' q : ℕ) {Pt : Type} [BitCodec Pt]
    (idOf : Party → IdentityKey) (m : ℕ)
    (s : (mapTy (fSortCKA ℓ Pt) (PrngEsTy ℓ Pt)).denote × (IdentityKey × IdentityKey)) : Prop :=
  EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK
    0 maxForwardJumps qep' (q - m) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) s.1 ∧
  s.2 = (idOf .A, idOf .B) ∧
  ValFitsW w (aEnc ℓ Pt) (Ty.prod (mapTy (fSortCKA ℓ Pt) (PrngEsTy ℓ Pt)) (.prod IdKey IdKey)) s

/-- Reachable state invariant for `#45` (`redPRNGAuthBucketHybridProg`) at countdown fuel `m ≤ q`
(`q - m` queries elapsed) and `Bmax = prngBmax q` (`= (q + 1) * (maxForwardJumps + 1)`, SAUD-9). -/
@[expose] def redPRNGAuthReach (ℓ w qep' q : ℕ) {Pt : Type} [BitCodec Pt]
    (idOf : Party → IdentityKey) (m : ℕ)
    (s : (mapTy (fSortCKA ℓ Pt) (@prngBucketAuthStage2RedEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote × (IdentityKey × IdentityKey)) : Prop :=
  EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost pbaHsOK
    0 maxForwardJumps qep' (q - m) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) s.1.1.1 ∧
  s.2 = (idOf .A, idOf .B) ∧
  ValFitsW w (aEnc ℓ Pt)
    (Ty.prod (mapTy (fSortCKA ℓ Pt) (@prngBucketAuthStage2RedEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) (.prod IdKey IdKey)) s

/-! ### §3a. `#46` (`redPRNGPriv`): Active & Clamped `Fig8SimPkg` + `SessAdvUnliftSimHoles` -/

noncomputable abbrev PrngCostedRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
    (PrngShallowIface ℓ Pt)
    (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    .unit .unit .bool .bool

abbrev prngSpecAns {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    AnsPred (prngSpecReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)) :=
  prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam

noncomputable abbrev prngSpecSiteD {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngSpecReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)) :=
  prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam

noncomputable def prngE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t) :=
  cpaE (ℓ := ℓ) (Pt := Pt) (W := CryptoGames.PRFPRNG.spec (BitVec 256) Pt (BitVec 256))
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    (prngMB ℓ Pt C Dh encPt encT idOf lam B0) e

noncomputable def prngC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (PrngShallowIface ℓ Pt) Γ t) :=
  cpaC (ℓ := ℓ) (Pt := Pt) (W := CryptoGames.PRFPRNG.spec (BitVec 256) Pt (BitVec 256))
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    (I₁ := PrngShallowIface ℓ Pt)
    (prngMB ℓ Pt C Dh encPt encT idOf lam B0) c


section PrngFirstOrderCombinators

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {hWin : RAMWordWindow w} {hLawfulPt : LawfulBitCodec Pt}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}

local notation "PSOK" =>
  SessOK w (aEnc ℓ Pt) (prngSpecAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngSpecSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
local notation "PE" => prngE hWin C K Dh encPt encT decT idOf lam B0
local notation "PC" => prngC hWin C K Dh encPt encT decT idOf lam B0
local notation "EnvP" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation "OO_p" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0

theorem prng_le {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    {P : EnvP Γ → Prop} {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    {B₀ B : ℕ} {c : Comp OO_p (PrngShallowIface ℓ Pt) Γ t}
    (h : PSOK P (PC c) Q B₀) (hB : B₀ ≤ B) : PSOK P (PC c) Q B := sessOK_le h hB

theorem prng_leE {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    {P : EnvP Γ → Prop} {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    {B₀ B : ℕ} {e : Expr OO_p Γ t}
    (h : PSOK P (PE e) Q B₀) (hB : B₀ ≤ B) : PSOK P (PE e) Q B := sessOK_le h hB

theorem prng_ret {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    {P : EnvP Γ → Prop} {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    {B : ℕ} {e : Expr OO_p Γ t}
    (he : PSOK P (PE e) Q B) : PSOK P (PC (.ret e)) Q B := he

theorem prng_bind {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {a b : Ty (Fig8CkaSig ℓ Pt)}
    {P : EnvP Γ → Prop} {Qa : EnvP Γ → (mapTy (fSortCKA ℓ Pt) a).denote → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) b).denote → Prop} {Ba Bb : ℕ}
    {ca : Comp OO_p (PrngShallowIface ℓ Pt) Γ a} {cb : Comp OO_p (PrngShallowIface ℓ Pt) (a :: Γ) b}
    (ha : PSOK P (PC ca) Qa Ba)
    (hb : PSOK (fun (ρ' : EnvP (a :: Γ)) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (PC cb) (fun (ρ' : EnvP (a :: Γ)) y => Q (envTl ρ') y) Bb) :
    PSOK P (PC (.bind ca cb)) Q (Ba + Bb) := by
  unfold prngC at *; exact cpaC_bind (I := prngTargetIface ℓ Pt) (M := prngMB ℓ Pt C Dh encPt encT idOf lam B0) ha hb

theorem prng_let {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {a b : Ty (Fig8CkaSig ℓ Pt)}
    {P : EnvP Γ → Prop} {Qa : EnvP Γ → (mapTy (fSortCKA ℓ Pt) a).denote → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) b).denote → Prop} {Ba Bb : ℕ}
    {arg : Expr OO_p Γ a} {cb : Comp OO_p (PrngShallowIface ℓ Pt) (a :: Γ) b}
    (ha : PSOK P (PE arg) Qa Ba)
    (hb : PSOK (fun (ρ' : EnvP (a :: Γ)) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (PC cb) (fun (ρ' : EnvP (a :: Γ)) y => Q (envTl ρ') y) Bb) :
    PSOK P (PC (.bind (.ret arg) cb)) Q (Ba + Bb) := by
  unfold prngC prngE at *; exact cpaC_let (I := prngTargetIface ℓ Pt) (M := prngMB ℓ Pt C Dh encPt encT idOf lam B0) ha hb

theorem prng_ite_u {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    {P : EnvP Γ → Prop} {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {Bb Bbody : ℕ}
    {b : Expr OO_p Γ .bool} {ct cf : Comp OO_p (PrngShallowIface ℓ Pt) Γ t}
    (hb : PSOK P (PE b) (fun _ _ => True) Bb) (ht : PSOK P (PC ct) Q Bbody) (hf : PSOK P (PC cf) Q Bbody) :
    PSOK P (PC (.ite b ct cf)) Q (Bb + Bbody) := by
  unfold prngC prngE at *; exact cpaC_ite_u (I := prngTargetIface ℓ Pt) (M := prngMB ℓ Pt C Dh encPt encT idOf lam B0) hb ht hf

theorem prng_caseOpt {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {a t : Ty (Fig8CkaSig ℓ Pt)}
    {P : EnvP Γ → Prop} {Qe : EnvP Γ → Option (mapTy (fSortCKA ℓ Pt) a).denote → Prop}
    {Qa : EnvP Γ → (mapTy (fSortCKA ℓ Pt) a).denote → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {Be Bbody : ℕ}
    {e : Expr OO_p Γ (.opt a)} {cn : Comp OO_p (PrngShallowIface ℓ Pt) Γ t}
    {cs : Comp OO_p (PrngShallowIface ℓ Pt) (a :: Γ) t}
    (he : PSOK P (PE e) Qe Be) (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : PSOK (fun ρ => P ρ ∧ Qe ρ none) (PC cn) Q Bbody)
    (hs : PSOK (fun (ρ' : EnvP (a :: Γ)) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (PC cs) (fun (ρ' : EnvP (a :: Γ)) y => Q (envTl ρ') y) Bbody) :
    PSOK P (PC (.caseOpt e cn cs)) Q (Be + Bbody) := by
  unfold prngC prngE at *; exact cpaC_caseOpt (I := prngTargetIface ℓ Pt) (M := prngMB ℓ Pt C Dh encPt encT idOf lam B0) he hSome hn hs

theorem prng_caseSum {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {a b t : Ty (Fig8CkaSig ℓ Pt)}
    {P : EnvP Γ → Prop} (Bbody : ℕ)
    (Qa : EnvP Γ → (mapTy (fSortCKA ℓ Pt) a).denote → Prop)
    (Qb : EnvP Γ → (mapTy (fSortCKA ℓ Pt) b).denote → Prop)
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {Be : ℕ}
    {e : Expr OO_p Γ (.sum a b)} {cl : Comp OO_p (PrngShallowIface ℓ Pt) (a :: Γ) t}
    {cr : Comp OO_p (PrngShallowIface ℓ Pt) (b :: Γ) t}
    (he : PSOK P (PE e) (fun ρ (s : (mapTy (fSortCKA ℓ Pt) a).denote ⊕ (mapTy (fSortCKA ℓ Pt) b).denote) =>
      match s with | .inl x => Qa ρ x | .inr y => Qb ρ y) Be)
    (hl : PSOK (fun (ρ' : EnvP (a :: Γ)) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (PC cl) (fun (ρ' : EnvP (a :: Γ)) z => Q (envTl ρ') z) Bbody)
    (hr : PSOK (fun (ρ' : EnvP (b :: Γ)) => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (PC cr) (fun (ρ' : EnvP (b :: Γ)) z => Q (envTl ρ') z) Bbody) :
    PSOK P (PC (.caseSum e cl cr)) Q (Be + Bbody) := by
  unfold prngC prngE at *; exact cpaC_caseSum (I := prngTargetIface ℓ Pt) (M := prngMB ℓ Pt C Dh encPt encT idOf lam B0) he (fun _ _ _ h => h) (fun _ _ _ h => h) hl hr

theorem prng_orE {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {P : EnvP Γ → Prop} {Ba Bb : ℕ} {a b : Expr OO_p Γ .bool}
    (ha : PSOK P (PE a) (fun _ _ => True) Ba) (hb : PSOK P (PE b) (fun _ _ => True) Bb) :
    PSOK P (PE (orE a b)) (fun _ _ => True) (Ba + Bb) := by
  dsimp only [prngE, cpaE, orE, compilePureAuxExpr] at *
  exact liftReE_ite_u ha ((liftReE_bool (W := PrngG Pt) (K := K) (decT := decT) (hw0 := pos_of_ramWordWindow hWin)
    (I := prngTargetIface ℓ Pt) P true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le Bb)) hb

theorem prng_and {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {P : EnvP Γ → Prop} {Ba Bb : ℕ} {a b : Expr OO_p Γ .bool}
    (ha : PSOK P (PE a) (fun _ _ => True) Ba) (hb : PSOK P (PE b) (fun _ _ => True) Bb) :
    PSOK P (PE (.and a b)) (fun _ _ => True) (Ba + Bb) := by
  dsimp only [prngE, cpaE, compilePureAuxExpr] at *; exact (liftReE_and ha hb).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

theorem prng_not {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {P : EnvP Γ → Prop} {Qa : EnvP Γ → Bool → Prop} {Ba : ℕ} {a : Expr OO_p Γ .bool}
    (ha : PSOK P (PE a) Qa Ba) : PSOK P (PE (.not a)) (fun _ _ => True) Ba := by
  dsimp only [prngE, cpaE, compilePureAuxExpr] at *; exact (liftReE_not ha).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

theorem prng_pair {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {ta tb : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Qa : EnvP Γ → (mapTy (fSortCKA ℓ Pt) ta).denote → Prop} {Qb : EnvP Γ → (mapTy (fSortCKA ℓ Pt) tb).denote → Prop}
    {Ba Bb : ℕ} {a : Expr OO_p Γ ta} {b : Expr OO_p Γ tb}
    (ha : PSOK P (PE a) Qa Ba) (hb : PSOK P (PE b) Qb Bb) :
    PSOK P (PE (.pair a b)) (fun ρ (z : (mapTy (fSortCKA ℓ Pt) ta).denote × (mapTy (fSortCKA ℓ Pt) tb).denote) => Qa ρ z.1 ∧ Qb ρ z.2) (Ba + Bb) := by
  unfold prngE at *; exact cpaE_pair (I := prngTargetIface ℓ Pt) (M := prngMB ℓ Pt C Dh encPt encT idOf lam B0) ha hb

theorem prng_iteE_u {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {a : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) a).denote → Prop} {Bb Bbody : ℕ}
    {b : Expr OO_p Γ .bool} {et ef : Expr OO_p Γ a}
    (hb : PSOK P (PE b) (fun _ _ => True) Bb) (ht : PSOK P (PE et) Q Bbody) (hf : PSOK P (PE ef) Q Bbody) :
    PSOK P (PE (.ite b et ef)) Q (Bb + Bbody) := by
  dsimp only [prngE, cpaE, compilePureAuxExpr] at *; exact liftReE_ite_u hb ht hf

end PrngFirstOrderCombinators

noncomputable abbrev prngMkBnd (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :=
  mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) (I := prngTargetIface ℓ Pt) (I₁ := PrngShallowIface ℓ Pt)
    (prngMB ℓ Pt C Dh encPt encT idOf lam B0).sampMacro
    (prngMB ℓ Pt C Dh encPt encT idOf lam B0).queryMacro

abbrev prngVpInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (m : ℕ) :=
  VpInv (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss) (rsvT := .base .rs)
    (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost 0 maxForwardJumps 512 m

abbrev prngCgsInv (ℓ qep' q : ℕ) (Pt : Type) [BitCodec Pt] (m1 m2 : ℕ) :=
  CgsInv (ℓ := ℓ) (Pt := Pt) (prngVpInv ℓ Pt m1) qep' m2 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q)

abbrev prngEsInv (ℓ qep' q : ℕ) (Pt : Type) [BitCodec Pt] (m : ℕ) :=
  EsInv (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss) (rsvT := .base .rs)
    (hsT := PrngHsTy ℓ Pt) (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK
    0 maxForwardJumps qep' m (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q)

section PrngMkAndLifts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]


abbrev PrngMkESOK (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    (P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop)
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    (Q : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortCKA ℓ Pt) t).denote → Prop) (B : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) (prngSpecAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngSpecSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
    (cpaE (W := PrngG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin) (prngMkBnd ℓ Pt C Dh encPt encT idOf lam B0) e) Q B

abbrev PrngMkCSOK (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    (P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop)
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (PrngShallowIface ℓ Pt) Γ t)
    (Q : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortCKA ℓ Pt) t).denote → Prop) (B : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) (prngSpecAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngSpecSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
    (cpaC (W := PrngG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin) (prngMkBnd ℓ Pt C Dh encPt encT idOf lam B0) c) Q B

theorem prngNoOp (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Q : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    (hno : exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (prngMB ℓ Pt C Dh encPt encT idOf lam B0) e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q ρ ((compilePureAuxExpr (prngMB ℓ Pt C Dh encPt encT idOf lam B0) e).eval ρ)) :
    SessOK w (aEnc ℓ Pt) (prngSpecAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSpecSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (prngE hWin C K Dh encPt encT decT idOf lam B0 e) Q 0 :=
  liftReE_cpa_noOp (W := CryptoGames.PRFPRNG.spec (BitVec 256) Pt (BitVec 256))
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    (A := prngSpecAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (Wd := prngSpecSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
    (prngMB ℓ Pt C Dh encPt encT idOf lam B0) e hno hfits hpost

theorem prngSampBitC_sessOK (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    {Γx : List (Ty (Fig8CkaSig ℓ Pt))}
    {Px : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γx) → Prop} :
    SessOK w (aEnc ℓ Pt) (prngSpecAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSpecSiteD hWin hLawfulPt C K Dh encPt encT decT lam) Px
      (prngC hWin C K Dh encPt encT decT idOf lam B0 (.sample CKASamp.bit .unit)) (fun _ _ => True) 250 := by
  have h0 := liftReC_compilePureAuxComp_sample (W := PrngG Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    (SPre := fun _ _ => True) (SPost := fun _ _ _ => True) (Q := fun _ _ => True)
    (prngMB ℓ Pt C Dh encPt encT idOf lam B0) CKASamp.bit (.unit : Expr _ Γx .unit)
    (liftReE_unit (W := PrngG Pt) (K := K) (decT := decT) (hw0 := pos_of_ramWordWindow hWin) Px)
    (prngSamp_bit_sessOK_prngQC (ℓ := ℓ) (P := fun _ => True) hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam B0 ($ᵗ (BitVec 256)))
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
  exact sessOK_to_spec (sessOK_le h0 (by omega))

section ImplicitBridges

variable {hWin : RAMWordWindow w} {hLawfulPt : LawfulBitCodec Pt}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}

local notation "PSOK" =>
  SessOK w (aEnc ℓ Pt) (prngSpecAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngSpecSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
local notation "RSOK" =>
  SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
local notation "PE" => prngE hWin C K Dh encPt encT decT idOf lam B0
local notation "PC" => prngC hWin C K Dh encPt encT decT idOf lam B0
local notation "PMkE" => PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam B0
local notation "PMkC" => PrngMkCSOK hWin hLawfulPt C K Dh encPt encT decT idOf lam B0
local notation "EnvP" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation "OO_p" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0

theorem cpaE_mk_to_prngE {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {e : Expr OO_p Γ t}
    (h : PMkE P e Q B) : PSOK P (PE e) Q B := h

theorem prngE_to_cpaE_mk {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {e : Expr OO_p Γ t}
    (h : PSOK P (PE e) Q B) : PMkE P e Q B := h

theorem cpaC_mk_to_prngC {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {c : Comp OO_p (PrngShallowIface ℓ Pt) Γ t}
    (h : PMkC P c Q B) : PSOK P (PC c) Q B := h

private theorem prngC_to_cpaC_mk {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {c : Comp OO_p (PrngShallowIface ℓ Pt) Γ t}
    (h : PSOK P (PC c) Q B) : PMkC P c Q B := h

theorem cpaE_M_to_prngMkE {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {e : Expr OO_p Γ t}
    (h : PSOK P (cpaE (ℓ := ℓ) (Pt := Pt) (W := PrngG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin) (prngMkBnd ℓ Pt C Dh encPt encT idOf lam B0) e) Q B) :
    PMkE P e Q B := h

theorem prngE_to_cpaE_M {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {e : Expr OO_p Γ t}
    (h : PSOK P (PE e) Q B) :
    PSOK P (cpaE (ℓ := ℓ) (Pt := Pt) (W := PrngG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin) (prngMkBnd ℓ Pt C Dh encPt encT idOf lam B0) e) Q B := h

theorem prngMkC_to_cpaC_M {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {c : Comp OO_p (PrngShallowIface ℓ Pt) Γ t}
    (h : PMkC P c Q B) :
    PSOK P (cpaC (ℓ := ℓ) (Pt := Pt) (W := PrngG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin) (prngMkBnd ℓ Pt C Dh encPt encT idOf lam B0) c) Q B := h

theorem cpaC_M_to_prngC_le {B₀ B : ℕ} {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {c : Comp OO_p (PrngShallowIface ℓ Pt) Γ t}
    (h : PSOK P (cpaC (ℓ := ℓ) (Pt := Pt) (W := PrngG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin) (prngMkBnd ℓ Pt C Dh encPt encT idOf lam B0) c) Q B₀)
    (hB : B₀ ≤ B) : PSOK P (PC c) Q B := sessOK_le h hB

theorem hook_in {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {e : Expr OO_p Γ t}
    (h : PMkE P e Q B) :
    RSOK P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (compilePureAuxExpr (prngMB ℓ Pt C Dh encPt encT idOf lam B0) e)) Q B := sessOK_of_spec h

theorem hook_out {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {c : Comp OO_p (PrngShallowIface ℓ Pt) Γ t}
    (h : RSOK P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (compilePureAuxComp (prngMB ℓ Pt C Dh encPt encT idOf lam B0) c)) Q B) :
    PMkC P c Q B := sessOK_to_spec h

theorem prngE_to_lift {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {e : Expr OO_p Γ t}
    (h : PSOK P (PE e) Q B) :
    RSOK P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (compilePureAuxExpr (prngMB ℓ Pt C Dh encPt encT idOf lam B0) e)) Q B := sessOK_of_spec h

theorem lift_to_prngE {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {e : Expr OO_p Γ t}
    (h : RSOK P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (compilePureAuxExpr (prngMB ℓ Pt C Dh encPt encT idOf lam B0) e)) Q B) :
    PSOK P (PE e) Q B := sessOK_to_spec h

theorem lift_to_prngC {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {c : Comp OO_p (PrngShallowIface ℓ Pt) Γ t}
    (h : RSOK P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (compilePureAuxComp (prngMB ℓ Pt C Dh encPt encT idOf lam B0) c)) Q B) :
    PSOK P (PC c) Q B := sessOK_to_spec h

theorem liftReC_cpa_of_prngC {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} {P : EnvP Γ → Prop}
    {Q : EnvP Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {c : Comp OO_p (PrngShallowIface ℓ Pt) Γ t}
    (h : PSOK P (PC c) Q B) :
    RSOK P (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (compilePureAuxComp
        (⟨fSortCKA ℓ Pt, (prngMB ℓ Pt C Dh encPt encT idOf lam B0).opMacro,
          (prngMB ℓ Pt C Dh encPt encT idOf lam B0).sampMacro,
          (prngMB ℓ Pt C Dh encPt encT idOf lam B0).queryMacro⟩ :
          PureAuxBundle (Fig8CkaSig ℓ Pt) (atomicSig ℓ Pt) OO_p (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (PrngShallowIface ℓ Pt) (withAtomicSmp (prngTargetIface ℓ Pt)) (.prod IdKey IdKey)) c)) Q B := by
  rw [← liftReC_eq_kitLiftC]; exact sessOK_of_spec h

end ImplicitBridges
end PrngMkAndLifts

/-! ### Extracted Hook Callbacks & Arithmetic Step-Budget Lemmas -/

local macro "callPrngEngine " fn:ident ℓ:ident w:ident q:ident Pt:ident hWin:ident hLawfulPt:ident
    C:ident K:ident idOf:ident Dh:ident encPt:ident encT:ident decT:ident lam:ident : term =>
  `($fn (ℓ := $ℓ) (w := $w) (Pt := $Pt) (W := PrngG $Pt)
      (C := $C) (K := $K) (Dh := $Dh) (encPt := $encPt) (encT := $encT) (decT := $decT) (lam := $lam)
      (idOf := $idOf) (B0 := prngBmax $q) (I := prngTargetIface $ℓ $Pt) (hw0 := pos_of_ramWordWindow $hWin)
      (A := prngSpecAns (ℓ := $ℓ) $hWin $C $K $Dh $encPt $encT $decT $lam)
      (Wd := prngSpecSiteD $hWin $hLawfulPt $C $K $Dh $encPt $encT $decT $lam)
      (I₁ := PrngShallowIface $ℓ $Pt)
      (sMac := (prngMB $ℓ $Pt $C $Dh $encPt $encT $idOf $lam (prngBmax $q)).sampMacro)
      (qMac := (prngMB $ℓ $Pt $C $Dh $encPt $encT $idOf $lam (prngBmax $q)).queryMacro))

theorem prngRrMsgOK_split {Pt : Type} {q ℓ n : ℕ} (idx : ℕ) (mOut : CM ℓ Pt)
    (h : prngRrMsgOK q ℓ n (idx, mOut)) :
    idx ≤ prngBmax q ∧ mOut.1.2.1.length ≤ prngMOutCap ℓ n ∧ optBytesLen mOut.1.2.2.2 ≤ prngMOutCap ℓ n :=
  ⟨h.1, le_trans (Nat.le_add_right _ _) h.2, le_trans (Nat.le_add_left _ _) h.2⟩

private def prngStepCap (ℓ n q : ℕ) : ℕ := 500 * n + 200000 * ℓ + 2 ^ 38 * (q + 2)
private theorem prngStepCap_le_fig8XS {ℓ n q : ℕ} : prngStepCap ℓ n q ≤ fig8XS ℓ n q := by dsimp only [prngStepCap, fig8XS]; norm_num; linarith

private theorem prngPrivStep_le_fig8XS {ℓ n q k : ℕ} (hℓ : ℓ < 10 ^ 6) (hk : k ≤ q) :
    0 + 0 + max (52000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ))
      (max (52000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ))
        (max (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 11000000 + prngFsRecvBudget ℓ n +
            (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000)))
          (max (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 11000000 + prngFsRecvBudget ℓ n) 0))) ≤
      fig8XS ℓ n q := by
  have hkB : k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) ≤ q * 48000000 := by norm_num at hℓ ⊢; nlinarith
  have hSend : 52000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ) ≤ prngStepCap ℓ n q := by
    have hm : max (50000 + 10000 + 10000) (prngFsSendBudget ℓ) ≤ prngFsSendBudget ℓ := Nat.max_le.mpr ⟨by dsimp only [prngFsSendBudget]; omega, le_rfl⟩
    dsimp only [prngStepCap, prngFsSendBudget] at hm ⊢; norm_num; linarith
  have hDl : k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 11000000 + prngFsRecvBudget ℓ n +
      (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000)) ≤ prngStepCap ℓ n q := by
    dsimp only [prngStepCap, prngFsRecvBudget]; norm_num; linarith
  simp only [Nat.zero_add]
  exact le_trans (Nat.max_le.mpr ⟨hSend, Nat.max_le.mpr ⟨hSend, Nat.max_le.mpr ⟨hDl, Nat.max_le.mpr ⟨le_trans (Nat.le_add_right _ _) hDl, Nat.zero_le _⟩⟩⟩⟩) prngStepCap_le_fig8XS

theorem prngAuthStep_le_fig8XS {ℓ n q k : ℕ} (hℓ : ℓ < 10 ^ 6) (hk : k ≤ q) :
    max (3250000 * (q + 1) + 55000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ))
      (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 3250000 * (q + 1) + 33250000 + prngFsRecvBudget ℓ n +
        (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000))) ≤ fig8XS ℓ n q := by
  have hkB : k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) ≤ q * 48000000 := by norm_num at hℓ ⊢; nlinarith
  have hSend : 3250000 * (q + 1) + 55000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ) ≤ prngStepCap ℓ n q := by
    have hm : max (50000 + 10000 + 10000) (prngFsSendBudget ℓ) ≤ prngFsSendBudget ℓ := Nat.max_le.mpr ⟨by dsimp only [prngFsSendBudget]; omega, le_rfl⟩
    dsimp only [prngStepCap, prngFsSendBudget] at hm ⊢; norm_num; linarith
  have hRecv : k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 3250000 * (q + 1) + 33250000 + prngFsRecvBudget ℓ n +
      (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000)) ≤ prngStepCap ℓ n q := by
    dsimp only [prngStepCap, prngFsRecvBudget]; norm_num; linarith
  exact le_trans (Nat.max_le.mpr ⟨hSend, hRecv⟩) prngStepCap_le_fig8XS

theorem prngPrivInit_le_fig8XI {ℓ q : ℕ} : 560000 + 30000250 ≤ fig8XI ℓ q := by dsimp only [fig8XI]; norm_num; linarith
theorem prngAuthInit_le_fig8XI {ℓ q : ℕ} : 560000 + (3250000 * (q + 1) + 35000250) ≤ fig8XI ℓ q := by dsimp only [fig8XI]; norm_num; linarith
private theorem prngFin250_le_fig8XF : 0 + 0 + (0 + 250) ≤ fig8XF := by dsimp only [fig8XF]; norm_num
theorem prngFin0_le_fig8XF : 0 + 0 ≤ fig8XF := by dsimp only [fig8XF]; norm_num

section PrngHookCallbacks

variable {ℓ w n qep q qep' k : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
  (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "OO_q" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)
local notation "EnvP" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation "PMkE" => PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q)
local notation "PMkC" => PrngMkCSOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q)
local notation "PSOK" =>
  SessOK w (aEnc ℓ Pt) (prngSpecAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngSpecSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
local notation "PE" => prngE hWin C K Dh encPt encT decT idOf lam (prngBmax q)
local notation "PC" => prngC hWin C K Dh encPt encT decT idOf lam (prngBmax q)
local notation "MkBndQ" => prngMkBnd ℓ Pt C Dh encPt encT idOf lam (prngBmax q)

include hWin hLawfulPt C K idOf Dh encPt encT decT lam

private theorem prng_startSend_cb (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (mo : Mode) (htStarFit : Fits w mo.tStar) (htHFit : Fits w mo.tH)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr OO_q Γh (PrngHsTy ℓ Pt)) (ctxE : Expr OO_q Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_q Γh .bool)
    (tE : Expr OO_q Γh .nat) (γE : Expr OO_q Γh (.base .γ)) (σE : Expr OO_q Γh (.opt (.base .sig))) (rE : Expr OO_q Γh (.opt (.base .ccoins)))
    (hh : PMkE Ph hE (fun _ hv => prngHsOK k hv) 0) (_ : PMkE Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt k (k + 1) gv) 0)
    (_ : PMkE Ph pE (fun _ _ => True) 0) (ht0 : PMkE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hγ : PMkE Ph γE (fun _ _ => True) 0) (hσ : PMkE Ph σE (fun _ _ => True) 0) (hr : PMkE Ph rE (fun _ _ => True) 0) :
    PMkC Ph ((hooksPRNGC (prngBmax q) mo).startSend hE ctxE pE tE γE σE rE)
      (fun _ y => prngHsOK (k + 1) y.2 ∧ ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) → (BitCodec.encode T').length ≤ 512 ∧ True ∧ True ∧ prngSsvOK k ss) 52000000 :=
  hook_out ((prngStartSendC_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam mo htStarFit htHFit hE ctxE pE tE γE σE rE (hook_in hh) (hook_in ht0) (hook_in hγ) (hook_in hσ) (hook_in hr)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

private theorem prng_fsSend_cb (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (mo : Mode) (hk_le : k ≤ q)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr OO_q Γh (PrngHsTy ℓ Pt)) (ctxE : Expr OO_q Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_q Γh .bool)
    (tE : Expr OO_q Γh .nat) (ssE : Expr OO_q Γh (.base .ss)) (hdrE : Expr OO_q Γh (PrngHdrTy ℓ Pt))
    (mE : Expr OO_q Γh (.base .msg)) (pairE : Expr OO_q Γh (.opt (.prod (.base .msg) (.base .msg))))
    (hh : PMkE Ph hE (fun _ hv => prngHsOK (k + 1) hv) 0) (_ : PMkE Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt k (k + 1) gv) 0)
    (_ : PMkE Ph pE (fun _ _ => True) 0) (_ : PMkE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hss : PMkE Ph ssE (fun _ ssv => prngSsvOK k ssv) 0) (hhdr : PMkE Ph hdrE (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) 0)
    (hm0 : PMkE Ph mE (fun _ mv => prngMOK mv) 0) (_ : PMkE Ph pairE (fun _ _ => True) 0) :
    PMkC Ph ((hooksPRNGC (prngBmax q) mo).fsSend hE ctxE pE tE ssE hdrE mE pairE)
      (fun _ y => prngHsOK (k + 1) y.2 ∧ ∀ v' ct, y.1 = some (v', ct) → prngSsvOK (k + 1) v' ∧ prngCtOK ct) (prngFsSendBudget ℓ) :=
  hook_out ((prngFsSendC_sessOK_prngQC hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT idOf lam hk_le hE ctxE pE tE ssE hdrE mE pairE (hook_in hh) (hook_in hss) (hook_in hhdr) (hook_in hm0)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

private theorem prng_startRecv_cb (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (mo : Mode) (htStarFit : Fits w mo.tStar)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr OO_q Γh (PrngHsTy ℓ Pt)) (ctxE : Expr OO_q Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_q Γh .bool)
    (tE : Expr OO_q Γh .nat) (γE : Expr OO_q Γh (.base .γ)) (σE : Expr OO_q Γh (.opt (.base .sig))) (tnE : Expr OO_q Γh (.base .t))
    (hh : PMkE Ph hE (fun _ hv => prngHsOK k hv) 0) (_ : PMkE Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt k k gv) 0)
    (_ : PMkE Ph pE (fun _ _ => True) 0) (ht0 : PMkE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hγ : PMkE Ph γE (fun _ _ => True) 0) (_ : PMkE Ph σE (fun _ _ => True) 0) (htn : PMkE Ph tnE (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) 0) :
    PMkC Ph ((hooksPRNGC (prngBmax q) mo).startRecv hE ctxE pE tE γE σE tnE)
      (fun _ y => prngHsOK k y.2 ∧ ∀ inner γ' σ' rs, y.1 = some inner → inner = some (γ', σ', rs) → True ∧ True ∧ prngRsvOK k rs ∧ prngRsvCost rs = 0) 11000000 :=
  hook_out ((prngStartRecvC_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam mo htStarFit hE ctxE pE tE γE σE tnE (hook_in hh) (hook_in ht0) (hook_in hγ) (hook_in htn)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

private theorem prng_fsRecv_cb (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (mo : Mode) (hk_le : k ≤ q)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr OO_q Γh (PrngHsTy ℓ Pt)) (ctxE : Expr OO_q Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_q Γh .bool)
    (tE : Expr OO_q Γh .nat) (rsE : Expr OO_q Γh (.base .rs)) (hdrE : Expr OO_q Γh (PrngHdrTy ℓ Pt))
    (eE : Expr OO_q Γh (.base .ct)) (recE : Expr OO_q Γh (.opt (PrngRecTy ℓ Pt)))
    (hh : PMkE Ph hE (fun _ hv => prngHsOK k hv) 0) (_ : PMkE Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt k k gv) 0)
    (_ : PMkE Ph pE (fun _ _ => True) 0) (_ : PMkE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hrs : PMkE Ph rsE (fun ρ rsv => prngRsvOK k rsv ∧ rsv = (compilePureAuxExpr MkBndQ rsE).eval ρ) 0)
    (hhdr : PMkE Ph hdrE (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) 0)
    (he : PMkE Ph eE (fun _ (ev : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ev.2.1.1.length ≤ prngWLen ℓ n) 0)
    (_ : PMkE Ph recE (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep' k (prngRawCap ℓ) (prngMCap ℓ) 512 r1) 0) :
    PMkC Ph ((hooksPRNGC (prngBmax q) mo).fsRecv hE ctxE pE tE rsE hdrE eE recE)
      (fun ρh y => prngHsOK (k + 1) y.2 ∧ ∀ inner v' idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
        prngRsvOK (k + 1) v' ∧ prngRsvCost v' ≤ prngRsvCost ((compilePureAuxExpr MkBndQ rsE).eval ρh) + maxForwardJumps ∧ prngRrMsgOK q ℓ n (idx, mOut))
      (prngFsRecvBudget ℓ n) :=
  hook_out ((prngFsRecvC_sessOK_prngQC hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT idOf lam hk_le hE ctxE pE tE rsE hdrE eE recE (hook_in hh) (hook_in hrs) (hook_in hhdr) (hook_in he)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

private theorem prng_commit_cb (mo : Mode) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr OO_q Γh (PrngHsTy ℓ Pt)) (ctxE : Expr OO_q Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_q Γh .bool)
    (oldE newE : Expr OO_q Γh (PrngVpTy ℓ Pt))
    (hh : PMkE Ph hE (fun _ hv => prngHsOK (k + 1) hv) 0) (_ : PMkE Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt (k + 1) (k + 1) gv) 0)
    (_ : PMkE Ph pE (fun _ _ => True) 0) (_ : PMkE Ph oldE (fun _ ov => prngVpInv ℓ Pt k ov) 0) (hnew : PMkE Ph newE (fun _ nv => prngVpInv ℓ Pt (k + 1) nv) 0) :
    PMkC Ph ((hooksPRNGC (prngBmax q) mo).commit hE ctxE pE oldE newE)
      (fun _ y => prngHsOK (k + 1) y.2 ∧ ∀ new', y.1 = some new' → prngVpInv ℓ Pt (k + 1) new') 0 :=
  hook_out ((prngCommitC_sessOK_prngQC hWin hLawfulPt C K Dh encPt encT decT idOf lam hE ctxE pE oldE newE (hook_in hh) (hook_in hnew)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

private theorem prng_reveal_cb (mo : Mode) (hk_le : k ≤ q) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr OO_q Γh (PrngHsTy ℓ Pt)) (ctxE : Expr OO_q Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_q Γh .bool) (vpE : Expr OO_q Γh (PrngVpTy ℓ Pt))
    (hh : PMkE Ph hE (fun _ hv => prngHsOK k hv) 0) (_ : PMkE Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt k k gv) 0)
    (_ : PMkE Ph pE (fun _ _ => True) 0) (hvp : PMkE Ph vpE (fun _ v => prngVpInv ℓ Pt k v) 0) :
    PMkC Ph ((hooksPRNGC (prngBmax q) mo).reveal hE ctxE pE vpE)
      (fun _ y => prngHsOK (k + 1) y.2 ∧ ∀ st, y.1 = some st → prngPsOK q st) 0 :=
  hook_out ((prngRevealC_sessOK_prngQC hWin hLawfulPt C K Dh encPt encT decT idOf lam hk_le hE ctxE pE vpE (hook_in hh) (hook_in hvp)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

end PrngHookCallbacks

section PbaHookCallbacks

variable {ℓ w n qep q qep' k : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "EnvP" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)

theorem pba_startSend_cb (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hk_le : k ≤ q) (tL : Option ℕ) (t : ℕ) (htL : ∀ l, tL = some l → Fits w l) (ht0 : Fits w t) (htH : Fits w (healEpoch tL))
    (hkHooks : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hStartEq : ∀ {Γ'}, hkHooks.startSend (Γ' := Γ') = prngBucketAuthStartSendC (q + 1) tL t)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (PbaHsTy ℓ Pt)) (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .bool) (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.base .γ)) (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.opt (.base .sig)))
    (rE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.opt (.base .ccoins)))
    (hh : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph hE (fun _ hv => pbaHsOK k hv) 0)
    (hctx : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt k (k + 1) gv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph pE (fun _ _ => True) 0)
    (ht_arg : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hγ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph γE (fun _ _ => True) 0)
    (hσ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph σE (fun _ _ => True) 0)
    (hr : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph rE (fun _ _ => True) 0) :
    PrngMkCSOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph (hkHooks.startSend hE ctxE pE tE γE σE rE)
      (fun _ y => pbaHsOK (k + 1) y.2 ∧ ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) → (BitCodec.encode T').length ≤ 512 ∧ True ∧ True ∧ prngSsvOK k ss)
      (3250000 * (q + 1) + 55000000) := by
  rw [hStartEq]
  exact hook_out ((prngBucketAuthStartSendC_sessOK_prngQC hWin hW hLawfulPt hPt C K Dh encPt encT decT idOf lam hk_le tL t htL ht0 htH hE ctxE pE tE γE σE rE
    (hook_in hh) (hook_in (hctx.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)) (hook_in ht_arg) (hook_in hγ) (hook_in hσ) (hook_in hr)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

theorem pba_fsSend_cb (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (hk_le : k ≤ q)
    (hkHooks : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hFsSendEq : ∀ {Γ'}, hkHooks.fsSend (Γ' := Γ') = prngBucketAuthFsSendC)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (PbaHsTy ℓ Pt)) (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .bool) (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .nat)
    (ssE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.base .ss)) (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (PrngHdrTy ℓ Pt))
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.base .msg)) (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.opt (.prod (.base .msg) (.base .msg))))
    (hh : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph hE (fun _ hv => pbaHsOK (k + 1) hv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt k (k + 1) gv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph pE (fun _ _ => True) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hss : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph ssE (fun _ ssv => prngSsvOK k ssv) 0)
    (hhdr : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph hdrE (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) 0)
    (hm0 : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph mE (fun _ mv => prngMOK mv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph pairE (fun _ _ => True) 0) :
    PrngMkCSOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph (hkHooks.fsSend hE ctxE pE tE ssE hdrE mE pairE)
      (fun _ y => pbaHsOK (k + 1) y.2 ∧ ∀ v' ct, y.1 = some (v', ct) → prngSsvOK (k + 1) v' ∧ prngCtOK ct) (prngFsSendBudget ℓ) := by
  rw [hFsSendEq]
  exact hook_out ((prngBucketAuthFsSendC_sessOK_prngQC hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT idOf lam hk_le hE ctxE pE tE ssE hdrE mE pairE (hook_in hh) (hook_in hss) (hook_in hhdr) (hook_in hm0)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

theorem pba_forgedStartRecv_cb (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hk_le : k ≤ q) (tL : Option ℕ) (t : ℕ) (hqep1Fit : Fits w (qep' + 1)) (htL3Fit : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 3))
    (ht0Fit : Fits w t) (htHFit : Fits w (healEpoch tL))
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (PbaHsTy ℓ Pt)) (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .bool) (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.base .γ)) (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.opt (.base .sig)))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.base .t))
    (hh : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph hE (fun _ hv => pbaHsOK k hv) 0)
    (hctx : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt k k gv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph pE (fun _ _ => True) 0)
    (ht_arg : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hγ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph γE (fun _ _ => True) 0)
    (hσ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph σE (fun _ _ => True) 0)
    (htn : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph tnE (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) 0) :
    PrngMkCSOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph
      ((hooksPRNGBucketAuthForgedHdrC (q + 1) (prngBmax q) 1 qep' tL t).startRecv hE ctxE pE tE γE σE tnE)
      (fun _ y => pbaHsOK (k + 1) y.2 ∧ ∀ inner γ' σ' rs, y.1 = some inner → inner = some (γ', σ', rs) → True ∧ True ∧ prngRsvOK k rs ∧ prngRsvCost rs = 0)
      (3250000 * (q + 1) + 30000000) :=
  hook_out ((prngBucketAuthStartRecvC_sessOK_prngQC hWin hW hLawfulPt hPt C K Dh encPt encT decT idOf lam hk_le tL t hqep1Fit htL3Fit ht0Fit htHFit
    hE ctxE pE tE γE σE tnE (hook_in hh) (hook_in (hctx.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (hook_in ht_arg) (hook_in hγ) (hook_in hσ) (hook_in htn)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

theorem pba_mainStartRecv_cb (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (t : ℕ) (hqep1Fit : Fits w (qep' + 1)) (htL3Fit : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 3)) (htHFit : Fits w (healEpoch tL))
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (PbaHsTy ℓ Pt)) (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .bool) (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .nat)
    (γE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.base .γ)) (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.opt (.base .sig)))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.base .t))
    (hh : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph hE (fun _ hv => pbaHsOK k hv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt k k gv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph pE (fun _ _ => True) 0)
    (ht_arg : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hγ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph γE (fun _ _ => True) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph σE (fun _ _ => True) 0)
    (htn : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph tnE (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) 0) :
    PrngMkCSOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph
      ((hooksPRNGBucketAuthMainC (q + 1) (prngBmax q) 1 qep' tL t).startRecv hE ctxE pE tE γE σE tnE)
      (fun _ y => pbaHsOK k y.2 ∧ ∀ inner γ' σ' rs, y.1 = some inner → inner = some (γ', σ', rs) → True ∧ True ∧ prngRsvOK k rs ∧ prngRsvCost rs = 0) 7000000 :=
  hook_out ((prngBucketAuthMainStartRecvC_sessOK_prngQC (q := q) hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam tL hqep1Fit htL3Fit htHFit
    hE ctxE pE tE γE σE tnE (hook_in hh) (hook_in ht_arg) (hook_in hγ) (hook_in htn)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

theorem pba_forgedFsRecv_cb (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hk_le : k ≤ q) (tL : Option ℕ) (t : ℕ) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (PbaHsTy ℓ Pt)) (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .bool) (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .nat)
    (rsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.base .rs)) (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (PrngHdrTy ℓ Pt))
    (eE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.base .ct)) (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.opt (PrngRecTy ℓ Pt)))
    (hh : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph hE (fun _ hv => pbaHsOK (k + 1) hv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt k k gv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph pE (fun _ _ => True) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hrs : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph rsE
      (fun ρ rsv => prngRsvOK k rsv ∧ rsv = (compilePureAuxExpr (mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) (B0 := prngBmax q) (I := prngTargetIface ℓ Pt) (I₁ := PrngShallowIface ℓ Pt) (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro) rsE).eval ρ) 0)
    (hhdr : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph hdrE (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) 0)
    (he : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph eE (fun _ (ev : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ev.2.1.1.length ≤ prngWLen ℓ n) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph recE (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep' k (prngRawCap ℓ) (prngMCap ℓ) 512 r1) 0) :
    PrngMkCSOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph
      ((hooksPRNGBucketAuthForgedHdrC (q + 1) (prngBmax q) 1 qep' tL t).fsRecv hE ctxE pE tE rsE hdrE eE recE)
      (fun ρh y => pbaHsOK (k + 1) y.2 ∧ ∀ inner v' idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
        prngRsvOK (k + 1) v' ∧ prngRsvCost v' ≤ prngRsvCost ((compilePureAuxExpr (mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) (B0 := prngBmax q) (I := prngTargetIface ℓ Pt) (I₁ := PrngShallowIface ℓ Pt) (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro) rsE).eval ρh) + maxForwardJumps ∧ prngRrMsgOK q ℓ n (idx, mOut))
      (prngFsRecvBudget ℓ n) :=
  hook_out ((prngBucketAuthFsRecvC_sessOK_prngQC hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT idOf lam hk_le hE ctxE pE tE rsE hdrE eE recE (hook_in hh) (hook_in hrs) (hook_in hhdr) (hook_in he)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

theorem pba_mainFsRecv_cb (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hk_le : k ≤ q) (tL : Option ℕ) (t : ℕ) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (PbaHsTy ℓ Pt)) (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .bool) (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .nat)
    (rsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.base .rs)) (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (PrngHdrTy ℓ Pt))
    (eE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.base .ct)) (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (.opt (PrngRecTy ℓ Pt)))
    (hh : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph hE (fun _ hv => pbaHsOK k hv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt k k gv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph pE (fun _ _ => True) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hrs : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph rsE
      (fun ρ rsv => prngRsvOK k rsv ∧ rsv = (compilePureAuxExpr (mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) (B0 := prngBmax q) (I := prngTargetIface ℓ Pt) (I₁ := PrngShallowIface ℓ Pt) (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro) rsE).eval ρ) 0)
    (hhdr : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph hdrE (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) 0)
    (he : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph eE (fun _ (ev : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ev.2.1.1.length ≤ prngWLen ℓ n) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph recE (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep' k (prngRawCap ℓ) (prngMCap ℓ) 512 r1) 0) :
    PrngMkCSOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph
      ((hooksPRNGBucketAuthMainC (q + 1) (prngBmax q) 1 qep' tL t).fsRecv hE ctxE pE tE rsE hdrE eE recE)
      (fun ρh y => pbaHsOK (k + 1) y.2 ∧ ∀ inner v' idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
        prngRsvOK (k + 1) v' ∧ prngRsvCost v' ≤ prngRsvCost ((compilePureAuxExpr (mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) (B0 := prngBmax q) (I := prngTargetIface ℓ Pt) (I₁ := PrngShallowIface ℓ Pt) (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro) rsE).eval ρh) + maxForwardJumps ∧ prngRrMsgOK q ℓ n (idx, mOut))
      (prngFsRecvBudget ℓ n) :=
  hook_out ((prngBucketAuthFsRecvC_sessOK_prngQC hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT idOf lam hk_le hE ctxE pE tE rsE hdrE eE recE (hook_in hh) (hook_in hrs) (hook_in hhdr) (hook_in he)).conseq (fun _ h => h) (fun _ _ _ ⟨hh', hrest⟩ => ⟨pbaInvMono.hs_mono (Nat.le_succ k) hh', hrest⟩) (by omega))

theorem pba_commit_cb (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hkHooks : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hCommitEq : ∀ {Γ'}, hkHooks.commit (Γ' := Γ') = prngBucketAuthCommitC)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (PbaHsTy ℓ Pt)) (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh .bool) (oldE newE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) Γh (PrngVpTy ℓ Pt))
    (hh : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph hE (fun _ hv => pbaHsOK (k + 1) hv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph ctxE (fun _ gv => prngCgsInv ℓ qep' q Pt (k + 1) (k + 1) gv) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph pE (fun _ _ => True) 0)
    (_ : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph oldE (fun _ ov => prngVpInv ℓ Pt k ov) 0)
    (hnew : PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph newE (fun _ nv => prngVpInv ℓ Pt (k + 1) nv) 0) :
    PrngMkCSOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) Ph (hkHooks.commit hE ctxE pE oldE newE)
      (fun _ y => pbaHsOK (k + 1) y.2 ∧ ∀ new', y.1 = some new' → prngVpInv ℓ Pt (k + 1) new') 0 := by
  rw [hCommitEq]
  exact hook_out ((prngBucketAuthCommitC_sessOK_prngQC hWin hLawfulPt C K Dh encPt encT decT idOf lam hE ctxE pE oldE newE (hook_in hh) (hook_in hnew)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

end PbaHookCallbacks

attribute [local irreducible] prngE prngC

section PrngPrivCore

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
  (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "OO_q" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)
local notation "EnvP" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation "PSOK" =>
  SessOK w (aEnc ℓ Pt) (prngSpecAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngSpecSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
local notation "RSOK" =>
  SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
local notation "PE" => prngE hWin C K Dh encPt encT decT idOf lam (prngBmax q)
local notation "PC" => prngC hWin C K Dh encPt encT decT idOf lam (prngBmax q)
local notation "PNoOp" => prngNoOp (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q)

include hWin hLawfulPt C K idOf Dh encPt encT decT lam

private theorem redPRNGPriv_trCb_sessOK (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ} (mo : Mode) (hk_le : k ≤ q)
    (hf : EngineFits w (q + 1) 3 qep' k maxForwardJumps (prngBmax q) mo.policy)
    (htStarFit : Fits w mo.tStar) (htHFit : Fits w mo.tH)
    {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : EnvP Γx → Prop}
    (esE : Expr OO_q Γx (PrngEsTy ℓ Pt)) (xE : Expr OO_q Γx (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (hes : PSOK Px (PE esE) (fun _ ev => prngEsInv ℓ qep' q Pt k ev) 0)
    (hx : PSOK Px (PE xE) (fun _ (av : Bool × CM ℓ Pt × Option (BitVec 256)) => prngMOK av.2.1 ∧ True) 0) :
    PSOK Px (PC (transmitEC (hooksPRNGC (prngBmax q) mo) (q + 1) (2 + 1) qep' mo.policy esE xE))
      (fun _ out => prngEsInv ℓ qep' q Pt (k + 1) out.2 ∧ ∀ hc, out.1 = some hc → hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ prngCtOK hc.2)
      (52000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ)) := by
  have hLit := prngSiteD_pure_lit_bounds (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam
  exact prng_le (cpaC_mk_to_prngC ((callPrngEngine transmitEC_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
    prngInvMono (hooksPRNGC (prngBmax q) mo) hf (hsMid := prngHsOK (k + 1)) (fun _ _ => trivial) (fun _ _ => trivial)
    hLit.1 hLit.2.1 hLit.2.2.1 (rOK := fun _ => True) (mOK := prngMOK) (pairOK := fun _ => True) (ctOK := prngCtOK) trivial
    (by dsimp only [prngCtOK]; simp) (fun _ hm => hm) (fun _ hc => hc)
    (fun hE ctxE pE tE γE σE rE => prng_startSend_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt mo htStarFit htHFit hE ctxE pE tE γE σE rE)
    (fun hE ctxE pE tE ssE hdrE mE pairE => prng_fsSend_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le hE ctxE pE tE ssE hdrE mE pairE)
    (Γ := Γx) (P := Px) (es := esE) (arg := xE) (prngE_to_cpaE_mk hes) (prngE_to_cpaE_mk hx))) (by omega)

private theorem redPRNGPriv_chCb_sessOK (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ} (mo : Mode) (hk_le : k ≤ q)
    (hf : EngineFits w (q + 1) 3 qep' k maxForwardJumps (prngBmax q) mo.policy)
    (htStarFit : Fits w mo.tStar) (htHFit : Fits w mo.tH)
    {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : EnvP Γx → Prop}
    (esE : Expr OO_q Γx (PrngEsTy ℓ Pt)) (xE : Expr OO_q Γx (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (hes : PSOK Px (PE esE) (fun _ ev => prngEsInv ℓ qep' q Pt k ev) 0)
    (hx : PSOK Px (PE xE) (fun _ (av : Bool × CM ℓ Pt × CM ℓ Pt × Option (BitVec 256)) => prngMOK av.2.1 ∧ prngMOK av.2.2.1 ∧ True) 0) :
    PSOK Px (PC (challEC (hooksPRNGC (prngBmax q) mo) (q + 1) (2 + 1) qep' (modeCfgEC _ mo) mo.policy esE xE))
      (fun _ out => prngEsInv ℓ qep' q Pt (k + 1) out.2 ∧ ∀ hc, out.1 = some hc → hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ prngCtOK hc.2)
      (52000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ)) := by
  have hLit := prngSiteD_pure_lit_bounds (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam
  exact prng_le (cpaC_mk_to_prngC ((callPrngEngine challEC_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
    prngInvMono (hooksPRNGC (prngBmax q) mo) (modeCfgEC _ mo) hf (hsMid := prngHsOK (k + 1)) (fun _ _ => trivial) (fun _ _ => trivial)
    hLit.1 hLit.2.1 hLit.2.2.1 (rOK := fun _ => True) (mOK := prngMOK) (pairOK := fun _ => True) (ctOK := prngCtOK) (fun _ _ _ _ => trivial)
    (by dsimp only [prngCtOK]; simp) (fun _ hm => hm) (fun _ hc => hc)
    (fun e he => (callPrngEngine modeCfgEC_challOKE_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam) mo htStarFit he)
    (fun _ b m0 m1 hb hm0 hm1 => sessOK_le ((callPrngEngine modeCfgEC_challMsgE_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam) mo hb hm0 hm1) (by omega))
    (fun hE ctxE pE tE γE σE rE => prng_startSend_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt mo htStarFit htHFit hE ctxE pE tE γE σE rE)
    (fun hE ctxE pE tE ssE hdrE mE pairE => prng_fsSend_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le hE ctxE pE tE ssE hdrE mE pairE)
    (Γ := Γx) (P := Px) (es := esE) (arg := xE) (prngE_to_cpaE_mk hes) (prngE_to_cpaE_mk hx))) (by omega)

private theorem redPRNGPriv_dlCb_sessOK (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ} (mo : Mode) (hk_le : k ≤ q)
    (hf : EngineFits w (q + 1) 3 qep' k maxForwardJumps (prngBmax q) mo.policy) (htStarFit : Fits w mo.tStar)
    {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : EnvP Γx → Prop}
    (esE : Expr OO_q Γx (PrngEsTy ℓ Pt)) (xE : Expr OO_q Γx (.prod .bool (PrngHdrCtTy ℓ Pt)))
    (hes : PSOK Px (PE esE) (fun _ ev => prngEsInv ℓ qep' q Pt k ev) 0)
    (hx : PSOK Px (PE xE) (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ prngWLen ℓ n) 0) :
    PSOK Px (PC (deliverEC (hooksPRNGC (prngBmax q) mo) (q + 1) maxForwardJumps (modeCfgEC _ mo) esE xE))
      (fun _ out => prngEsInv ℓ qep' q Pt (k + 1) out.2 ∧ ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
        t' ≤ k + 1 ∧ i' ≤ prngBmax q ∧ (∀ m', mo' = some m' → prngRrMsgOK q ℓ n (i', m')))
      (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 11000000 + prngFsRecvBudget ℓ n +
        (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000))) := by
  have hkBmax : k ≤ prngBmax q := le_trans hk_le (q_le_prngBmax q)
  obtain ⟨_, _, _, _, _, hsFitE, hℓFit, hmFit⟩ := fits_prngRecv_and_eq hWin hℓ hW
  have hLit := prngSiteD_pure_lit_bounds (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam
  exact prng_le (cpaC_mk_to_prngC ((callPrngEngine deliverEC_hsMid_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
    prngInvMono (hooksPRNGC (prngBmax q) mo) (modeCfgEC _ mo) hf hkBmax (hsMid := prngHsOK k) (fun _ _ => trivial) (fun _ _ => trivial)
    hsFitE hℓFit hmFit (fun p q' _ _ => hLit.2.2.2.2.2.2.2 p q')
    (fun x y hx' _ => prngSiteD_bytesEq_ser_le hWin hLawfulPt hPt C K Dh encPt encT decT lam x y hx')
    hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 hLit.2.2.2.1
    (fun x y _ hy => prngSiteD_bytesEq_msg_le hWin hLawfulPt hPt C K Dh encPt encT decT lam x y hy) hLit.2.2.2.2.2.1
    (fun x y _ hy => prngSiteD_bytesEq_msg_le hWin hLawfulPt hPt C K Dh encPt encT decT lam x y hy) hLit.2.2.2.2.2.2.1
    (rrMsgOK := prngRrMsgOK q ℓ n) prngRrMsgOK_split
    (fun hE ctxE pE tE γE σE tnE => prng_startRecv_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt mo htStarFit hE ctxE pE tE γE σE tnE)
    (fun hE ctxE pE tE rsE hdrE eE recE => prng_fsRecv_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le hE ctxE pE tE rsE hdrE eE recE)
    (fun hE ctxE pE oldE newE => prng_commit_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam mo hE ctxE pE oldE newE)
    (Γ := Γx) (P := Px) (es := esE) (arg := xE) (prngE_to_cpaE_mk hes) (prngE_to_cpaE_mk hx))) (by omega)

private theorem redPRNGPriv_ijCb_sessOK (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ} (mo : Mode) (hk_le : k ≤ q)
    (hf : EngineFits w (q + 1) 3 qep' k maxForwardJumps (prngBmax q) mo.policy) (htStarFit : Fits w mo.tStar)
    {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : EnvP Γx → Prop}
    (esE : Expr OO_q Γx (PrngEsTy ℓ Pt)) (xE : Expr OO_q Γx (.prod .bool (PrngHdrCtTy ℓ Pt)))
    (hes : PSOK Px (PE esE) (fun _ ev => prngEsInv ℓ qep' q Pt k ev) 0)
    (hx : PSOK Px (PE xE) (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ prngWLen ℓ n) 0) :
    PSOK Px (PC (injectEC (hooksPRNGC (prngBmax q) mo) (q + 1) (2 + 1) qep' (modeCfgEC _ mo) esE xE))
      (fun _ out => prngEsInv ℓ qep' q Pt (k + 1) out.2 ∧ ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
        t' ≤ k + 1 ∧ i' ≤ prngBmax q ∧ (∀ m', mo' = some m' → prngRrMsgOK q ℓ n (i', m')))
      (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 11000000 + prngFsRecvBudget ℓ n) := by
  obtain ⟨_, _, _, _, _, hsFitE, _, _⟩ := fits_prngRecv_and_eq hWin hℓ hW
  have hLit := prngSiteD_pure_lit_bounds (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam
  exact prng_le (cpaC_mk_to_prngC ((callPrngEngine injectEC_hsMid_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
    prngInvMono (hooksPRNGC (prngBmax q) mo) (modeCfgEC _ mo) hf (hsMid := prngHsOK k) (fun _ _ => trivial) (fun _ _ => trivial)
    hsFitE (fun p q' _ _ => hLit.2.2.2.2.2.2.2 p q')
    (fun x y hx' _ => prngSiteD_bytesEq_ser_le hWin hLawfulPt hPt C K Dh encPt encT decT lam x y hx')
    hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 (rrMsgOK := prngRrMsgOK q ℓ n) prngRrMsgOK_split
    (fun e he => (callPrngEngine modeCfgEC_injectFullE_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam) mo htStarFit he)
    (fun hE ctxE pE tE γE σE tnE => prng_startRecv_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt mo htStarFit hE ctxE pE tE γE σE tnE)
    (fun hE ctxE pE tE rsE hdrE eE recE => prng_fsRecv_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le hE ctxE pE tE rsE hdrE eE recE)
    (fun hE ctxE pE oldE newE => prng_commit_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam mo hE ctxE pE oldE newE)
    (Γ := Γx) (P := Px) (es := esE) (arg := xE) (prngE_to_cpaE_mk hes) (prngE_to_cpaE_mk hx))) (by omega)

private theorem redPRNGPriv_crCb_sessOK {qep' k : ℕ} (mo : Mode) (hk_le : k ≤ q)
    (hf : EngineFits w (q + 1) 3 qep' k maxForwardJumps (prngBmax q) mo.policy)
    {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : EnvP Γx → Prop}
    (esE : Expr OO_q Γx (PrngEsTy ℓ Pt)) (xE : Expr OO_q Γx .bool)
    (hes : PSOK Px (PE esE) (fun _ ev => prngEsInv ℓ qep' q Pt k ev) 0) (hx : PSOK Px (PE xE) (fun _ _ => True) 0) :
    PSOK Px (PC (corrEC (hooksPRNGC (prngBmax q) mo) (q + 1) mo.policy esE xE))
      (fun _ out => prngEsInv ℓ qep' q Pt (k + 1) out.2 ∧ ∀ st, out.1 = some st → prngPsOK q st) 0 :=
  prng_le (cpaC_mk_to_prngC ((callPrngEngine corrEC_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
    prngInvMono (hooksPRNGC (prngBmax q) mo) hf (psOK := prngPsOK q)
    (fun hE ctxE pE vpE => prng_reveal_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam mo hk_le hE ctxE pE vpE)
    (Γ := Γx) (P := Px) (es := esE) (p := xE) (prngE_to_cpaE_mk hes) (prngE_to_cpaE_mk hx))) (by omega)

end PrngPrivCore

theorem redPRNGPriv_coreInit_sessOK {ℓ w qep' q i : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) {tL : Option ℕ}
    (htStarFit : Fits w (⟨false, tL, i⟩ : Mode).tStar) (htHFit : Fits w (⟨false, tL, i⟩ : Mode).tH) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam) (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) ([.unit] : List (Ty (Fig8CkaSig ℓ Pt)))) => envHd (envTl ρ) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (compilePureAuxComp ⟨fSortCKA ℓ Pt, (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).opMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro⟩
          (redPRNGPrivProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL i : PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).init))
      (fun _ (y : (mapTy (fSortCKA ℓ Pt) (.prod .unit (PrngEsTy ℓ Pt))).denote) =>
        EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK 0 maxForwardJumps qep' 0 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2) 30000250 := by
  refine liftReC_cpa_of_prngC ?_; dsimp only [redPRNGPrivProg]
  have hbE := prngNoOp (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q)
    (P := fun (ρ' : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) ([.bool, .unit] : List (Ty (Fig8CkaSig ℓ Pt))))) => envHd (envTl (envTl ρ')) = (idOf .A, idOf .B) ∧ True)
    (Q := fun _ _ => True) (.var .zero : Expr _ ([.bool, .unit] : List (Ty (Fig8CkaSig ℓ Pt))) .bool) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  exact prng_le (prng_bind (prngSampBitC_sessOK hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam (prngBmax q))
    (prng_bind (lift_to_prngC (initPRNGEStateC_sessOK_prngQC (qep' := qep') (q := q) hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam ⟨false, tL, i⟩ htStarFit htHFit (.var .zero) (prngE_to_lift hbE)))
      (prng_ret (prngNoOp (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) (.pair .unit (.var .zero)) rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP.2))))) (by omega)

theorem redPRNGPriv_coreHandle_sessOK {ℓ w n qep q qep' i m : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {tL : Option ℕ} (hqep' : qep' ≤ q + 5) (hi_le : i ≤ qep' + 2)
    (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    (htStarFit : Fits w (⟨false, tL, i⟩ : Mode).tStar) (htHFit : Fits w (⟨false, tL, i⟩ : Mode).tH)
    (hm : m < q) (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
          [PrngEsTy ℓ Pt, ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)]) =>
        EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK 0 maxForwardJumps qep' (q - (m + 1)) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) (envHd ρ) ∧
        envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (compilePureAuxComp ⟨fSortCKA ℓ Pt, (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).opMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro⟩
          (redPRNGPrivProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL i : PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).handle))
      (fun _ (y : (mapTy (fSortCKA ℓ Pt) (.prod (ckaSMR (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) (PrngEsTy ℓ Pt))).denote) =>
        EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK 0 maxForwardJumps qep' (q - m) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2 ∧
        prngHandleOutOK q n y.1 ∧ ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) y.1) (fig8XS ℓ n q) := by
  refine liftReC_cpa_of_prngC ?_
  let mo : Mode := ⟨false, tL, i⟩; let k := q - (m + 1)
  have hk : k < q := by omega
  have hk_le : k ≤ q := Nat.le_of_lt hk
  have hk_sub : q - m = k + 1 := by omega
  have hf := engineFits_of_prngSlice (ℓ := ℓ) (n := n) (qep := qep) (π := mo.policy) hWin hW hqep' hk_le hi_le htL_le
  let qTy : Ty (Fig8CkaSig ℓ Pt) := ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  let Pcore : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [PrngEsTy ℓ Pt, qTy]) → Prop := fun ρ =>
    EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK 0 maxForwardJumps qep' k (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) (envHd ρ) ∧
    envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B)
  have h0 := (callPrngEngine implEC_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
    (hooksPRNGC (prngBmax q) mo) (q + 1) (2 + 1) qep' maxForwardJumps (modeCfgEC _ mo) mo.policy
    (rOK := fun _ => True) (mOK := prngMOK) (ctOK := prngCtOK) (rrMsgOK := prngRrMsgOK q ℓ n) (psOK := prngPsOK q) (wPtCap := 512) (wLen := prngWLen ℓ n)
    (fun esE xE hes hx => prngC_to_cpaC_mk (redPRNGPriv_trCb_sessOK hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le hf htStarFit htHFit esE xE (cpaE_mk_to_prngE hes) (cpaE_mk_to_prngE hx)))
    (fun esE xE hes hx => prngC_to_cpaC_mk (redPRNGPriv_chCb_sessOK hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le hf htStarFit htHFit esE xE (cpaE_mk_to_prngE hes) (cpaE_mk_to_prngE hx)))
    (fun esE xE hes hx => prngC_to_cpaC_mk (redPRNGPriv_dlCb_sessOK hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le hf htStarFit esE xE (cpaE_mk_to_prngE hes) (cpaE_mk_to_prngE hx)))
    (fun esE xE hes hx => prngC_to_cpaC_mk (redPRNGPriv_ijCb_sessOK hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le hf htStarFit esE xE (cpaE_mk_to_prngE hes) (cpaE_mk_to_prngE hx)))
    (fun esE xE hes hx => prngC_to_cpaC_mk (redPRNGPriv_crCb_sessOK hWin hLawfulPt C K idOf Dh encPt encT decT lam mo hk_le hf esE xE (cpaE_mk_to_prngE hes) (cpaE_mk_to_prngE hx)))
    (Γ := [PrngEsTy ℓ Pt, qTy]) (P := Pcore) (es := .var .zero) (q := .var (.succ .zero))
    (prngE_to_cpaE_mk (prngNoOp (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP.1)))
    (prngE_to_cpaE_mk (prngNoOp (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) (.var (.succ .zero)) rfl (fun _ _ _ => trivial) (fun ρ hP _ => by
      rcases ρ with _ | ⟨_, _ | ⟨qv, _⟩⟩; dsimp only; rw [show qv = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) from hP.2.1]; exact adaptQVal_qenc_bounds hPt t ht)))
  dsimp only [redPRNGPrivProg]
  refine (sessOK_withValFitsW (cpaC_mk_to_prngC h0)).conseq (fun _ h => h) (fun _ y _ ⟨⟨hes', h1, h2, h3, h4, h5⟩, hvf⟩ => ?_) (prngPrivStep_le_fig8XS hℓ hk_le)
  rw [hk_sub]
  exact ⟨hes', ⟨(fun hc h => ⟨le_trans (h1 hc h).1 hk, (h1 hc h).2⟩), (fun hc h => ⟨le_trans (h2 hc h).1 hk, (h2 hc h).2⟩),
    (fun rr t' i' mo' h hr => ⟨le_trans (h3 rr t' i' mo' h hr).1 hk, (h3 rr t' i' mo' h hr).2⟩),
    (fun rr t' i' mo' h hr => ⟨le_trans (h4 rr t' i' mo' h hr).1 hk, (h4 rr t' i' mo' h hr).2⟩), h5⟩, hvf.1⟩

private theorem redPRNGPriv_coreFin_sessOK {ℓ w qep' q i : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) {tL : Option ℕ}
    (hL : Fits w (q + 1)) (hΔ : Fits w (2 + 1))
    (htStarFit : Fits w (⟨false, tL, i⟩ : Mode).tStar) (htLΔFit : ∀ l, (⟨false, tL, i⟩ : Mode).policy.tL = some l → Fits w (l + (2 + 1))) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam) (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [PrngEsTy ℓ Pt, (.bool : Ty (Fig8CkaSig ℓ Pt))]) => True ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (compilePureAuxComp ⟨fSortCKA ℓ Pt, (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).opMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro⟩
          (redPRNGPrivProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL i : PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).finish))
      (fun _ (_ : (mapTy (fSortCKA ℓ Pt) (.bool : Ty (Fig8CkaSig ℓ Pt))).denote) => True) fig8XF := by
  refine liftReC_cpa_of_prngC ?_; dsimp only [redPRNGPrivProg]
  let M := prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)
  have hsamp := prngSampBitC_sessOK (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam (prngBmax q)
    (Γx := [PrngEsTy ℓ Pt, (.bool : Ty (Fig8CkaSig ℓ Pt))]) (Px := fun ρ => True ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
  have h0 := privOutC_sessOK (ℓ := ℓ) (w := w) (Pt := Pt) (W := PrngG Pt)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (idOf := idOf) (B0 := prngBmax q) (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    (A := prngSpecAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (Wd := prngSpecSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
    (I₁ := PrngShallowIface ℓ Pt) (sMac := M.sampMacro) (qMac := M.queryMacro)
    (vpT := PrngVpTy ℓ Pt) (hsT := PrngHsTy ℓ Pt) (q + 1) (2 + 1) (⟨false, tL, i⟩ : Mode).policy
    (fun {_} => Comp.sample (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) (I := PrngShallowIface ℓ Pt) CKASamp.bit .unit)
    hL hΔ htStarFit htLΔFit (Γ := [PrngEsTy ℓ Pt, (.bool : Ty (Fig8CkaSig ℓ Pt))])
    (P := fun ρ => True ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B)) (Bb := 0) (Bb' := 0) (Bes := 0) (Bdraw := 250)
    (prngE_to_cpaE_mk (prngNoOp (ℓ := ℓ) (Q := fun _ _ => True) hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) (cGsB (esG (.var .zero))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
    (prngE_to_cpaE_mk (prngNoOp (ℓ := ℓ) (Q := fun _ _ => True) hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) (.var (.succ .zero)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
    (prngE_to_cpaE_mk (prngNoOp (ℓ := ℓ) (Q := fun _ _ => True) hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) (.var .zero) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
    (prngC_to_cpaC_mk hsamp)
  exact (cpaC_mk_to_prngC h0).conseq (fun _ h => h) (fun _ _ _ _ => trivial) prngFin250_le_fig8XF

/-- Active `Fig8SimPkg` for `(fig8RedsInst … qep' q).redPRNGPriv tL i` (`qep' ≤ q + 5`, `i < qep' + 1`,
`tL ∈ admissibleLastLeakGuesses 3 i`, `Bmax = prngBmax q`). -/
noncomputable def active_redPRNGPriv_fig8SimPkg_impl {ℓ w n qep q qep' i : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {tL : Option ℕ} (hqep' : qep' ≤ q + 5) (hi : i < qep' + 1)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redPRNGPriv tL i) := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hfin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll _ _ :=
    prngCertAns_gsuppFiniteAll (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hLawfulPt
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
  let qc := prngQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0
  let mo : Mode := ⟨false, tL, i⟩
  let R : PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q) :=
    redPRNGPrivProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL i
  let M := prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)
  let R₀ := compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
  have hB := fits_prngBmax_head hWin hW
  have hB_eq := prngBmax_eq q
  have hq_le_B : q ≤ prngBmax q := q_le_prngBmax q
  have hmfj : maxForwardJumps = 25000 := rfl
  have hi_le : i ≤ qep' + 2 := by omega
  have htL_lt := opt_tL_le_of_admissible (by decide) htL
  have htL_le : ∀ l, tL = some l → l ≤ qep' + 2 := fun l hl => by have := htL_lt l hl; omega
  have htH_le : healEpoch tL ≤ i + 3 := healEpoch_le_of_admissible htL
  have htStarFit : Fits w mo.tStar := lt_of_le_of_lt (show i ≤ prngBmax q + 2 * maxForwardJumps + 100 by omega) hB
  have htHFit : Fits w mo.tH := lt_of_le_of_lt (show healEpoch tL ≤ prngBmax q + 2 * maxForwardJumps + 100 by omega) hB
  have htLΔFit : ∀ l, mo.policy.tL = some l → Fits w (l + (2 + 1)) := fun l hl =>
    lt_of_le_of_lt (by have := htL_lt l hl; omega) hB
  have hL : Fits w (q + 1) := lt_of_le_of_lt (by omega) hB
  have hΔ : Fits w (2 + 1) := fits_small_of_hw64 hWin.1 (by norm_num)
  change Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n q
    (prngCertAns C K Dh encPt encT decT lam) qc (fig8QinOf Pt ℓ w n) q
    (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
    (guardRed (ℓ < 10 ^ 6) R₀ .unit (.inl .none) (.bool false))
  refine Fig8SimPkg.guardRed (I := prngTargetIface ℓ Pt) (ℓ < 10 ^ 6) R₀ (fun _ => ?_) (fun hnℓ => absurd hℓ hnℓ)
  have hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true) R₀ := by
    have h := redOps_compilePrngAtomic idOf (prngBmax q) R
    dsimp only [compilePrngAtomic, guardRed] at h
    simp only [hℓ, ↓reduceIte] at h
    exact h
  refine Fig8SimPkg.of_sessOK hWin.1 hWin.2 hfin qc R₀ hOps₀
    (redPRNGPrivReach ℓ w qep' q idOf)
    (fig8QinOf_valFitsW hWin hℓ hW)
    (fun _ _ _ hR => hR.2.2) ?_ ?_ ?_
  · rw [prngSiteD_eq, liftReC_eq_kitLiftC]
    have hInitFull := sessOK_withValFitsW (ckaCompilePureAuxRed_init_sessOK (W := PrngG Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := hw0) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pin := fun _ => True)
      (Qc := fun y => EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
        prngHsOK 0 maxForwardJumps qep' 0 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2)
      (Qout := fun y => EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
        prngHsOK 0 maxForwardJumps qep' 0 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2.1 ∧
        y.2.2 = (idOf .A, idOf .B))
      (by rw [← liftReE_eq_kitLiftE]; exact fig8SplitIn_sessOK_prngQC hWin hLawfulPt C K Dh encPt encT decT idOf lam)
      (redPRNGPriv_coreInit_sessOK hWin hLawfulPt hPt C K idOf Dh encPt encT decT lam htStarFit htHFit)
      (fun _ hs => ⟨hs, rfl⟩))
    exact hInitFull.conseq (fun _ h => h)
      (fun _ v _ ⟨⟨hes, haux⟩, hvf⟩ => by
        dsimp only [redPRNGPrivReach]; rw [Nat.sub_self]; exact ⟨hes, haux, hvf.2⟩)
      prngPrivInit_le_fig8XI
  · intro m hm t ht
    rw [prngSiteD_eq, liftReC_eq_kitLiftC]
    have hAd := sessOK_withValFitsW (ckaCompilePureAuxRed_handle_sessOK (W := PrngG Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := hw0) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun es => EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
        prngHsOK 0 maxForwardJumps qep' (q - (m + 1)) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) es)
      (q := (fig8SmCodec ℓ Pt).qenc t)
      (Qc := fun _ y =>
        EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK
          0 maxForwardJumps qep' (q - m) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2 ∧
        prngHandleOutOK q n y.1 ∧
        ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) y.1)
      (Qout := fun v =>
        EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK
          0 maxForwardJumps qep' (q - m) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) v.2.1 ∧
        v.2.2 = (idOf .A, idOf .B) ∧
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
      (redPRNGPriv_coreHandle_sessOK hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam
        hqep' hi_le htL_le htStarFit htHFit hm t ht)
      (fun _ r _ _ ⟨hes', hOut, hValR⟩ =>
        let ⟨hmR, hobR⟩ := prng_adaptR_match_and_outBound hWin.2 hPt t r hOut hValR
        ⟨hes', rfl, hmR, hobR⟩))
    exact hAd.conseq
      (fun ρ ⟨hR, hq⟩ => ⟨hR.1, hR.2.1, hq⟩)
      (fun _ v _ ⟨⟨hes', haux, hmR, hobR⟩, hvf⟩ => ⟨⟨hes', haux, hvf.2⟩, hmR, hobR⟩)
      le_rfl
  · intro m _
    rw [prngSiteD_eq, liftReC_eq_kitLiftC]
    exact (ckaCompilePureAuxRed_finish_sessOK (W := PrngG Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := hw0) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun _ => True) (Qout := fun _ => True)
      (redPRNGPriv_coreFin_sessOK hWin hLawfulPt hPt C K idOf Dh encPt encT decT lam
        hL hΔ htStarFit htLΔFit)).conseq
      (fun ρ hR => ⟨trivial, hR.2.1⟩) (fun _ _ _ _ => trivial) le_rfl

/-- **Leaf #46 (`redPRNGPriv`) clamped `Fig8SimPkg`** matching `Fig8SimResidualInst.Fig8SimPkgs.redPRNGPriv`
verbatim at `Bmax = prngBmax q` (`= (q + 1) * (maxForwardJumps + 1)`). -/
noncomputable def clamped_redPRNGPriv_fig8SimPkg_impl {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i) := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hfin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll _ _ :=
    prngCertAns_gsuppFiniteAll (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hLawfulPt
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
  let qc := prngQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0
  exact clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun F => Nonempty (Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n q
      (prngCertAns C K Dh encPt encT decT lam) qc (fig8QinOf Pt ℓ w n) q
      (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF (F.redPRNGPriv tL i)))
    (fun hlo => ⟨active_redPRNGPriv_fig8SimPkg_impl hWin hℓ hW hLawfulPt hPt
      C K (idsOf idA idB) Dh encPt encT decT lam (by omega) hi htL⟩)
    (fun _ => by
      dsimp only [clampFig8CostedReds]
      exact ⟨Fig8SimPkg.ite (i < q + 4 + 1 + 1)
        (fun hc => active_redPRNGPriv_fig8SimPkg_impl hWin hℓ hW hLawfulPt hPt
          C K (idsOf idA idB) Dh encPt encT decT lam (by omega) hc htL)
        (fun _ => (dummyFig8SmRed_fig8SimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt) n q hfin qc (fig8QinOf Pt ℓ w n)
          (fig8QinOf_valFitsW hWin hℓ hW) q).mono_bounds
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))⟩)
    |>.some

/-- **Leaf #46 (`redPRNGPriv`) end-to-end `SessAdvUnliftSimHoles`** certificate. -/
theorem redPRNGPriv_sessAdvUnliftSimHoles_impl {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    SessAdvUnliftSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).f8
      ((fig8RedParamsInst ℓ w (pos_of_ramWordWindow hWin) n C K idA idB Dh encPt encT decT lam
        qep q).redPRNGPriv tL i)
      (fig8ToSessOps K decT
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i)) := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k0, hk0, hEq⟩ := hPtF
    exact fun p => (hEq p).trans_le hk0
  exact fig8SimInst_redPRNGPriv hWin hℓ hW hLawfulPt hPtF i hi tL htL
    (clamped_redPRNGPriv_fig8SimPkg_impl hWin hℓ hW hLawfulPt hPt
      C K idA idB Dh encPt encT decT lam i hi tL htL)
    (fig8SimHCost_redPRNGPriv hWin hW C K idA idB Dh encPt encT decT lam tL i hi htL)


end PrngSimPackages

end Computational.Proofs.WordRAM.Session.Fig8SimPrngPriv
