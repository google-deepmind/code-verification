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
public import Computational.Proofs.WordRAM.Session.Fig8SimPrngOps  -- proof-setup: allow-public-import Re-exports prngBmax used in Regime A and Regime B witness statements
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
import Computational.Proofs.WordRAM.Session.Fig8SimPrngHooks
import Computational.Proofs.WordRAM.Session.Fig8SimPrngPriv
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
# Concrete `Fig8SimPkg` & `SessAdvUnliftSimHoles` Instantiation for `#45 redPRNGAuth` & `#46 redPRNGPriv`
(`Session/Fig8SimPrngInst`, C7C-PF)

**Not trusted.** Top-level simulation package (`Fig8SimPkg`) and end-to-end unlift simulation
certificate (`SessAdvUnliftSimHoles`) module for the two PRF-PRNG Figure-8 reductions:

* **#45 `redPRNGAuth`** (`(v1SessionRedsHaltedClamped … qep q).fig8.redPRNGAuth tL t` on
  `prngTargetIface ℓ Pt`, `prngCertAns`, `prngQC`, `BucketPRNGAuthDefs.redPRNGAuthBucketHybridProg`)
* **#46 `redPRNGPriv`** (`(v1SessionRedsHaltedClamped … qep q).fig8.redPRNGPriv tL i` on
  `prngTargetIface ℓ Pt`, `prngCertAns`, `prngQC`, `CryptoGames.SM.Construction.redPRNGPrivProg`,
  re-exported verbatim from `Fig8SimPrngPriv`)

Split across 5 fast sibling modules (`≤ 540s` per module):
* `Fig8SimPrngOps`: generic `SessOK` combinators, `prngBmax`, arithmetic, and all primitive `CKAOp` /
  `CKASamp` / `PRNGTag` `SessOK` sub-certificates.
* `Fig8SimPrngHooks`: concrete `SessOK` hook & init certificates for `RedPRNG` (`#46`) and
  `BucketPRNGAuthDefs` (`#45`).
* `Fig8SimPrngRecv`: `hsMid`-generalized `vRecvStep1C`, `vRecvC`, `deliverEC`, and `injectEC`
  receive handlers.
* `Fig8SimPrngPriv`: shared first-order `prngE` / `prngC` combinators, hook callbacks, and `#46`
  (`redPRNGPriv`) `Fig8SimPkg` / `SessAdvUnliftSimHoles`.
* `Fig8SimPrngInst` (this file): verbatim `#46` re-exports, `#45` (`redPRNGAuth`) `Fig8SimPkg` /
  `SessAdvUnliftSimHoles`, and concrete **Regime A** (`w = 64` at `ℓ = 64` and `ℓ = 999999`) &
  **Regime B** (`w = 192` at `ℓ = 64` and `ℓ = 999999`, without `n ≤ ramWireMax`) witnesses.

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


namespace Computational.Proofs.WordRAM.Session.Fig8SimPrngInst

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

open Computational.Proofs.WordRAM.Session.Fig8SimPrngPriv (prngC prngE)
open Computational.Proofs.WordRAM.Session.Fig8SimPrngOps (adaptQVal_qenc_bounds
  engineFits_of_prngSlice fig8QinOf_valFitsW fig8SplitIn_sessOK_prngQC fits_prngBmax_head
  fits_prngRecv_and_eq prngBmax_eq prngFsRecvBudget prngFsSendBudget prngMCap prngRawCap prngReAns
  prngRrMsgOK prngRsvCost prngRsvOK prngSiteD prngSiteD_bytesEq_msg_le prngSiteD_bytesEq_ser_le
  prngSiteD_eq prngSiteD_pure_lit_bounds prngSsvOK prngWLen q_le_prngBmax sessOK_withValFitsW)
open Computational.Proofs.WordRAM.Session.Fig8SimPrngHooks (PbaEsTy PbaHsTy PbaOutTy PbaStage2EsTy
  PrngHdrCtTy PrngHdrTy PrngPsTy PrngRecTy PrngShallowIface PrngVpTy healEpoch_le_of_admissible
  initPRNGBucketAuthEStateC_sessOK_prngQC isHonestHdrPRNGBucketE_sessOK_prngQC
  opt_tL_le_of_admissible pbaHsOK pbaInvMono prngBucketAuthForgedHdrRevealC_sessOK_prngQC
  prngBucketAuthRevealC_sessOK_prngQC prngCtOK prngMB prngMOK prngPsOK)
open Computational.Proofs.WordRAM.Session.Fig8SimPrngPriv (PrngCostedRed
  active_redPRNGPriv_fig8SimPkg_impl clamped_redPRNGPriv_fig8SimPkg_impl cpaC_M_to_prngC_le
  PrngMkCSOK PrngMkESOK cpaC_mk_to_prngC cpaE_M_to_prngMkE cpaE_mk_to_prngE liftReC_cpa_of_prngC lift_to_prngC
  lift_to_prngE pba_commit_cb pba_forgedFsRecv_cb pba_forgedStartRecv_cb pba_fsSend_cb
  pba_mainFsRecv_cb pba_mainStartRecv_cb pba_startSend_cb prngAuthInit_le_fig8XI
  prngAuthStep_le_fig8XS prngC prngE prngE_to_cpaE_M prngE_to_cpaE_mk prngE_to_lift
  prngFin0_le_fig8XF prngHandleOutOK prngMkC_to_cpaC_M prngNoOp prngRrMsgOK_split
  prngSampBitC_sessOK prngSpecAns prngSpecSiteD prng_adaptR_match_and_outBound prng_and prng_bind
  prng_caseOpt prng_caseSum prng_iteE_u prng_ite_u prng_le prng_leE prng_let prng_not prng_orE
  prng_pair prng_ret redPRNGAuthReach redPRNGPriv_sessAdvUnliftSimHoles_impl)

export Computational.Proofs.WordRAM.Session.Fig8SimPrngOps (prngBmax)

attribute [local irreducible] prngSiteD

section PrngSimPackages
local macro "callPrngEngine " fn:ident ℓ:ident w:ident q:ident Pt:ident hWin:ident hLawfulPt:ident
    C:ident K:ident idOf:ident Dh:ident encPt:ident encT:ident decT:ident lam:ident : term =>
  `($fn (ℓ := $ℓ) (w := $w) (Pt := $Pt) (W := PrngG $Pt)
      (C := $C) (K := $K) (Dh := $Dh)
      (encPt := $encPt) (encT := $encT) (decT := $decT) (lam := $lam)
      (idOf := $idOf) (B0 := prngBmax $q)
      (I := prngTargetIface $ℓ $Pt) (hw0 := pos_of_ramWordWindow $hWin)
      (A := prngSpecAns (ℓ := $ℓ) $hWin $C $K $Dh $encPt $encT $decT $lam)
      (Wd := prngSpecSiteD $hWin $hLawfulPt $C $K $Dh $encPt $encT $decT $lam)
      (I₁ := PrngShallowIface $ℓ $Pt)
      (sMac := (prngMB $ℓ $Pt $C $Dh $encPt $encT $idOf $lam (prngBmax $q)).sampMacro)
      (qMac := (prngMB $ℓ $Pt $C $Dh $encPt $encT $idOf $lam (prngBmax $q)).queryMacro))


/-- **Leaf #46 (`redPRNGPriv`) clamped `Fig8SimPkg`** matching `Fig8SimResidualInst.Fig8SimPkgs.redPRNGPriv`
verbatim at `Bmax = prngBmax q` (`= (q + 1) * (maxForwardJumps + 1)`). -/
noncomputable def clamped_redPRNGPriv_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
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
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i) :=
  clamped_redPRNGPriv_fig8SimPkg_impl hWin hℓ hW hLawfulPt hPt
    C K idA idB Dh encPt encT decT lam i hi tL htL

/-! ### §3b. `#45` (`redPRNGAuth`): Bucket-Auth Mode Helpers, Active & Clamped `Fig8SimPkg` + `SessAdvUnliftSimHoles` -/

section PbaAuthHelpers

private abbrev PbaSMQ (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev PbaTup4 (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  .prod (PbaEsTy ℓ Pt) (.prod (.opt .nat) (.prod .bool (PbaSMQ ℓ Pt)))

private abbrev PbaTrArg (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))

private abbrev PbaVpInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (k : ℕ) :=
  VpInv (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss)
    (rsvT := .base .rs) (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
    0 maxForwardJumps 512 k

private abbrev PbaCgsInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (q qep' k k' : ℕ) :=
  CgsInv (ℓ := ℓ) (Pt := Pt)
    (PbaVpInv ℓ Pt k) qep' k' (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q)

private abbrev PbaEsInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (q qep' k : ℕ) :=
  EsInv (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss)
    (rsvT := .base .rs) (hsT := PbaHsTy ℓ Pt)
    (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost pbaHsOK
    0 maxForwardJumps qep' k (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q)

private abbrev PbaOutPost (ℓ n q k : ℕ) (Pt : Type) [BitCodec Pt] (o : CSMR ℓ Pt) : Prop :=
  (∀ hc, o = .inl (.inl (.inl (.inl (some hc)))) → hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ prngCtOK hc.2) ∧
  (∀ hc, o = .inl (.inl (.inl (.inr (some hc)))) → hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ prngCtOK hc.2) ∧
  (∀ rr t' i' mo', o = .inl (.inl (.inr (some rr))) → rr = .inr (t', i', mo') →
    t' ≤ k + 1 ∧ i' ≤ prngBmax q ∧ (∀ m', mo' = some m' → prngRrMsgOK q ℓ n (i', m'))) ∧
  (∀ rr t' i' mo', o = .inl (.inr (some rr)) → rr = .inr (t', i', mo') →
    t' ≤ k + 1 ∧ i' ≤ prngBmax q ∧ (∀ m', mo' = some m' → prngRrMsgOK q ℓ n (i', m'))) ∧
  (∀ st, o = .inr (some st) → prngPsOK q st)

private abbrev PbaFullPost (ℓ n q qep' k : ℕ) (Pt : Type) [BitCodec Pt]
    (out : (mapTy (fSortCKA ℓ Pt) (PbaOutTy ℓ Pt)).denote) : Prop :=
  PbaEsInv ℓ Pt q qep' (k + 1) out.2.1.1 ∧ PbaOutPost ℓ n q k Pt out.1

private abbrev PbaQOk (ℓ n : ℕ) (Pt : Type) [BitCodec Pt] (q0 : CSMQ ℓ Pt) : Prop :=
  match q0 with
  | .inl (.inl (.inl (.inl x))) => prngMOK x.2.1 ∧ True
  | .inl (.inl (.inl (.inr x))) => prngMOK x.2.1 ∧ prngMOK x.2.2.1 ∧ True
  | .inl (.inl (.inr x)) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ prngWLen ℓ n
  | .inl (.inr x) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ prngWLen ℓ n
  | .inr _ => True

private abbrev PbaBtr (ℓ q : ℕ) : ℕ :=
  3250000 * (q + 1) + 55000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ)

private abbrev PbaBrc (ℓ n q k : ℕ) : ℕ :=
  k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) +
    3250000 * (q + 1) + 33250000 + prngFsRecvBudget ℓ n +
    (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000))

private theorem pbaCgsInv_step {ℓ q qep' k : ℕ} {Pt : Type} [BitCodec Pt]
    {g : CGs ℓ Pt (CVP ℓ Pt (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs))}
    (hg : PbaCgsInv ℓ Pt q qep' k k g) : PbaCgsInv ℓ Pt q qep' (k + 1) (k + 1) g :=
  hg.mono_vp (fun _ hv => hv.mono (Nat.le_succ k) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ => pbaInvMono.ssv_mono (Nat.le_succ k)) (fun _ => pbaInvMono.rsv_mono (Nat.le_succ k))) (Nat.le_succ k)

private theorem pbaCgsInv_step_vp {ℓ q qep' k : ℕ} {Pt : Type} [BitCodec Pt]
    {g : CGs ℓ Pt (CVP ℓ Pt (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs))}
    (hg : PbaCgsInv ℓ Pt q qep' k (k + 1) g) : PbaCgsInv ℓ Pt q qep' (k + 1) (k + 1) g :=
  hg.mono_vp (fun _ hv => hv.mono (Nat.le_succ k) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ => pbaInvMono.ssv_mono (Nat.le_succ k)) (fun _ => pbaInvMono.rsv_mono (Nat.le_succ k))) le_rfl

private theorem pbaOutPost_none_tr {ℓ n q k : ℕ} {Pt : Type} [BitCodec Pt] :
    PbaOutPost ℓ n q k Pt (.inl (.inl (.inl (.inl none)))) :=
  ⟨(fun _ h => by injection h with h; injection h with h; injection h with h; injection h with h; cases h),
   (fun _ h => by injection h with h; injection h with h; injection h with h; cases h),
   (fun _ _ _ _ h _ => by injection h with h; injection h with h; cases h),
   (fun _ _ _ _ h _ => by injection h with h; cases h), (fun _ h => by cases h)⟩

private theorem pbaOutPost_none_ch {ℓ n q k : ℕ} {Pt : Type} [BitCodec Pt] :
    PbaOutPost ℓ n q k Pt (.inl (.inl (.inl (.inr none)))) :=
  ⟨(fun _ h => by injection h with h; injection h with h; injection h with h; cases h),
   (fun _ h => by injection h with h; injection h with h; injection h with h; injection h with h; cases h),
   (fun _ _ _ _ h _ => by injection h with h; injection h with h; cases h),
   (fun _ _ _ _ h _ => by injection h with h; cases h), (fun _ h => by cases h)⟩

private theorem pbaOutPost_none_cr {ℓ n q k : ℕ} {Pt : Type} [BitCodec Pt] :
    PbaOutPost ℓ n q k Pt (.inr none) :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ h _ => by cases h),
   (fun _ _ _ _ h _ => by cases h), (fun _ h => by injection h with h; cases h)⟩

private theorem pbaOutPost_tr_some {ℓ n q k : ℕ} {Pt : Type} [BitCodec Pt] {ct : CHdrCt ℓ Pt}
    (hct : ct.1.1 ≤ k + 1 ∧ optPtBitsLe 512 ct.1.2 ∧ prngCtOK ct.2) :
    PbaOutPost ℓ n q k Pt (.inl (.inl (.inl (.inl (some ct))))) :=
  ⟨(fun _ h => by injection h with h; injection h with h; injection h with h; injection h with h; injection h with h; exact h ▸ hct),
   (fun _ h => by injection h with h; injection h with h; injection h with h; cases h),
   (fun _ _ _ _ h _ => by injection h with h; injection h with h; cases h),
   (fun _ _ _ _ h _ => by injection h with h; cases h), (fun _ h => by cases h)⟩

private theorem pbaOutPost_dl {ℓ n q k : ℕ} {Pt : Type} [BitCodec Pt] {out : Option (CRR ℓ Pt)}
    (hout : ∀ rr, out = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
      t' ≤ k + 1 ∧ i' ≤ prngBmax q ∧ (∀ m', mo' = some m' → prngRrMsgOK q ℓ n (i', m'))) :
    PbaOutPost ℓ n q k Pt (.inl (.inl (.inr out))) :=
  ⟨(fun _ h => by injection h with h; injection h with h; cases h),
   (fun _ h => by injection h with h; injection h with h; cases h),
   (fun rr t' i' mo' h => by injection h with h; injection h with h; injection h with h; exact hout rr h t' i' mo'),
   (fun _ _ _ _ h _ => by injection h with h; cases h), (fun _ h => by cases h)⟩

private theorem pbaOutPost_ij {ℓ n q k : ℕ} {Pt : Type} [BitCodec Pt] {out : Option (CRR ℓ Pt)}
    (hout : ∀ rr, out = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
      t' ≤ k + 1 ∧ i' ≤ prngBmax q ∧ (∀ m', mo' = some m' → prngRrMsgOK q ℓ n (i', m'))) :
    PbaOutPost ℓ n q k Pt (.inl (.inr out)) :=
  ⟨(fun _ h => by injection h with h; cases h),
   (fun _ h => by injection h with h; cases h),
   (fun _ _ _ _ h _ => by injection h with h; cases h),
   (fun rr t' i' mo' h => by injection h with h; injection h with h; exact hout rr h t' i' mo'),
   (fun _ h => by cases h)⟩

private theorem pbaOutPost_cr_some {ℓ n q k : ℕ} {Pt : Type} [BitCodec Pt] {st : CPS ℓ Pt} (hst : prngPsOK q st) :
    PbaOutPost ℓ n q k Pt (.inr (some st)) :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ h _ => by cases h),
   (fun _ _ _ _ h _ => by cases h), (fun _ h => by injection h with h; injection h with h; exact h ▸ hst)⟩

private theorem deliverCall_zero_le {A B C D : ℕ} :
    0 + 0 + A + B + C + 0 + D ≤ A + B + C + D := by omega

end PbaAuthHelpers

section PbaAuthCore

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

include hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam

local notation "PSOK" =>
  SessOK w (aEnc ℓ Pt) (prngSpecAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngSpecSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
local notation "PE" => prngE hWin C K Dh encPt encT decT idOf lam (prngBmax q)
local notation "PC" => prngC hWin C K Dh encPt encT decT idOf lam (prngBmax q)
local notation "PMkE" => PrngMkESOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q)
local notation "PMkC" => PrngMkCSOK hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q)
local notation "PNoOp" => prngNoOp (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q)
local macro "PNoOpQ(" qpred:term ")" : term =>
  `(prngNoOp (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT idOf lam (prngBmax q) (Q := $qpred))
local notation "EnvP" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation "OO_p" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (prngBmax q)

omit hℓ hPt in
private theorem pbaTransmitRes_sessOK {qep' k : ℕ} (hk_le : k ≤ q) (hqep' : qep' ≤ q + 5)
    (tL : Option ℕ) (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    {s3T s2T s1T : Ty (Fig8CkaSig ℓ Pt)} {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    {P3 : EnvP ((Ty.prod (.opt (.prod (PrngVpTy ℓ Pt) (PrngHdrCtTy ℓ Pt))) (PbaHsTy ℓ Pt) : Ty (Fig8CkaSig ℓ Pt)) ::
      cGsTy (PrngVpTy ℓ Pt) :: PbaTrArg ℓ Pt :: PbaTrArg ℓ Pt :: s3T :: s2T :: s1T :: PbaTup4 ℓ Pt :: Γ0) → Prop}
    (hP3 : ∀ ρ3, P3 ρ3 →
      PbaCgsInv ℓ Pt q qep' k k (envHd (envTl (envTl (envTl (envTl (envTl (envTl (envTl ρ3)))))))).1.1 ∧
      prngMOK (envHd (envTl (envTl ρ3))).2.1 ∧
      (PbaCgsInv ℓ Pt q qep' k (k + 1) (envHd (envTl ρ3)) ∧
        (envHd (envTl ρ3)).2.2.2.2.1.1 ≤ k ∧ (envHd (envTl ρ3)).2.2.2.2.1.2 ≤ k ∧
        (envHd (envTl ρ3)).2.2.2.2.2.2.1.length ≤ k ∧
        (∀ r ∈ (envHd (envTl ρ3)).2.2.2.2.2.2.1, RecInv qep' k (prngRawCap ℓ) (prngMCap ℓ) 512 r) ∧
        (envHd (envTl ρ3)).2.2.2.2.2.2.2.1.length ≤ k ∧ (envHd (envTl ρ3)).2.2.2.2.2.2.2.2.2.2.2.length ≤ k) ∧
      (pbaHsOK (k + 1) (envHd ρ3).2 ∧ ∀ st' ct, (envHd ρ3).1 = some (st', ct) →
        PbaVpInv ℓ Pt (k + 1) st' ∧ ct.1.1 ≤ k + 1 ∧ optPtBitsLe 512 ct.1.2 ∧ prngCtOK ct.2)) :
    PSOK P3
      (PC (show Comp OO_p (PrngShallowIface ℓ Pt) _ (PbaOutTy ℓ Pt) from
        rdsl [(res, h'), s1, (p0, m0, _r0), _x, _s3, _s2, _s1, (es0, winEp0, forgedMode, _q0)] do
          match res with
          | none =>
            return (.inl (.inl (.inl (.inl none))), ((esMk (esG es0) h' true, winEp0), forgedMode))
          | some (st', ct) =>
            let recE := ((p0, pGet (cGsEpoch s1) p0, pGet (cGsIdx s1) p0 + 1), m0, ct)
            let g' := cRecordE (raw (q + 1)) (raw (2 + 1)) s1 p0 st' recE false
            return (.inl (.inl (.inl (.inl (some ct)))),
              ((esMk g' h' (esAbort es0), winEp0), forgedMode))))
      (fun _ out => PbaFullPost ℓ n q qep' k Pt out) 0 := by
  let M := prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)
  have hf := engineFits_of_prngSlice (ℓ := ℓ) (n := n) (qep := qep) (π := { auth := true, tL := tL, tStar := 0 })
    hWin hW hqep' hk_le (Nat.zero_le _) htL_le
  have h1 : Fits w 1 := fits_small_of_hw64 hWin.1 (by norm_num)
  let Γtr := PbaTrArg ℓ Pt :: s3T :: s2T :: s1T :: PbaTup4 ℓ Pt :: Γ0
  let vsResTy : Ty (Fig8CkaSig ℓ Pt) := .prod (.opt (.prod (PrngVpTy ℓ Pt) (PrngHdrCtTy ℓ Pt))) (PbaHsTy ℓ Pt)
  refine prng_le (prng_caseOpt (Bbody := 0)
    (Qa := fun _ (sc : CVP ℓ Pt (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) × CHdrCt ℓ Pt) =>
      PbaVpInv ℓ Pt (k + 1) sc.1 ∧ sc.2.1.1 ≤ k + 1 ∧ optPtBitsLe 512 sc.2.1.2 ∧ prngCtOK sc.2.2)
    (PNoOpQ(fun ρ x => x = (compilePureAuxExpr M (.fst (Expr.var (Γ := vsResTy :: cGsTy (PrngVpTy ℓ Pt) :: PbaTrArg ℓ Pt :: Γtr) .zero))).eval ρ)
      (.fst (Expr.var (Γ := vsResTy :: cGsTy (PrngVpTy ℓ Pt) :: PbaTrArg ℓ Pt :: Γtr) .zero)) rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl))
    (fun ρ3 ⟨st', ct⟩ hp3 hEq => by have h3 := (hP3 ρ3 hp3).2.2.2.2 st' ct; rcases ρ3 with _ | ⟨_, _⟩; exact h3 hEq.symm)
    ?_ ?_) (by omega)
  · exact prng_ret (PNoOp _ rfl (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩) (fun ρ3 hp3 _ => by
      have h3 := hP3 ρ3 hp3.1
      rcases ρ3 with _ | ⟨⟨_, h'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨es0, win0, fm, _⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
      exact ⟨⟨pbaCgsInv_step h3.1, h3.2.2.2.1⟩, pbaOutPost_none_tr⟩))
  · refine exposeGoalP ?_; intro P4
    let ctxRec := .prod (PrngVpTy ℓ Pt) (PrngHdrCtTy ℓ Pt) :: vsResTy :: cGsTy (PrngVpTy ℓ Pt) :: PbaTrArg ℓ Pt :: Γtr
    let s1Var : Expr OO_p ctxRec (cGsTy (PrngVpTy ℓ Pt)) := .var (.succ (.succ .zero))
    let p0Var : Expr OO_p ctxRec .bool := .fst (.var (.succ (.succ (.succ .zero))))
    let m0Var : Expr OO_p ctxRec (.base .msg) := .fst (.snd (.var (.succ (.succ (.succ .zero)))))
    let recE : Expr OO_p ctxRec (PrngRecTy ℓ Pt) :=
      .pair (.pair p0Var (.pair (pGet (cGsEpoch s1Var) p0Var) (.add (pGet (cGsIdx s1Var) p0Var) (.nat 1))))
        (.pair m0Var (.snd (.var .zero)))
    have hRecInv : PSOK P4 (PE recE) (fun _ r => RecInv qep' (k + 1) (prngRawCap ℓ) (prngMCap ℓ) 512 r) 0 :=
      PNoOp recE rfl
        (fun ρ4 hp4 _ => by
          have h3 := hP3 (envTl ρ4) hp4.1
          rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, ⟨idxA, idxB⟩, _⟩, _ | ⟨⟨pb, _⟩, _⟩⟩⟩⟩
          change ℕ at idxA idxB; change Bool at pb
          refine ⟨⟨trivial, exprFitsW_pGet_eval _ _ _ trivial trivial, ⟨exprFitsW_pGet_eval _ _ _ trivial trivial, h1, ?_⟩⟩, trivial, trivial⟩
          cases pb <;> exact lt_of_le_of_lt (Nat.add_le_add_right (by first | exact h3.2.2.1.2.1 | exact h3.2.2.1.2.2.1) 1) hf.hk)
        (fun ρ4 hp4 _ => by
          have h3 := hP3 (envTl ρ4) hp4.1
          rcases ρ4 with _ | ⟨⟨st', ct⟩, _ | ⟨_, _ | ⟨⟨_, _, _, ⟨epA, epB⟩, ⟨idxA, idxB⟩, _⟩, _ | ⟨⟨pb, m0, _⟩, _⟩⟩⟩⟩
          change ℕ at epA epB idxA idxB; change Bool at pb
          cases pb
          · exact ⟨h3.2.2.1.1.2.2.1, Nat.add_le_add_right h3.2.2.1.2.1 1, h3.2.1.1, h3.2.1.2, hp4.2.2.2.1, hp4.2.2.2.2⟩
          · exact ⟨h3.2.2.1.1.2.2.2.1, Nat.add_le_add_right h3.2.2.1.2.2.1 1, h3.2.1.1, h3.2.1.2, hp4.2.2.2.1, hp4.2.2.2.2⟩)
    have hG0 : PMkE P4 (cRecordE (q + 1) (2 + 1) s1Var p0Var (.fst (.var .zero)) recE (.bool false))
        (fun _ g' => PbaCgsInv ℓ Pt q qep' (k + 1) (k + 1) g') 0 :=
      (callPrngEngine cRecordE_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
        hf.hk hf.hEpΔ
        (prngE_to_cpaE_mk (PNoOp s1Var rfl (fun _ _ _ => trivial) (fun ρ4 hp4 _ => by
          have h3 := (hP3 (envTl ρ4) hp4.1).2.2.1; rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨s1, _⟩⟩⟩
          exact ⟨pbaCgsInv_step_vp h3.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1⟩)))
        (prngE_to_cpaE_mk (PNoOp p0Var rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
        (prngE_to_cpaE_mk (PNoOp (.fst (.var .zero)) rfl (fun _ _ _ => trivial) (fun ρ4 hp4 _ => by rcases ρ4 with _ | ⟨⟨_, _⟩, _⟩; exact hp4.2.1)))
        (prngE_to_cpaE_mk hRecInv)
        (prngE_to_cpaE_mk (PNoOp (.bool false) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
    let v8 : Expr OO_p ctxRec (PbaTup4 ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    have hEsOut := cpaE_mk_to_prngE ((callPrngEngine esMk_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
      hG0
      (prngE_to_cpaE_mk (PNoOpQ(fun _ hv => pbaHsOK (k + 1) hv) (.snd (.var (.succ .zero))) rfl (fun _ _ _ => trivial)
        (fun ρ4 hp4 _ => by have h3 := (hP3 (envTl ρ4) hp4.1).2.2.2.1; rcases ρ4 with _ | ⟨_, _ | ⟨⟨_, h'⟩, _⟩⟩; exact h3)))
      (prngE_to_cpaE_mk (PNoOpQ(fun _ _ => True) (esAbort (.fst v8)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))))
    have hCtOut : PSOK P4 (PE (.inl (.inl (.inl (.inl (.some (.snd (.var .zero)))))))) (fun _ o => PbaOutPost ℓ n q k Pt o) 0 :=
      PNoOp (.inl (.inl (.inl (.inl (.some (.snd (.var .zero))))))) rfl (fun _ _ _ => trivial)
        (fun ρ4 hp4 _ => by rcases ρ4 with _ | ⟨⟨_, ct⟩, _⟩; exact pbaOutPost_tr_some ⟨hp4.2.2.1, hp4.2.2.2.1, hp4.2.2.2.2⟩)
    have hTail : PSOK P4 (PE (.pair (.pair (esMk (cRecordE (q + 1) (2 + 1) s1Var p0Var (.fst (.var .zero)) recE (.bool false))
          (.snd (.var (.succ .zero))) (esAbort (.fst v8))) (.fst (.snd v8))) (.fst (.snd (.snd v8)))))
        (fun _ (sOut : (mapTy (fSortCKA ℓ Pt) (PbaStage2EsTy ℓ Pt)).denote) => PbaEsInv ℓ Pt q qep' (k + 1) sOut.1.1) 0 :=
      (prng_pair (prng_pair hEsOut (PNoOpQ(fun _ _ => True) (.fst (.snd v8)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
        (PNoOpQ(fun _ _ => True) (.fst (.snd (.snd v8))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))).conseq
        (fun _ h => h) (fun _ _ _ h => ⟨h.1.1.1, h.1.1.2.1⟩) (by omega)
    exact (prng_ret (prng_pair hCtOut hTail)).conseq (fun _ h => h) (fun _ _ _ h => ⟨h.2, h.1⟩) (by omega)

private theorem pbaTransmitArm_sessOK {qep' k : ℕ} (hk_le : k ≤ q) (hqep' : qep' ≤ q + 5)
    (tL : Option ℕ) (t : ℕ) (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    (htL : ∀ l, tL = some l → Fits w l) (ht0 : Fits w t) (htH : Fits w (healEpoch tL))
    (hkHooks : HooksC OO_p (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hStartEq : ∀ {Γ'}, hkHooks.startSend (Γ' := Γ') = prngBucketAuthStartSendC (q + 1) tL t)
    (hFsSendEq : ∀ {Γ'}, hkHooks.fsSend (Γ' := Γ') = prngBucketAuthFsSendC)
    {s3T s2T s1T : Ty (Fig8CkaSig ℓ Pt)} {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : EnvP (PbaTrArg ℓ Pt :: s3T :: s2T :: s1T :: PbaTup4 ℓ Pt :: Γ0) → Prop}
    (hP : ∀ ρ, P ρ → PbaEsInv ℓ Pt q qep' k (envHd (envTl (envTl (envTl (envTl ρ))))).1 ∧ prngMOK (envHd ρ).2.1) :
    PSOK P
      (PC (show Comp OO_p (PrngShallowIface ℓ Pt) _ (PbaOutTy ℓ Pt) from
        rdsl [x, _s3, _s2, _s1, (es0, winEp0, forgedMode, _q0)] do
          (p0, m0, r0) ← return x
          if orE (esAbort es0) (cGsWin (esG es0)) then
            return (.inl (.inl (.inl (.inl none))), ((es0, winEp0), forgedMode))
          else
            match cEpMgmtE (raw (2 + 1)) (raw qep') (esG es0) p0 (isSomeE r0) with
            | none => return (.inl (.inl (.inl (.inl none))), ((es0, winEp0), forgedMode))
            | some s1 =>
              (res, h') ← vSendC (raw hkHooks) (esH es0) s1 p0 (pGet (cGsSt s1) p0) m0 none r0
              match res with
              | none =>
                return (.inl (.inl (.inl (.inl none))), ((esMk (esG es0) h' true, winEp0), forgedMode))
              | some (st', ct) =>
                let recE := ((p0, pGet (cGsEpoch s1) p0, pGet (cGsIdx s1) p0 + 1), m0, ct)
                let g' := cRecordE (raw (q + 1)) (raw (2 + 1)) s1 p0 st' recE false
                return (.inl (.inl (.inl (.inl (some ct)))),
                  ((esMk g' h' (esAbort es0), winEp0), forgedMode))))
      (fun _ out => PbaFullPost ℓ n q qep' k Pt out) (PbaBtr ℓ q) := by
  have hf := engineFits_of_prngSlice (ℓ := ℓ) (n := n) (qep := qep) (π := { auth := true, tL := tL, tStar := 0 })
    hWin hW hqep' hk_le (Nat.zero_le _) htL_le
  have hLit := prngSiteD_pure_lit_bounds (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam
  let Γtr := PbaTrArg ℓ Pt :: s3T :: s2T :: s1T :: PbaTup4 ℓ Pt :: Γ0
  refine prng_le (prng_let (Qa := fun _ (xv : Bool × CM ℓ Pt × Option (BitVec 256)) => prngMOK xv.2.1) (Ba := 0) (Bb := PbaBtr ℓ q)
    (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ hp _ => by have h := (hP ρ hp).2; rcases ρ with _ | ⟨_, _⟩; exact h)) ?_) (by omega)
  refine exposeGoalP ?_; intro P1
  let v5 : Expr OO_p (PbaTrArg ℓ Pt :: Γtr) (PbaTup4 ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
  have hRetNone1 : ∀ {Px : EnvP (PbaTrArg ℓ Pt :: Γtr) → Prop},
      (∀ ρ1, Px ρ1 → PbaEsInv ℓ Pt q qep' k (envHd (envTl (envTl (envTl (envTl (envTl ρ1)))))).1) →
      PSOK Px (PC (show Comp OO_p (PrngShallowIface ℓ Pt) _ (PbaOutTy ℓ Pt) from
        .ret (.pair (.inl (.inl (.inl (.inl .none)))) (.pair (.pair (.fst v5) (.fst (.snd v5))) (.fst (.snd (.snd v5)))))))
        (fun _ out => PbaFullPost ℓ n q qep' k Pt out) (PbaBtr ℓ q) :=
    fun hPx => prng_le (prng_ret (PNoOp _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩) (fun ρ1 hp1 _ => by
      have hes0 := hPx ρ1 hp1
      rcases ρ1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨es0, win0, fm, _⟩, _⟩⟩⟩⟩⟩⟩
      exact ⟨hes0.mono pbaInvMono (Nat.le_succ k), pbaOutPost_none_tr⟩))) (Nat.zero_le _)
  have hAbortWin : PSOK P1 (PE (orE (esAbort (.fst v5)) (cGsWin (esG (.fst v5))))) (fun _ _ => True) 0 :=
    prng_leE (prng_orE (PNoOp (esAbort (.fst v5)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (PNoOp (cGsWin (esG (.fst v5))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))) (by omega)
  refine prng_le (prng_ite_u hAbortWin (hRetNone1 fun ρ1 hp1 => (hP (envTl ρ1) hp1.1).1) ?_) (by omega)
  have hEp : PSOK P1 (PE (cEpMgmtE (2 + 1) qep' (esG (.fst v5)) (.fst (.var .zero)) (isSomeE (.snd (.snd (.var .zero))))))
      (fun _ o => ∀ s1, o = some s1 →
        PbaCgsInv ℓ Pt q qep' k (k + 1) s1 ∧ s1.2.2.2.2.1.1 ≤ k ∧ s1.2.2.2.2.1.2 ≤ k ∧
        s1.2.2.2.2.2.2.1.length ≤ k ∧ (∀ r ∈ s1.2.2.2.2.2.2.1, RecInv qep' k (prngRawCap ℓ) (prngMCap ℓ) 512 r) ∧
        s1.2.2.2.2.2.2.2.1.length ≤ k ∧ s1.2.2.2.2.2.2.2.2.2.2.2.length ≤ k) 0 :=
    cpaE_mk_to_prngE ((callPrngEngine cEpMgmtE_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
      hf.hw64 hf.hk hf.hEpΔ
      (prngE_to_cpaE_mk (PNoOp (esG (.fst v5)) rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ => by
        have hes0 := (hP (envTl ρ1) hp1.1).1.1; rcases ρ1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨es0, _⟩, _⟩⟩⟩⟩⟩⟩; exact hes0)))
      (prngE_to_cpaE_mk (PNoOp (.fst (.var .zero)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
      (prngE_to_cpaE_mk (PNoOp (isSomeE (.snd (.snd (.var .zero)))) rfl (fun ρ1 _ _ => by rcases ρ1 with _ | ⟨⟨_, _, r0⟩, _⟩; exact ⟨trivial, by cases r0 <;> exact trivial⟩) (fun _ _ _ => trivial))))
  refine prng_le (prng_caseOpt (Bbody := PbaBtr ℓ q)
    (Qa := fun _ (s1 : CGs ℓ Pt (CVP ℓ Pt (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs))) =>
      PbaCgsInv ℓ Pt q qep' k (k + 1) s1 ∧ s1.2.2.2.2.1.1 ≤ k ∧ s1.2.2.2.2.1.2 ≤ k ∧
      s1.2.2.2.2.2.2.1.length ≤ k ∧ (∀ r ∈ s1.2.2.2.2.2.2.1, RecInv qep' k (prngRawCap ℓ) (prngMCap ℓ) 512 r) ∧
      s1.2.2.2.2.2.2.2.1.length ≤ k ∧ s1.2.2.2.2.2.2.2.2.2.2.2.length ≤ k)
    hEp (fun _ s1 _ h => h s1 rfl) (hRetNone1 fun ρ1 hp1 => (hP (envTl ρ1) hp1.1.1).1) ?_) (by omega)
  refine exposeGoalP ?_; intro P2
  have hSend0 := (callPrngEngine vSendC_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
    pbaInvMono hkHooks hf.hw64 hf.hk (hsMid := pbaHsOK (k + 1)) (fun _ hv => pbaInvMono.hs_mono (Nat.le_succ k) hv) (fun _ hv => hv)
    hLit.1 hLit.2.1 hLit.2.2.1 (rOK := fun _ => True) (mOK := prngMOK) (pairOK := fun _ => True) (ctOK := prngCtOK)
    (by dsimp only [prngCtOK]; simp)
    (fun hE ctxE pE tE γE σE rE => pba_startSend_cb hWin hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le tL t htL ht0 htH hkHooks (fun {_} => hStartEq) hE ctxE pE tE γE σE rE)
    (fun hE ctxE pE tE ssE hdrE mE pairE => pba_fsSend_cb hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le hkHooks (fun {_} => hFsSendEq) hE ctxE pE tE ssE hdrE mE pairE)
    (Γ := cGsTy (PrngVpTy ℓ Pt) :: PbaTrArg ℓ Pt :: Γtr) (P := P2)
    (h := esH (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (ctx := .var .zero)
    (p := .fst (.var (.succ .zero))) (s := pGet (cGsSt (.var .zero)) (.fst (.var (.succ .zero))))
    (m := .fst (.snd (.var (.succ .zero)))) (pair := .none) (r := .snd (.snd (.var (.succ .zero))))
    (prngE_to_cpaE_mk (PNoOp _ rfl (fun _ _ _ => trivial) (fun ρ2 hp2 _ => by
      have hes0 := (hP (envTl (envTl ρ2)) hp2.1.1).1.2; rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨es0, _⟩, _⟩⟩⟩⟩⟩⟩⟩; exact hes0)))
    (prngE_to_cpaE_mk (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2.1)))
    (prngE_to_cpaE_mk (PNoOp (.fst (.var (.succ .zero))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
    (prngE_to_cpaE_mk (PNoOp _ rfl (fun _ _ _ => exprFitsW_pGet_eval _ _ _ trivial trivial) (fun ρ2 hp2 _ => by
      rcases ρ2 with _ | ⟨⟨⟨vA, vB⟩, _⟩, _ | ⟨⟨pb, _⟩, _⟩⟩; change Bool at pb; cases pb; exact hp2.2.1.1; exact hp2.2.1.2.1)))
    (prngE_to_cpaE_mk (PNoOp (.fst (.snd (.var (.succ .zero)))) rfl (fun _ _ _ => trivial) (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, m0, _⟩, _⟩⟩; exact hp2.1.2)))
    (prngE_to_cpaE_mk (PNoOp .none rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
    (prngE_to_cpaE_mk (PNoOp (.snd (.snd (.var (.succ .zero)))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
  refine prng_le (prng_bind (Ba := PbaBtr ℓ q) (Bb := 0) ((cpaC_mk_to_prngC hSend0).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [PbaBtr]; omega)) ?_) (by omega)
  exact pbaTransmitRes_sessOK hWin hW hLawfulPt C K idOf Dh encPt encT decT lam hk_le hqep' tL htL_le
    (fun ρ3 hp3 => ⟨(hP (envTl (envTl (envTl ρ3))) hp3.1.1.1).1.1, hp3.1.1.2, hp3.1.2, hp3.2⟩)

omit hℓ hPt in
private theorem pbaCorrArm_sessOK {qep' k Brev : ℕ} (hk_le : k ≤ q) (hqep' : qep' ≤ q + 5)
    (tL : Option ℕ) (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    (revealFn : ∀ {Γ' : List (Ty (Fig8CkaSig ℓ Pt))},
      Expr OO_p Γ' (PbaHsTy ℓ Pt) → Expr OO_p Γ' (cGsTy (PrngVpTy ℓ Pt)) →
      Expr OO_p Γ' .bool → Expr OO_p Γ' (PrngVpTy ℓ Pt) →
      Comp OO_p (PrngShallowIface ℓ Pt) Γ' (.prod (.opt (PrngPsTy ℓ Pt)) (PbaHsTy ℓ Pt)))
    (hRev : ∀ {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : EnvP Γh → Prop}
        (hE : Expr OO_p Γh (PbaHsTy ℓ Pt)) (ctxE : Expr OO_p Γh (cGsTy (PrngVpTy ℓ Pt)))
        (pE : Expr OO_p Γh .bool) (vpE : Expr OO_p Γh (PrngVpTy ℓ Pt)),
      PSOK Ph (PE hE) (fun _ hv => pbaHsOK k hv) 0 → PSOK Ph (PE ctxE) (fun _ _ => True) 0 →
      PSOK Ph (PE vpE) (fun _ v => PbaVpInv ℓ Pt k v) 0 →
      PSOK Ph (PC (revealFn hE ctxE pE vpE)) (fun _ y => pbaHsOK (k + 1) y.2 ∧ ∀ st, y.1 = some st → prngPsOK q st) Brev)
    {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))} {P : EnvP (.bool :: PbaTup4 ℓ Pt :: Γ0) → Prop}
    (hP : ∀ ρ, P ρ → PbaEsInv ℓ Pt q qep' k (envHd (envTl ρ)).1) :
    PSOK P
      (PC (show Comp OO_p (PrngShallowIface ℓ Pt) _ (PbaOutTy ℓ Pt) from
        rdsl [p0, (es0, winEp0, forgedMode, _q0)] do
          let s0 := esG es0
          if orE (esAbort es0) (orE (cGsWin s0) (!(cCorrAllowedE (raw (q + 1)) s0 p0))) then
            return (.inr none, ((es0, winEp0), forgedMode))
          else
            let s1 := cAfterCorrE (raw (q + 1)) s0 p0
            (res, h') ← revealFn (esH es0) s0 p0 (pGet (cGsSt s0) p0)
            match res with
            | none => return (.inr none, ((esMk s0 h' true, winEp0), forgedMode))
            | some stOut =>
              return (.inr (some stOut), ((esMk s1 h' (esAbort es0), winEp0), forgedMode))))
      (fun _ out => PbaFullPost ℓ n q qep' k Pt out) Brev := by
  let M := prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)
  have hf := engineFits_of_prngSlice (ℓ := ℓ) (n := n) (qep := qep) (π := { auth := true, tL := tL, tStar := 0 })
    hWin hW hqep' hk_le (Nat.zero_le _) htL_le
  let Γcr := .bool :: PbaTup4 ℓ Pt :: Γ0
  let v1 : Expr OO_p Γcr (PbaTup4 ℓ Pt) := .var (.succ .zero)
  have hCorrOk0 : PMkE P (cCorrAllowedE (q + 1) (esG (.fst v1)) (.var .zero)) (fun _ _ => True) 0 :=
    (callPrngEngine cCorrAllowedE_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
      (q + 1) hf.fits_L
      (prngE_to_cpaE_mk (PNoOp (esG (.fst v1)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
      (prngE_to_cpaE_mk (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
  have hRefuse : PSOK P (PE (orE (esAbort (.fst v1)) (orE (cGsWin (esG (.fst v1))) (.not (cCorrAllowedE (q + 1) (esG (.fst v1)) (.var .zero)))))) (fun _ _ => True) 0 :=
    prng_leE (prng_orE (PNoOp (esAbort (.fst v1)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (prng_orE (PNoOp (cGsWin (esG (.fst v1))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (prng_not (cpaE_mk_to_prngE hCorrOk0)))) (by omega)
  refine prng_le (prng_ite_u (Bbody := Brev) hRefuse
    (prng_le (prng_ret (PNoOp _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩) (fun ρ hp _ => by
      have hes0 := hP ρ hp; rcases ρ with _ | ⟨_, _ | ⟨⟨es0, win0, fm, _⟩, _⟩⟩
      exact ⟨hes0.mono pbaInvMono (Nat.le_succ k), pbaOutPost_none_cr⟩))) (Nat.zero_le _)) ?_) (by omega)
  have hCall := hRev (Γh := Γcr) (Ph := P) (esH (.fst v1)) (esG (.fst v1)) (.var .zero) (pGet (cGsSt (esG (.fst v1))) (.var .zero))
    (PNoOp (esH (.fst v1)) rfl (fun _ _ _ => trivial) (fun ρ hp _ => by have h := (hP ρ hp).2; rcases ρ with _ | ⟨_, _ | ⟨⟨es0, _⟩, _⟩⟩; exact h))
    (PNoOp (esG (.fst v1)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (PNoOp _ rfl (fun _ _ _ => exprFitsW_pGet_eval _ _ _ trivial trivial) (fun ρ hp _ => by
      have hes0 := (hP ρ hp).1; rcases ρ with _ | ⟨pb, _ | ⟨⟨⟨⟨vA, vB⟩, _⟩, _⟩, _⟩⟩; change Bool at pb; cases pb; exact hes0.1; exact hes0.2.1))
  refine prng_le (prng_bind (Bb := 0) hCall ?_) (by omega)
  let rvResTy : Ty (Fig8CkaSig ℓ Pt) := .prod (.opt (PrngPsTy ℓ Pt)) (PbaHsTy ℓ Pt)
  refine prng_le (prng_caseOpt (Bbody := 0) (Qa := fun _ st => prngPsOK q st)
    (PNoOpQ(fun ρ x => x = (compilePureAuxExpr M (.fst (Expr.var (Γ := rvResTy :: Γcr) .zero))).eval ρ)
      (.fst (Expr.var (Γ := rvResTy :: Γcr) .zero)) rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl))
    (fun ρ2 st hp2 hEq => by rcases ρ2 with _ | ⟨⟨res, h'⟩, _⟩; exact hp2.2.2 st hEq.symm) ?_ ?_) (by omega)
  · exact prng_ret (PNoOp _ rfl (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩) (fun ρ2 hp2 _ => by
      have hes0 := (hP (envTl ρ2) hp2.1.1).1; rcases ρ2 with _ | ⟨⟨_, h'⟩, _ | ⟨_, _ | ⟨⟨es0, win0, fm, _⟩, _⟩⟩⟩
      exact ⟨⟨pbaCgsInv_step hes0, hp2.1.2.1⟩, pbaOutPost_none_cr⟩))
  · refine exposeGoalP ?_; intro P3
    let ctx3 := PrngPsTy ℓ Pt :: rvResTy :: Γcr
    let v3 : Expr OO_p ctx3 (PbaTup4 ℓ Pt) := .var (.succ (.succ (.succ .zero)))
    have hAfter0 : PMkE P3 (cAfterCorrE (q + 1) (esG (.fst v3)) (.var (.succ (.succ .zero))))
        (fun _ g' => PbaCgsInv ℓ Pt q qep' (k + 1) (k + 1) g') 0 :=
      (callPrngEngine cAfterCorrE_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
        hf.fits_L hf.hk
        (prngE_to_cpaE_mk (PNoOp (esG (.fst v3)) rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by
          have hes0 := (hP (envTl (envTl ρ3)) hp3.1.1).1; rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨es0, _⟩, _⟩⟩⟩⟩
          exact hes0.mono_vp (fun _ hv => hv.mono (Nat.le_succ k) (fun _ _ => trivial) (fun _ _ => trivial)
            (fun _ => pbaInvMono.ssv_mono (Nat.le_succ k)) (fun _ => pbaInvMono.rsv_mono (Nat.le_succ k))) le_rfl)))
        (prngE_to_cpaE_mk (PNoOp (.var (.succ (.succ .zero))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
    have hEsOut := cpaE_mk_to_prngE ((callPrngEngine esMk_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
      hAfter0
      (prngE_to_cpaE_mk (PNoOpQ(fun _ hv => pbaHsOK (k + 1) hv) (.snd (.var (.succ .zero))) rfl (fun _ _ _ => trivial)
        (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨_, _ | ⟨⟨_, h'⟩, _⟩⟩; exact hp3.1.2.1)))
      (prngE_to_cpaE_mk (PNoOpQ(fun _ _ => True) (esAbort (.fst v3)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))))
    have hStOut : PSOK P3 (PE (.inr (.some (.var .zero)))) (fun _ o => PbaOutPost ℓ n q k Pt o) 0 :=
      PNoOp (.inr (.some (.var .zero))) rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨stOut, _⟩; exact pbaOutPost_cr_some hp3.2)
    have hTail : PSOK P3 (PE (.pair (.pair (esMk (cAfterCorrE (q + 1) (esG (.fst v3)) (.var (.succ (.succ .zero))))
          (.snd (.var (.succ .zero))) (esAbort (.fst v3))) (.fst (.snd v3))) (.fst (.snd (.snd v3)))))
        (fun _ (sOut : (mapTy (fSortCKA ℓ Pt) (PbaStage2EsTy ℓ Pt)).denote) => PbaEsInv ℓ Pt q qep' (k + 1) sOut.1.1) 0 :=
      (prng_pair (prng_pair hEsOut (PNoOpQ(fun _ _ => True) (.fst (.snd v3)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
        (PNoOpQ(fun _ _ => True) (.fst (.snd (.snd v3))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))).conseq
        (fun _ h => h) (fun _ _ _ h => ⟨h.1.1.1, h.1.1.2.1⟩) (by omega)
    exact (prng_ret (prng_pair hStOut hTail)).conseq (fun _ h => h) (fun _ _ _ h => ⟨h.2, h.1⟩) (by omega)

local macro "PMkB" : term =>
  `(mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := prngBmax q) (I := prngTargetIface ℓ Pt)
      (I₁ := PrngShallowIface ℓ Pt)
      (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro
      (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro)

-- Deep nested `Ty.prod` in `PbaEsTy` during `deliverEC` `mapCtx`/`compilePureAuxComp` kernel reduction.
set_option maxRecDepth 1024 in
private theorem pbaDeliverCall_sessOK {qep' k Bsr : ℕ} (hk_le : k ≤ q) (hqep' : qep' ≤ q + 5)
    (tL : Option ℕ) (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    (hkHooks : HooksC OO_p (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hsMid : (mapTy (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote → Prop)
    (hMid0 : ∀ hv, pbaHsOK k hv → hsMid hv) (hMid1 : ∀ hv, hsMid hv → pbaHsOK (k + 1) hv)
    (hStartRecv : ∀ {Γh} {Ph : EnvP Γh → Prop} (hE : Expr OO_p Γh (PbaHsTy ℓ Pt))
        (ctxE : Expr OO_p Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_p Γh .bool)
        (tE : Expr OO_p Γh .nat) (γE : Expr OO_p Γh (.base .γ)) (σE : Expr OO_p Γh (.opt (.base .sig)))
        (tnE : Expr OO_p Γh (.base .t)),
      PMkE Ph hE (fun _ hv => pbaHsOK k hv) 0 → PMkE Ph ctxE (fun _ gv => PbaCgsInv ℓ Pt q qep' k k gv) 0 →
      PMkE Ph pE (fun _ _ => True) 0 → PMkE Ph tE (fun _ tv => tv ≤ k + 1) 0 →
      PMkE Ph γE (fun _ _ => True) 0 → PMkE Ph σE (fun _ _ => True) 0 →
      PMkE Ph tnE (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) 0 →
      PMkC Ph (hkHooks.startRecv hE ctxE pE tE γE σE tnE)
        (fun _ y => hsMid y.2 ∧ ∀ inner γ' σ' rs, y.1 = some inner → inner = some (γ', σ', rs) →
          True ∧ True ∧ prngRsvOK k rs ∧ prngRsvCost rs = 0) Bsr)
    (hFsRecv : ∀ {Γh} {Ph : EnvP Γh → Prop} (hE : Expr OO_p Γh (PbaHsTy ℓ Pt))
        (ctxE : Expr OO_p Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_p Γh .bool)
        (tE : Expr OO_p Γh .nat) (rsE : Expr OO_p Γh (.base .rs)) (hdrE : Expr OO_p Γh (PrngHdrTy ℓ Pt))
        (eE : Expr OO_p Γh (.base .ct)) (recE : Expr OO_p Γh (.opt (PrngRecTy ℓ Pt))),
      PMkE Ph hE (fun _ hv => hsMid hv) 0 → PMkE Ph ctxE (fun _ gv => PbaCgsInv ℓ Pt q qep' k k gv) 0 →
      PMkE Ph pE (fun _ _ => True) 0 → PMkE Ph tE (fun _ tv => tv ≤ k + 1) 0 →
      PMkE Ph rsE (fun ρ rsv => prngRsvOK k rsv ∧ rsv = (compilePureAuxExpr PMkB rsE).eval ρ) 0 →
      PMkE Ph hdrE (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) 0 →
      PMkE Ph eE (fun _ (ev : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ev.2.1.1.length ≤ prngWLen ℓ n) 0 →
      PMkE Ph recE (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep' k (prngRawCap ℓ) (prngMCap ℓ) 512 r1) 0 →
      PMkC Ph (hkHooks.fsRecv hE ctxE pE tE rsE hdrE eE recE)
        (fun ρh y => pbaHsOK (k + 1) y.2 ∧ ∀ inner v' idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
          prngRsvOK (k + 1) v' ∧
          prngRsvCost v' ≤ prngRsvCost ((compilePureAuxExpr PMkB rsE).eval ρh) + maxForwardJumps ∧
          prngRrMsgOK q ℓ n (idx, mOut))
        (prngFsRecvBudget ℓ n))
    (hCommitEq : ∀ {Γ'}, hkHooks.commit (Γ' := Γ') = prngBucketAuthCommitC)
    {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : EnvP Γx → Prop}
    (esE : Expr OO_p Γx (PbaEsTy ℓ Pt)) (xE : Expr OO_p Γx (.prod .bool (PrngHdrCtTy ℓ Pt)))
    (hes : PSOK Px (PE esE) (fun _ ev => PbaEsInv ℓ Pt q qep' k ev) 0)
    (hx : PSOK Px (PE xE) (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ prngWLen ℓ n) 0) :
    PSOK Px (PC (deliverEC hkHooks (q + 1) maxForwardJumps (bucketAuthCfgEC 1 tL) esE xE))
      (fun _ out => PbaEsInv ℓ Pt q qep' (k + 1) out.2 ∧
        ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ prngBmax q ∧ (∀ m', mo' = some m' → prngRrMsgOK q ℓ n (i', m')))
      (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + Bsr + prngFsRecvBudget ℓ n +
        (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000))) := by
  have hf := engineFits_of_prngSlice (ℓ := ℓ) (n := n) (qep := qep) (π := { auth := true, tL := tL, tStar := 0 })
    hWin hW hqep' hk_le (Nat.zero_le _) htL_le
  have hkBmax : k ≤ prngBmax q := le_trans hk_le (q_le_prngBmax q)
  obtain ⟨_, _, _, _, _, hsFitE, hℓFit, hmFit⟩ := fits_prngRecv_and_eq hWin hℓ hW
  have hLit := prngSiteD_pure_lit_bounds (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam
  exact cpaC_M_to_prngC_le
    ((callPrngEngine deliverEC_hsMid_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
      pbaInvMono hkHooks (bucketAuthCfgEC 1 tL) hf hkBmax (hsMid := hsMid) hMid0 hMid1
      hsFitE hℓFit hmFit (fun p q' _ _ => hLit.2.2.2.2.2.2.2 p q')
      (fun x y hx' _ => prngSiteD_bytesEq_ser_le hWin hLawfulPt hPt C K Dh encPt encT decT lam x y hx')
      hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 hLit.2.2.2.1
      (fun x y _ hy => prngSiteD_bytesEq_msg_le hWin hLawfulPt hPt C K Dh encPt encT decT lam x y hy)
      hLit.2.2.2.2.2.1
      (fun x y _ hy => prngSiteD_bytesEq_msg_le hWin hLawfulPt hPt C K Dh encPt encT decT lam x y hy)
      hLit.2.2.2.2.2.2.1 (rrMsgOK := prngRrMsgOK q ℓ n) prngRrMsgOK_split
      (fun hE ctxE pE tE γE σE tnE hh hctx hp ht0 hγ hσ htn =>
        prngMkC_to_cpaC_M (hStartRecv hE ctxE pE tE γE σE tnE (cpaE_M_to_prngMkE hh) (cpaE_M_to_prngMkE hctx)
          (cpaE_M_to_prngMkE hp) (cpaE_M_to_prngMkE ht0) (cpaE_M_to_prngMkE hγ) (cpaE_M_to_prngMkE hσ) (cpaE_M_to_prngMkE htn)))
      (fun hE ctxE pE tE rsE hdrE eE recE hh hctx hp ht0 hrs hhdr he hrec =>
        prngMkC_to_cpaC_M (hFsRecv hE ctxE pE tE rsE hdrE eE recE (cpaE_M_to_prngMkE hh) (cpaE_M_to_prngMkE hctx)
          (cpaE_M_to_prngMkE hp) (cpaE_M_to_prngMkE ht0) (cpaE_M_to_prngMkE hrs) (cpaE_M_to_prngMkE hhdr) (cpaE_M_to_prngMkE he) (cpaE_M_to_prngMkE hrec)))
      (fun hE ctxE pE oldE newE hh hctx hp hold hnew =>
        prngMkC_to_cpaC_M (pba_commit_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hkHooks hCommitEq
          hE ctxE pE oldE newE (cpaE_M_to_prngMkE hh) (cpaE_M_to_prngMkE hctx) (cpaE_M_to_prngMkE hp)
          (cpaE_M_to_prngMkE hold) (cpaE_M_to_prngMkE hnew)))
      (Γ := Γx) (P := Px) (es := esE) (arg := xE) (prngE_to_cpaE_M hes) (prngE_to_cpaE_M hx))
    deliverCall_zero_le

-- Deep nested `Ty.prod` in `PbaEsTy` and `ckaSMQ` during `deliverEC` arm kernel reduction.
set_option maxRecDepth 1024 in
omit hℓ hW hPt in
private theorem pbaDl_sessOK {qep' k Btr Brc Bsr : ℕ}
    (tL : Option ℕ)
    (hkHooks : HooksC OO_p (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    {s2T s1T : Ty (Fig8CkaSig ℓ Pt)} {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    {Pdl : EnvP ((Ty.prod .bool (PrngHdrCtTy ℓ Pt) : Ty (Fig8CkaSig ℓ Pt)) :: s2T :: s1T :: PbaTup4 ℓ Pt :: Γ0) → Prop}
    (hCall : PSOK Pdl (PC (deliverEC hkHooks (q + 1) maxForwardJumps (bucketAuthCfgEC 1 tL)
        (.fst (.var (.succ (.succ (.succ .zero))))) (.var .zero)))
      (fun _ out => PbaEsInv ℓ Pt q qep' (k + 1) out.2 ∧
        ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ prngBmax q ∧ (∀ m', mo' = some m' → prngRrMsgOK q ℓ n (i', m')))
      (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + Bsr + prngFsRecvBudget ℓ n +
        (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000))))
    (hBrc : k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + Bsr + prngFsRecvBudget ℓ n +
      (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000)) ≤ Brc) :
    PSOK Pdl
      (PC (show Comp OO_p (PrngShallowIface ℓ Pt) _ (PbaOutTy ℓ Pt) from
        rdsl [x, _s2, _s1, (es0, winEp0, forgedMode, _q0)] do
          (out, es') ← deliverEC (raw hkHooks) (raw (q + 1)) (raw maxForwardJumps) (raw (bucketAuthCfgEC 1 tL)) es0 x
          return (.inl (.inl (.inr out)), ((es', winEp0), forgedMode))))
      (fun _ out => PbaFullPost ℓ n q qep' k Pt out) (max Btr Brc) := by
  refine prng_le (prng_bind (Bb := 0) (prng_le hCall (le_trans hBrc (le_max_right Btr Brc))) ?_) (by omega)
  exact prng_ret (PNoOp _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩)
    (fun ρ4 hp4 _ => by rcases ρ4 with _ | ⟨⟨out, es'⟩, _⟩; exact ⟨hp4.2.1, pbaOutPost_dl hp4.2.2⟩))

private theorem pbaInjectCall_sessOK {qep' k Bsr : ℕ} (hk_le : k ≤ q) (hqep' : qep' ≤ q + 5)
    (tL : Option ℕ) (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    (htLΔFit : ∀ l, tL = some l → Fits w (l + (2 + 1)))
    (hkHooks : HooksC OO_p (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hsMid : (mapTy (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote → Prop)
    (hMid0 : ∀ hv, pbaHsOK k hv → hsMid hv) (hMid1 : ∀ hv, hsMid hv → pbaHsOK (k + 1) hv)
    (hStartRecv : ∀ {Γh} {Ph : EnvP Γh → Prop} (hE : Expr OO_p Γh (PbaHsTy ℓ Pt))
        (ctxE : Expr OO_p Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_p Γh .bool)
        (tE : Expr OO_p Γh .nat) (γE : Expr OO_p Γh (.base .γ)) (σE : Expr OO_p Γh (.opt (.base .sig)))
        (tnE : Expr OO_p Γh (.base .t)),
      PMkE Ph hE (fun _ hv => pbaHsOK k hv) 0 → PMkE Ph ctxE (fun _ gv => PbaCgsInv ℓ Pt q qep' k k gv) 0 →
      PMkE Ph pE (fun _ _ => True) 0 → PMkE Ph tE (fun _ tv => tv ≤ k + 1) 0 →
      PMkE Ph γE (fun _ _ => True) 0 → PMkE Ph σE (fun _ _ => True) 0 →
      PMkE Ph tnE (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) 0 →
      PMkC Ph (hkHooks.startRecv hE ctxE pE tE γE σE tnE)
        (fun _ y => hsMid y.2 ∧ ∀ inner γ' σ' rs, y.1 = some inner → inner = some (γ', σ', rs) →
          True ∧ True ∧ prngRsvOK k rs ∧ prngRsvCost rs = 0) Bsr)
    (hFsRecv : ∀ {Γh} {Ph : EnvP Γh → Prop} (hE : Expr OO_p Γh (PbaHsTy ℓ Pt))
        (ctxE : Expr OO_p Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_p Γh .bool)
        (tE : Expr OO_p Γh .nat) (rsE : Expr OO_p Γh (.base .rs)) (hdrE : Expr OO_p Γh (PrngHdrTy ℓ Pt))
        (eE : Expr OO_p Γh (.base .ct)) (recE : Expr OO_p Γh (.opt (PrngRecTy ℓ Pt))),
      PMkE Ph hE (fun _ hv => hsMid hv) 0 → PMkE Ph ctxE (fun _ gv => PbaCgsInv ℓ Pt q qep' k k gv) 0 →
      PMkE Ph pE (fun _ _ => True) 0 → PMkE Ph tE (fun _ tv => tv ≤ k + 1) 0 →
      PMkE Ph rsE (fun ρ rsv => prngRsvOK k rsv ∧ rsv = (compilePureAuxExpr PMkB rsE).eval ρ) 0 →
      PMkE Ph hdrE (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) 0 →
      PMkE Ph eE (fun _ (ev : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ev.2.1.1.length ≤ prngWLen ℓ n) 0 →
      PMkE Ph recE (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep' k (prngRawCap ℓ) (prngMCap ℓ) 512 r1) 0 →
      PMkC Ph (hkHooks.fsRecv hE ctxE pE tE rsE hdrE eE recE)
        (fun ρh y => pbaHsOK (k + 1) y.2 ∧ ∀ inner v' idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
          prngRsvOK (k + 1) v' ∧
          prngRsvCost v' ≤ prngRsvCost ((compilePureAuxExpr PMkB rsE).eval ρh) + maxForwardJumps ∧
          prngRrMsgOK q ℓ n (idx, mOut))
        (prngFsRecvBudget ℓ n))
    (hCommitEq : ∀ {Γ'}, hkHooks.commit (Γ' := Γ') = prngBucketAuthCommitC)
    {s1T : Ty (Fig8CkaSig ℓ Pt)} {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    {Pij : EnvP ((Ty.prod .bool (PrngHdrCtTy ℓ Pt) : Ty (Fig8CkaSig ℓ Pt)) :: s1T :: PbaTup4 ℓ Pt :: Γ0) → Prop}
    (hPij : ∀ ρ2, Pij ρ2 → PbaEsInv ℓ Pt q qep' k (envHd (envTl (envTl ρ2))).1 ∧
      (let av : Bool × CHdrCt ℓ Pt := envHd ρ2; optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ prngWLen ℓ n)) :
    PSOK Pij (PC (injectEC hkHooks (q + 1) (2 + 1) qep' (bucketAuthCfgEC 1 tL) (.fst (.var (.succ (.succ .zero)))) (.var .zero)))
      (fun _ out => PbaEsInv ℓ Pt q qep' (k + 1) out.2 ∧
        ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ prngBmax q ∧ (∀ m', mo' = some m' → prngRrMsgOK q ℓ n (i', m')))
      (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + Bsr + prngFsRecvBudget ℓ n) := by
  have hf := engineFits_of_prngSlice (ℓ := ℓ) (n := n) (qep := qep) (π := { auth := true, tL := tL, tStar := 0 })
    hWin hW hqep' hk_le (Nat.zero_le _) htL_le
  have hΔ : Fits w (2 + 1) := fits_small_of_hw64 hWin.1 (by norm_num)
  obtain ⟨_, _, _, _, _, hsFitE, _, _⟩ := fits_prngRecv_and_eq hWin hℓ hW
  have hLit := prngSiteD_pure_lit_bounds (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam
  let ctxIj := (Ty.prod .bool (PrngHdrCtTy ℓ Pt) : Ty (Fig8CkaSig ℓ Pt)) :: s1T :: PbaTup4 ℓ Pt :: Γ0
  have hIj0 := (callPrngEngine injectEC_hsMid_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
    pbaInvMono hkHooks (bucketAuthCfgEC 1 tL) hf (hsMid := hsMid) hMid0 hMid1 hsFitE
    (fun p q' _ _ => hLit.2.2.2.2.2.2.2 p q')
    (fun x y hx' _ => prngSiteD_bytesEq_ser_le hWin hLawfulPt hPt C K Dh encPt encT decT lam x y hx')
    hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 (rrMsgOK := prngRrMsgOK q ℓ n) prngRrMsgOK_split
    (fun e he => (callPrngEngine validGuessE_optNatLit_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam) (2 + 1) tL hΔ htLΔFit he)
    hStartRecv hFsRecv
    (fun hE ctxE pE oldE newE => pba_commit_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hkHooks hCommitEq hE ctxE pE oldE newE)
    (Γ := ctxIj) (P := Pij) (es := .fst (.var (.succ (.succ .zero)))) (arg := .var .zero)
    (prngE_to_cpaE_mk (PNoOp (.fst (.var (.succ (.succ .zero)))) rfl (fun _ _ _ => trivial)
      (fun ρ2 hp2 _ => by have h := (hPij ρ2 hp2).1; rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨es0, _⟩, _⟩⟩⟩; exact h)))
    (prngE_to_cpaE_mk (PNoOp (.var .zero) rfl (fun _ _ _ => trivial)
      (fun ρ2 hp2 _ => by have h := (hPij ρ2 hp2).2; rcases ρ2 with _ | ⟨_, _⟩; exact h)))
  exact (cpaC_mk_to_prngC hIj0).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem pbaForgedIj_sessOK {qep' k Btr Brc : ℕ} (hk_le : k ≤ q) (hqep' : qep' ≤ q + 5)
    (tL : Option ℕ) (t : ℕ) (hqep1Fit : Fits w (qep' + 1)) (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    (htL3Fit : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 3)) (htLΔFit : ∀ l, tL = some l → Fits w (l + (2 + 1)))
    (ht0Fit : Fits w t) (htHFit : Fits w (healEpoch tL))
    (hBrc : (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + (3250000 * (q + 1) + 30000000) + prngFsRecvBudget ℓ n) + 3250000 ≤ Brc)
    {s1T : Ty (Fig8CkaSig ℓ Pt)} {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    {Pij : EnvP ((Ty.prod .bool (PrngHdrCtTy ℓ Pt) : Ty (Fig8CkaSig ℓ Pt)) :: s1T :: PbaTup4 ℓ Pt :: Γ0) → Prop}
    (hPij : ∀ ρ2, Pij ρ2 → PbaEsInv ℓ Pt q qep' k (envHd (envTl (envTl ρ2))).1 ∧
      (let av : Bool × CHdrCt ℓ Pt := envHd ρ2; optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ prngWLen ℓ n)) :
    PSOK Pij
      (PC (show Comp OO_p (PrngShallowIface ℓ Pt) _ (PbaOutTy ℓ Pt) from
        rdsl [x, _s1, (es0, winEp0, forgedMode, _q0)] do
          let wasWin := cGsWin (esG es0)
          let isNewForged := (x.2.1.1 == vpTcurNat (pGet (cGsSt (esG es0)) x.1) + 1) && !(isHonestHdrPRNGBucketE (esH es0) x.2.1)
          (out, es') ← injectEC (raw (hooksPRNGBucketAuthForgedHdrC (q + 1) (prngBmax q) 1 qep' tL t))
            (raw (q + 1)) (raw (2 + 1)) (raw qep') (raw (bucketAuthCfgEC 1 tL)) es0 x
          let winEp' := if !wasWin && cGsWin (esG es') && isNewForged then some x.2.1.1 else winEp0
          return (.inl (.inr out), ((es', winEp'), forgedMode))))
      (fun _ out => PbaFullPost ℓ n q qep' k Pt out) (max Btr Brc) := by
  have hf := engineFits_of_prngSlice (ℓ := ℓ) (n := n) (qep := qep) (π := { auth := true, tL := tL, tStar := 0 })
    hWin hW hqep' hk_le (Nat.zero_le _) htL_le
  have h1 : Fits w 1 := fits_small_of_hw64 hWin.1 (by norm_num)
  have hIj := pbaInjectCall_sessOK hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le hqep' tL htL_le htLΔFit
    (hooksPRNGBucketAuthForgedHdrC (q + 1) (prngBmax q) 1 qep' tL t) (pbaHsOK (k + 1))
    (fun _ hv => pbaInvMono.hs_mono (Nat.le_succ k) hv) (fun _ hv => hv)
    (fun hE ctxE pE tE γE σE tnE => pba_forgedStartRecv_cb hWin hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le tL t hqep1Fit htL3Fit ht0Fit htHFit hE ctxE pE tE γE σE tnE)
    (fun hE ctxE pE tE rsE hdrE eE recE => pba_forgedFsRecv_cb hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le tL t hE ctxE pE tE rsE hdrE eE recE)
    (fun {_} => rfl) hPij
  refine prng_le (prng_bind (Bb := 3250000) hIj ?_) (le_trans hBrc (le_max_right Btr Brc))
  refine exposeGoalP ?_; intro Pij2
  have hOutIj : PSOK Pij2 (PE (.inl (.inr (.fst (.var .zero))))) (fun _ o => PbaOutPost ℓ n q k Pt o) 0 :=
    PNoOp (.inl (.inr (.fst (.var .zero)))) rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨⟨out, es'⟩, _⟩; exact pbaOutPost_ij hp3.2.2)
  have hEsIj : PSOK Pij2 (PE (.snd (.var .zero))) (fun _ es' => PbaEsInv ℓ Pt q qep' (k + 1) es') 0 :=
    PNoOp (.snd (.var .zero)) rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨⟨_, _⟩, _⟩; exact hp3.2.1)
  have hCond1 : PSOK Pij2 (PE (.and (.not (cGsWin (esG (.fst (.var (.succ (.succ (.succ .zero)))))))) (cGsWin (esG (.snd (.var .zero)))))) (fun _ _ => True) 0 :=
    PNoOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
  have hEqEp : PSOK Pij2 (PE (.eqN (.fst (.fst (.snd (.var (.succ .zero)))))
        (.add (vpTcurNat (pGet (cGsSt (esG (.fst (.var (.succ (.succ (.succ .zero))))))) (.fst (.var (.succ .zero))))) (.nat 1)))) (fun _ _ => True) 0 :=
    PNoOp _ rfl (fun ρ3 hp3 _ => by
      have hes0 := (hPij _ hp3.1).1.1; rcases ρ3 with _ | ⟨_, _ | ⟨⟨pb, _⟩, _ | ⟨_, _ | ⟨⟨⟨⟨vA, vB⟩, _⟩, _⟩, _⟩⟩⟩⟩; change Bool at pb
      refine ⟨trivial, exprFitsW_pGet_eval _ _ _ trivial trivial, h1, ?_⟩
      cases pb <;> exact lt_of_le_of_lt (Nat.add_le_add_right (by first | exact hes0.1.1 | exact hes0.2.1.1) 1) hf.hk) (fun _ _ _ => trivial)
  have hHonH : PSOK Pij2 (PE (esH (.fst (.var (.succ (.succ (.succ .zero))))))) (fun _ _ => True) 0 :=
    PNoOp (esH (.fst (.var (.succ (.succ (.succ .zero)))))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hHonHdr : PSOK Pij2 (PE (.fst (.snd (.var (.succ .zero))))) (fun _ _ => True) 0 :=
    PNoOp (.fst (.snd (.var (.succ .zero)))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hNotHon : PSOK Pij2 (PE (.not (isHonestHdrPRNGBucketE (esH (.fst (.var (.succ (.succ (.succ .zero)))))) (.fst (.snd (.var (.succ .zero))))))) (fun _ _ => True) 3250000 :=
    (prng_not (lift_to_prngE (isHonestHdrPRNGBucketE_sessOK_prngQC (q := q) hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam _ _
      (prngE_to_lift hHonH) (prngE_to_lift hHonHdr)))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hWinEp := (prng_iteE_u (Q := fun _ _ => True) (prng_and hCond1 (prng_and hEqEp hNotHon))
    (PNoOp (.some (.fst (.fst (.snd (.var (.succ .zero)))))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (PNoOp (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega : 0 + (0 + 3250000) + max 0 0 ≤ 3250000)
  exact (prng_ret (prng_pair hOutIj (prng_pair (prng_pair hEsIj hWinEp)
    (PNoOpQ(fun _ _ => True) (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))))).conseq
    (fun _ h => h) (fun _ _ _ h => ⟨h.2.1.1, h.1⟩) (by omega)

private theorem pbaMainIj_sessOK {qep' k Btr Brc : ℕ} (hk_le : k ≤ q) (hqep' : qep' ≤ q + 5)
    (tL : Option ℕ) (t : ℕ) (hqep1Fit : Fits w (qep' + 1)) (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    (htL3Fit : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 3)) (htLΔFit : ∀ l, tL = some l → Fits w (l + (2 + 1)))
    (htHFit : Fits w (healEpoch tL)) (hBrc : k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 7000000 + prngFsRecvBudget ℓ n ≤ Brc)
    {s1T : Ty (Fig8CkaSig ℓ Pt)} {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    {Pij : EnvP ((Ty.prod .bool (PrngHdrCtTy ℓ Pt) : Ty (Fig8CkaSig ℓ Pt)) :: s1T :: PbaTup4 ℓ Pt :: Γ0) → Prop}
    (hPij : ∀ ρ2, Pij ρ2 → PbaEsInv ℓ Pt q qep' k (envHd (envTl (envTl ρ2))).1 ∧
      (let av : Bool × CHdrCt ℓ Pt := envHd ρ2; optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ prngWLen ℓ n)) :
    PSOK Pij
      (PC (show Comp OO_p (PrngShallowIface ℓ Pt) _ (PbaOutTy ℓ Pt) from
        rdsl [x, _s1, (es0, winEp0, forgedMode, _q0)] do
          let wasWin := cGsWin (esG es0)
          (out, es') ← injectEC (raw (hooksPRNGBucketAuthMainC (q + 1) (prngBmax q) 1 qep' tL t))
            (raw (q + 1)) (raw (2 + 1)) (raw qep') (raw (bucketAuthCfgEC 1 tL)) es0 x
          let winEp' := if !wasWin && cGsWin (esG es') then some x.2.1.1 else winEp0
          return (.inl (.inr out), ((es', winEp'), forgedMode))))
      (fun _ out => PbaFullPost ℓ n q qep' k Pt out) (max Btr Brc) := by
  have hIj := (pbaInjectCall_sessOK hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le hqep' tL htL_le htLΔFit
    (hooksPRNGBucketAuthMainC (q + 1) (prngBmax q) 1 qep' tL t) (pbaHsOK k) (fun _ hv => hv)
    (fun _ hv => pbaInvMono.hs_mono (Nat.le_succ k) hv)
    (fun hE ctxE pE tE γE σE tnE => pba_mainStartRecv_cb hWin hLawfulPt hPt C K idOf Dh encPt encT decT lam tL t hqep1Fit htL3Fit htHFit hE ctxE pE tE γE σE tnE)
    (fun hE ctxE pE tE rsE hdrE eE recE => pba_mainFsRecv_cb hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le tL t hE ctxE pE tE rsE hdrE eE recE)
    (fun {_} => rfl) hPij).conseq (fun _ h => h) (fun _ _ _ h => h) (le_trans hBrc (le_max_right Btr Brc))
  refine prng_le (prng_bind (Bb := 0) hIj ?_) (by omega)
  exact prng_ret (PNoOp _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial⟩, by split_ifs <;> exact trivial⟩⟩, trivial⟩)
    (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨⟨out, es'⟩, _⟩; exact ⟨hp3.2.1, pbaOutPost_ij hp3.2.2⟩))

private abbrev PbaS3T (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  (PbaTrArg ℓ Pt).sum (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))

private abbrev PbaS2T (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  (PbaS3T ℓ Pt).sum (.prod .bool (PrngHdrCtTy ℓ Pt))

private abbrev PbaS1T (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  (PbaS2T ℓ Pt).sum (.prod .bool (PrngHdrCtTy ℓ Pt))

omit hℓ in
private theorem redPRNGAuth_coreInit_sessOK {qep' t : ℕ} {tL : Option ℕ}
    (ht0Fit : Fits w t) (htHFit : Fits w (healEpoch tL)) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ : EnvP ([.unit] : List (Ty (Fig8CkaSig ℓ Pt))) => envHd (envTl ρ) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (compilePureAuxComp
          ⟨fSortCKA ℓ Pt, (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).opMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro⟩
          (redPRNGAuthBucketHybridProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL t :
            PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).init))
      (fun _ (y : (mapTy (fSortCKA ℓ Pt) (.prod .unit (PbaStage2EsTy ℓ Pt))).denote) => PbaEsInv ℓ Pt q qep' 0 y.2.1.1)
      (3250000 * (q + 1) + 35000250) := by
  refine liftReC_cpa_of_prngC ?_; dsimp only [redPRNGAuthBucketHybridProg]
  have hbFalse : PSOK (fun (ρ' : EnvP ([.bool, .unit] : List (Ty (Fig8CkaSig ℓ Pt)))) => envHd (envTl (envTl ρ')) = (idOf .A, idOf .B) ∧ True)
      (PE (.bool false : Expr _ ([.bool, .unit] : List (Ty (Fig8CkaSig ℓ Pt))) .bool)) (fun _ _ => True) 0 :=
    PNoOp (.bool false) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  exact prng_le (prng_bind (prngSampBitC_sessOK hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam (prngBmax q))
    (prng_bind (lift_to_prngC (initPRNGBucketAuthEStateC_sessOK_prngQC (qep' := qep') (q := q) hWin hW hLawfulPt hPt C K Dh encPt encT decT idOf lam tL t ht0Fit htHFit (.bool false) (prngE_to_lift hbFalse)))
      (prng_ret (PNoOp (.pair .unit (.pair (.pair (.var .zero) .none) (.var (.succ .zero)))) rfl
        (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩) (fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2))))) (by omega)

-- Deep nested `Ty.prod` in `PbaEsTy` during `deliverEC` arm elaboration.
set_option maxRecDepth 2048 in
private theorem redPRNGAuth_coreHandle_sessOK {qep' t m : ℕ} {tL : Option ℕ}
    (hqep' : qep' ≤ q + 5) (hqep1Fit : Fits w (qep' + 1))
    (htL_le : ∀ l, tL = some l → l ≤ qep' + 2) (htLFit : ∀ l, tL = some l → Fits w l)
    (htL3Fit : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 3)) (htLΔFit : ∀ l, tL = some l → Fits w (l + (2 + 1)))
    (ht0Fit : Fits w t) (htHFit : Fits w (healEpoch tL)) (hm : m < q) (tq : (Fig8G Pt ℓ).Domain) (htq : fig8QinOf Pt ℓ w n tq) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ : EnvP [PbaStage2EsTy ℓ Pt, PbaSMQ ℓ Pt] =>
        PbaEsInv ℓ Pt q qep' (q - (m + 1)) (envHd ρ).1.1 ∧
        envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc tq) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (compilePureAuxComp
          ⟨fSortCKA ℓ Pt, (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).opMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro⟩
          (redPRNGAuthBucketHybridProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL t :
            PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).handle))
      (fun _ (y : (mapTy (fSortCKA ℓ Pt) (PbaOutTy ℓ Pt)).denote) =>
        PbaEsInv ℓ Pt q qep' (q - m) y.2.1.1 ∧ prngHandleOutOK q n y.1 ∧ ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) y.1)
      (fig8XS ℓ n q) := by
  refine liftReC_cpa_of_prngC ?_
  let R : PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q) := redPRNGAuthBucketHybridProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL t
  let k := q - (m + 1); have hk : k < q := by omega
  have hk_le : k ≤ q := Nat.le_of_lt hk; have hk_sub : q - m = k + 1 := by omega
  have hBody : PSOK (fun ρ : EnvP [PbaStage2EsTy ℓ Pt, PbaSMQ ℓ Pt] =>
        PbaEsInv ℓ Pt q qep' k (envHd ρ).1.1 ∧ envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc tq) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (PC R.handle) (fun _ out => PbaFullPost ℓ n q qep' k Pt out) (max (PbaBtr ℓ q) (PbaBrc ℓ n q k)) := by
    dsimp only [R, redPRNGAuthBucketHybridProg]
    refine prng_le (prng_let (Qa := fun _ (z : (mapTy (fSortCKA ℓ Pt) (PbaEsTy ℓ Pt)).denote × Option ℕ × Bool × CSMQ ℓ Pt) =>
        PbaEsInv ℓ Pt q qep' k z.1 ∧ PbaQOk ℓ n Pt z.2.2.2) (Ba := 0) (Bb := max (PbaBtr ℓ q) (PbaBrc ℓ n q k))
      (PNoOp _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩) (fun ρ hp _ => by
        rcases ρ with _ | ⟨st, _ | ⟨qv, _⟩⟩; refine ⟨hp.1, ?_⟩; dsimp only
        rw [show qv = adaptQVal ((fig8SmCodec ℓ Pt).qenc tq) from hp.2.1]; exact adaptQVal_qenc_bounds hPt tq htq)) ?_) (by omega)
    refine exposeGoalP ?_; intro Ptop
    let Btop := max (PbaBtr ℓ q) (PbaBrc ℓ n q k)
    let Qa4 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : EnvP Γz → (Bool × CM ℓ Pt × Option (BitVec 256)) → Prop := fun _ x => prngMOK x.2.1 ∧ True
    let Qb4 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : EnvP Γz → (Bool × CM ℓ Pt × CM ℓ Pt × Option (BitVec 256)) → Prop := fun _ x => prngMOK x.2.1 ∧ prngMOK x.2.2.1 ∧ True
    let Qb3 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : EnvP Γz → (Bool × CHdrCt ℓ Pt) → Prop := fun _ x => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ prngWLen ℓ n
    let Qa3 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : EnvP Γz → (mapTy (fSortCKA ℓ Pt) (PbaS3T ℓ Pt)).denote → Prop := fun ρ s => match s with | .inl x => Qa4 ρ x | .inr y => Qb4 ρ y
    let Qa2 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : EnvP Γz → (mapTy (fSortCKA ℓ Pt) (PbaS2T ℓ Pt)).denote → Prop := fun ρ s => match s with | .inl x => Qa3 ρ x | .inr y => Qb3 ρ y
    let Qa1 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : EnvP Γz → (mapTy (fSortCKA ℓ Pt) (PbaS1T ℓ Pt)).denote → Prop := fun ρ s => match s with | .inl x => Qa2 ρ x | .inr y => Qb3 ρ y
    refine prng_le (prng_ite_u (Bb := 0) (Bbody := Btop) (PNoOp (.fst (.snd (.snd (.var .zero)))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) ?_ ?_) (by omega)
    · refine prng_le (prng_caseSum Btop Qa1 (fun _ (_ : Bool) => True) (PNoOp (.snd (.snd (.snd (.var .zero)))) rfl (fun _ _ _ => trivial) (fun ρ hp _ => by have hq0 := hp.2.2; rcases ρ with _ | ⟨⟨_, _, _, q0⟩, _⟩; rcases q0 with (((x | x) | x) | x) | x <;> exact hq0)) ?_ ?_) (by omega)
      · refine prng_le (prng_caseSum Btop Qa2 Qb3 (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨x, _⟩; rcases x with ((x | x) | x) | x <;> exact hp1.2)) ?_ ?_) (by omega)
        · refine prng_le (prng_caseSum Btop Qa3 Qb3 (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨x, _⟩; rcases x with (x | x) | x <;> exact hp2.2)) ?_ ?_) (by omega)
          · refine prng_le (prng_caseSum Btop Qa4 Qb4 (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨x, _⟩; rcases x with x | x <;> exact hp3.2)) ?_ ?_) (by omega)
            · exact (pbaTransmitArm_sessOK hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le hqep' tL t htL_le htLFit ht0Fit htHFit
                (hooksPRNGBucketAuthForgedHdrC (q + 1) (prngBmax q) 1 qep' tL t) (fun {_} => rfl) (fun {_} => rfl) (fun _ hp4 => ⟨hp4.1.1.1.1.2.1, hp4.2.1⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_left _ _)
            · exact prng_le (prng_ret (PNoOp _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩) (fun ρ4 hp4 _ => by
                have hes0 := hp4.1.1.1.1.2.1; rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨es0, _, _, _⟩, _⟩⟩⟩⟩⟩
                exact ⟨hes0.mono pbaInvMono (Nat.le_succ k), pbaOutPost_none_ch⟩))) (Nat.zero_le _)
          · exact pbaDl_sessOK hWin hLawfulPt C K idOf Dh encPt encT decT lam tL _
              (pbaDeliverCall_sessOK hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le hqep' tL htL_le _ (pbaHsOK (k + 1))
                (fun _ hv => pbaInvMono.hs_mono (Nat.le_succ k) hv) (fun _ hv => hv)
                (fun hE ctxE pE tE γE σE tnE => pba_forgedStartRecv_cb hWin hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le tL t hqep1Fit htL3Fit ht0Fit htHFit hE ctxE pE tE γE σE tnE)
                (fun hE ctxE pE tE rsE hdrE eE recE => pba_forgedFsRecv_cb hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le tL t hE ctxE pE tE rsE hdrE eE recE)
                (fun {_} => rfl) _ _
                (PNoOp (.fst (.var (.succ (.succ (.succ .zero))))) rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by have h := hp3.1.1.1.2.1; rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨es0, _⟩, _⟩⟩⟩⟩; exact h))
                (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by have h := hp3.2; rcases ρ3 with _ | ⟨_, _⟩; exact h)))
              (by dsimp only [PbaBrc]; omega)
        · exact pbaForgedIj_sessOK hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le hqep' tL t hqep1Fit htL_le htL3Fit htLΔFit ht0Fit htHFit (by dsimp only [PbaBrc]; omega) (fun _ hp2 => ⟨hp2.1.1.2.1, hp2.2⟩)
      · exact (pbaCorrArm_sessOK hWin hW hLawfulPt C K idOf Dh encPt encT decT lam hk_le hqep' tL htL_le (prngBucketAuthForgedHdrRevealC tL)
          (fun hE ctxE pE vpE hh hctx hvp => lift_to_prngC ((prngBucketAuthForgedHdrRevealC_sessOK_prngQC hWin hLawfulPt C K Dh encPt encT decT idOf lam hk_le tL htHFit hE ctxE pE vpE (prngE_to_lift hh) (prngE_to_lift hctx) (prngE_to_lift hvp)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega : 0 + 0 + 0 ≤ 0))) (fun _ hp1 => hp1.1.2.1)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)
    · refine prng_le (prng_caseSum Btop Qa1 (fun _ (_ : Bool) => True) (PNoOp (.snd (.snd (.snd (.var .zero)))) rfl (fun _ _ _ => trivial) (fun ρ hp _ => by have hq0 := hp.2.2; rcases ρ with _ | ⟨⟨_, _, _, q0⟩, _⟩; rcases q0 with (((x | x) | x) | x) | x <;> exact hq0)) ?_ ?_) (by omega)
      · refine prng_le (prng_caseSum Btop Qa2 Qb3 (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨x, _⟩; rcases x with ((x | x) | x) | x <;> exact hp1.2)) ?_ ?_) (by omega)
        · refine prng_le (prng_caseSum Btop Qa3 Qb3 (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨x, _⟩; rcases x with (x | x) | x <;> exact hp2.2)) ?_ ?_) (by omega)
          · refine prng_le (prng_caseSum Btop Qa4 Qb4 (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨x, _⟩; rcases x with x | x <;> exact hp3.2)) ?_ ?_) (by omega)
            · exact (pbaTransmitArm_sessOK hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le hqep' tL t htL_le htLFit ht0Fit htHFit
                (hooksPRNGBucketAuthMainC (q + 1) (prngBmax q) 1 qep' tL t) (fun {_} => rfl) (fun {_} => rfl) (fun _ hp4 => ⟨hp4.1.1.1.1.2.1, hp4.2.1⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_left _ _)
            · exact prng_le (prng_ret (PNoOp _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩) (fun ρ4 hp4 _ => by
                have hes0 := hp4.1.1.1.1.2.1; rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨es0, _, _, _⟩, _⟩⟩⟩⟩⟩
                exact ⟨hes0.mono pbaInvMono (Nat.le_succ k), pbaOutPost_none_ch⟩))) (Nat.zero_le _)
          · exact pbaDl_sessOK hWin hLawfulPt C K idOf Dh encPt encT decT lam tL _
              (pbaDeliverCall_sessOK hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le hqep' tL htL_le _ (pbaHsOK k)
                (fun _ hv => hv) (fun _ hv => pbaInvMono.hs_mono (Nat.le_succ k) hv)
                (fun hE ctxE pE tE γE σE tnE => pba_mainStartRecv_cb hWin hLawfulPt hPt C K idOf Dh encPt encT decT lam tL t hqep1Fit htL3Fit htHFit hE ctxE pE tE γE σE tnE)
                (fun hE ctxE pE tE rsE hdrE eE recE => pba_mainFsRecv_cb hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le tL t hE ctxE pE tE rsE hdrE eE recE)
                (fun {_} => rfl) _ _
                (PNoOp (.fst (.var (.succ (.succ (.succ .zero))))) rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by have h := hp3.1.1.1.2.1; rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨es0, _⟩, _⟩⟩⟩⟩; exact h))
                (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by have h := hp3.2; rcases ρ3 with _ | ⟨_, _⟩; exact h)))
              (by dsimp only [PbaBrc]; omega)
        · exact pbaMainIj_sessOK hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hk_le hqep' tL t hqep1Fit htL_le htL3Fit htLΔFit htHFit (by dsimp only [PbaBrc]; omega) (fun _ hp2 => ⟨hp2.1.1.2.1, hp2.2⟩)
      · exact (pbaCorrArm_sessOK hWin hW hLawfulPt C K idOf Dh encPt encT decT lam hk_le hqep' tL htL_le (prngBucketAuthRevealC tL)
          (fun hE ctxE pE vpE hh hctx hvp => lift_to_prngC ((prngBucketAuthRevealC_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam hk_le tL htLFit htHFit hE ctxE pE vpE (prngE_to_lift hh) (prngE_to_lift hctx) (prngE_to_lift hvp)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega : 0 + 0 + 0 + 800000 ≤ 800000))) (fun _ hp1 => hp1.1.2.1)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (le_trans (by dsimp only [prngFsSendBudget, PbaBtr]; omega) (le_max_left _ _))
  refine (sessOK_withValFitsW hBody).conseq (fun _ h => h) (fun _ y _ ⟨⟨hes', h1, h2, h3, h4, h5⟩, hvf⟩ => by
    rw [hk_sub]
    exact ⟨hes', ⟨(fun hc h => ⟨le_trans (h1 hc h).1 hk, (h1 hc h).2⟩), (fun hc h => ⟨le_trans (h2 hc h).1 hk, (h2 hc h).2⟩),
      (fun rr t' i' mo' h hr => ⟨le_trans (h3 rr t' i' mo' h hr).1 hk, (h3 rr t' i' mo' h hr).2⟩),
      (fun rr t' i' mo' h hr => ⟨le_trans (h4 rr t' i' mo' h hr).1 hk, (h4 rr t' i' mo' h hr).2⟩), h5⟩, hvf.1⟩)
    (prngAuthStep_le_fig8XS hℓ hk_le)

omit hℓ hW hPt in
private theorem redPRNGAuth_coreFin_sessOK {qep' t : ℕ} {tL : Option ℕ}
    (hL : Fits w (q + 1)) (hΔ : Fits w (2 + 1))
    (htLFit : ∀ l, tL = some l → Fits w l) (htLΔFit : ∀ l, tL = some l → Fits w (l + (2 + 1))) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ : EnvP [PbaStage2EsTy ℓ Pt, (.bool : Ty (Fig8CkaSig ℓ Pt))] => True ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (compilePureAuxComp
          ⟨fSortCKA ℓ Pt, (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).opMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro⟩
          (redPRNGAuthBucketHybridProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL t :
            PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).finish))
      (fun _ (_ : (mapTy (fSortCKA ℓ Pt) (.bool : Ty (Fig8CkaSig ℓ Pt))).denote) => True) fig8XF := by
  refine liftReC_cpa_of_prngC ?_; dsimp only [redPRNGAuthBucketHybridProg]
  refine prng_le (prng_let (Qa := fun _ (_ : (mapTy (fSortCKA ℓ Pt) (PbaEsTy ℓ Pt)).denote × Option ℕ) => True) (Ba := 0) (Bb := 0)
    (PNoOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)) ?_) prngFin0_le_fig8XF
  refine exposeGoalP ?_; intro _
  refine prng_le (prng_caseOpt (Bbody := 0) (Qe := fun _ _ => True) (Qa := fun _ (_ : ℕ) => True)
    (PNoOp (.snd (.var .zero)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (fun _ _ _ _ => trivial)
    (prng_ret (PNoOp (.bool false) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))) ?_) (by omega)
  refine exposeGoalP ?_; intro Pfin2
  have htLo : PSOK Pfin2 (PE (optNatLit tL)) (fun _ o => ∀ l, o = some l → Fits w (l + (2 + 1))) 0 :=
    PNoOp (optNatLit tL) (by cases tL <;> rfl) (fun _ _ _ => by cases tL with | none => exact trivial | some l => exact htLFit l rfl)
      (fun _ _ _ => by cases tL with | none => intro _ h; cases h | some l0 => intro l hl; injection hl with hl; subst hl; exact htLΔFit l0 rfl)
  let ctxFin2 : List (Ty (Fig8CkaSig ℓ Pt)) := .nat :: .prod (PbaEsTy ℓ Pt) (.opt .nat) :: [PbaStage2EsTy ℓ Pt, (.bool : Ty (Fig8CkaSig ℓ Pt))]
  have hAuth := cpaE_mk_to_prngE ((callPrngEngine cAuthOKE_sessOK ℓ w q Pt hWin hLawfulPt C K idOf Dh encPt encT decT lam)
    (q + 1) (2 + 1) hWin.1 hL hΔ
    (prngE_to_cpaE_mk htLo)
    (prngE_to_cpaE_mk (PNoOp (.var .zero) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))
    (prngE_to_cpaE_mk (PNoOp (esG (.fst (.var (.succ .zero)))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))))
  have hPre : PSOK Pfin2 (PE (.and (.not (esAbort (.fst (.var (.succ .zero))))) (cGsWin (esG (.fst (.var (.succ .zero))))))) (fun _ _ => True) 0 :=
    PNoOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
  exact prng_le (prng_ret (prng_leE (prng_and hPre hAuth) (by omega : 0 + 0 ≤ 0))) (by omega)

end PbaAuthCore

/-- Active `Fig8SimPkg` for `(fig8RedsInst … qep' q).redPRNGAuth tL t` (`qep' ≤ q + 5`,
`tL ∈ admissibleLastLeakGuesses 3 (qep' + 1)`, `t ∈ Finset.Ico (healEpoch tL) (qep' + 2)`,
`Bmax = prngBmax q`). -/
noncomputable def active_redPRNGAuth_fig8SimPkg {ℓ w n qep q qep' t : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {tL : Option ℕ} (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) :
    Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redPRNGAuth tL t) := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hfin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll _ _ :=
    prngCertAns_gsuppFiniteAll (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hLawfulPt
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
  let qc := prngQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0
  let R : PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q) :=
    redPRNGAuthBucketHybridProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL t
  let M := prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)
  let R₀ := compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
  have hB := fits_prngBmax_head hWin hW
  have hB_eq := prngBmax_eq q
  have hq_le_B : q ≤ prngBmax q := q_le_prngBmax q
  have hmfj : maxForwardJumps = 25000 := rfl
  have htL_lt := opt_tL_le_of_admissible (by decide) htL
  have htL_le : ∀ l, tL = some l → l ≤ qep' + 2 := fun l hl => by have := htL_lt l hl; omega
  have htH_le : healEpoch tL ≤ qep' + 1 + 3 := healEpoch_le_of_admissible htL
  have ht_lt : t < qep' + 2 := (Finset.mem_Ico.mp ht).2
  have hqep1Fit : Fits w (qep' + 1) := lt_of_le_of_lt (by omega) hB
  have ht0Fit : Fits w t := lt_of_le_of_lt (by omega) hB
  have htHFit : Fits w (healEpoch tL) := lt_of_le_of_lt (by omega) hB
  have htLFit : ∀ l, tL = some l → Fits w l := fun l hl =>
    lt_of_le_of_lt (by have := htL_lt l hl; omega) hB
  have htL3Fit : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 3) := fun l hl =>
    ⟨htLFit l hl, lt_of_le_of_lt (by have := htL_lt l hl; omega) hB⟩
  have htLΔFit : ∀ l, tL = some l → Fits w (l + (2 + 1)) := fun l hl => (htL3Fit l hl).2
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
    (redPRNGAuthReach ℓ w qep' q idOf)
    (fig8QinOf_valFitsW hWin hℓ hW)
    (fun _ _ _ hR => hR.2.2) ?_ ?_ ?_
  · rw [prngSiteD_eq, liftReC_eq_kitLiftC]
    have hInitFull := sessOK_withValFitsW (ckaCompilePureAuxRed_init_sessOK (W := PrngG Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := hw0) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pin := fun _ => True)
      (Qc := fun y => EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
        pbaHsOK 0 maxForwardJumps qep' 0 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2.1.1)
      (Qout := fun y => EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
        pbaHsOK 0 maxForwardJumps qep' 0 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2.1.1.1 ∧
        y.2.2 = (idOf .A, idOf .B))
      (by rw [← liftReE_eq_kitLiftE]; exact fig8SplitIn_sessOK_prngQC hWin hLawfulPt C K Dh encPt encT decT idOf lam)
      (redPRNGAuth_coreInit_sessOK hWin hW hLawfulPt hPt C K idOf Dh encPt encT decT lam ht0Fit htHFit)
      (fun _ hs => ⟨hs, rfl⟩))
    exact hInitFull.conseq (fun _ h => h)
      (fun _ v _ ⟨⟨hes, haux⟩, hvf⟩ => by
        dsimp only [redPRNGAuthReach]
        rw [Nat.sub_self]
        exact ⟨hes, haux, hvf.2⟩)
      prngAuthInit_le_fig8XI
  · intro m hm tq htq
    rw [prngSiteD_eq, liftReC_eq_kitLiftC]
    have hAd := sessOK_withValFitsW (ckaCompilePureAuxRed_handle_sessOK (W := PrngG Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := hw0) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun st => EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
        pbaHsOK 0 maxForwardJumps qep' (q - (m + 1)) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) st.1.1)
      (q := (fig8SmCodec ℓ Pt).qenc tq)
      (Qc := fun _ y =>
        EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost pbaHsOK
          0 maxForwardJumps qep' (q - m) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2.1.1 ∧
        prngHandleOutOK q n y.1 ∧
        ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) y.1)
      (Qout := fun v =>
        EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost pbaHsOK
          0 maxForwardJumps qep' (q - m) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) v.2.1.1.1 ∧
        v.2.2 = (idOf .A, idOf .B) ∧
        Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
      (redPRNGAuth_coreHandle_sessOK hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam
        hqep' hqep1Fit htL_le htLFit htL3Fit htLΔFit ht0Fit htHFit hm tq htq)
      (fun _ r _ _ ⟨hes', hOut, hValR⟩ =>
        let ⟨hmR, hobR⟩ := prng_adaptR_match_and_outBound hWin.2 hPt tq r hOut hValR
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
      (redPRNGAuth_coreFin_sessOK hWin hLawfulPt C K idOf Dh encPt encT decT lam
        hL hΔ htLFit htLΔFit)).conseq
      (fun ρ hR => ⟨trivial, hR.2.1⟩) (fun _ _ _ _ => trivial) le_rfl

/-- **Leaf #45 (`redPRNGAuth`) clamped `Fig8SimPkg`** matching `Fig8SimResidualInst.Fig8SimPkgs.redPRNGAuth`
verbatim at `Bmax = prngBmax q` (`= (q + 1) * (maxForwardJumps + 1)`). -/
noncomputable def clamped_redPRNGAuth_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGAuth tL t) := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hfin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll _ _ :=
    prngCertAns_gsuppFiniteAll (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hLawfulPt
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
  let qc := prngQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0
  exact clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun F => Nonempty (Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n q
      (prngCertAns C K Dh encPt encT decT lam) qc (fig8QinOf Pt ℓ w n) q
      (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF (F.redPRNGAuth tL t)))
    (fun hlo => ⟨active_redPRNGAuth_fig8SimPkg hWin hℓ hW hLawfulPt hPt
      C K (idsOf idA idB) Dh encPt encT decT lam (by omega) htL ht⟩)
    (fun _ => by
      dsimp only [clampFig8CostedReds]
      exact ⟨Fig8SimPkg.ite
        (tL ∈ admissibleLastLeakGuesses (2 + 1) (q + 4 + 1 + 1) ∧
          t ∈ Finset.Ico (healEpoch tL) (q + 4 + 1 + 2))
        (fun hc => active_redPRNGAuth_fig8SimPkg hWin hℓ hW hLawfulPt hPt
          C K (idsOf idA idB) Dh encPt encT decT lam (by omega) hc.1 hc.2)
        (fun _ => (dummyFig8SmRed_fig8SimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt) n q hfin qc (fig8QinOf Pt ℓ w n)
          (fig8QinOf_valFitsW hWin hℓ hW) q).mono_bounds
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))⟩)
    |>.some


/-! ## §4. Concrete Regime A (`w = 64`) & Regime B (`w = 192`, NO `n ≤ ramWireMax`) Witnesses
(`B0 = Bmax = prngBmax q = (q + 1) * (maxForwardJumps + 1)`, Req 3 & Req 4 / SAUD-9) -/

end PrngSimPackages

end Computational.Proofs.WordRAM.Session.Fig8SimPrngInst
