/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import fig8RedsInst appears in exported theorems
public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import clampFig8CostedReds and dummyFig8SmRed appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8WFitBase  -- proof-setup: allow-public-import fig8QIn and AllWFPaths appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8WFitPrivFS  -- proof-setup: allow-public-import re-exports Group C FSPriv DslRedWFit theorems
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sharedWF_f8, sharedWF_fs, sessionClassesAbs, and Fig8Slice types appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import DslRedWFit and compileFig8Adv_congrW_at appear in exported theorems
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.RedCKA
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.BucketCKAEval
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthEvalHooks
import Computational.Proofs.SessionCostedFig8.BucketFSAuthEvalHooksB
import Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval
import Computational.Proofs.SessionCostedFig8.QuerySubsumes
import Computational.Proofs.SessionCostedFig8.RedCKAPrivUBridge
import Computational.Proofs.SessionCostedFig8.RedFSUniEval
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# Semantic `DslRedWFit` and `Fig8CongrW` Proofs for All 10 Figure 8 Reductions

Proves `OuterDFCongrW.DslRedWFit` at the fixed `Fig8G` input query predicate `fig8QIn` across all
10 Figure 8 reductions of `(v1SessionRedsHaltedClamped ... 0 qep q).fig8`, together with both
pure-DSL (`dslMaps`) and compiled (`compileFig8Reds.toMaps`) `Fig8CongrW`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec LawfulBitCodec AllGameQueriesFit RAMWidthOK RAMWordWindow
  OracleRangeCodec Fits natToBits)
open CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open CryptoGames.CKA (DHFun CKASort CKAOp CKASamp ckaSig ckaOps ckaSchemeOps ckaIface
  ckaHdrTy ckaHdrCtTy ckaPsTy ckaPsDec ckaRrTy ckaSMQ ckaSMR ckaSMCodec)
open CryptoGames.PRFPRNG (FSHdrTag fsHdrRrEnc prngIface prngSMCodec fsaeadHeaderAdIface)
open CryptoGames.FSAEAD (fromAEADPRG skipKeys)
open CryptoGames.SM (isSomeE letE_eval pair_eval ite_eval not_eval some_eval orE pGet pSet
  maxN leN boolEq otherE sendsInE posSender posEpoch posIdx posEq maxAccGet maxAccSet)
open CryptoGames.SM.Engine (RSReach vpTy vpTblTy vpId vpRoot vpVS vpVR vpΓ vpTcur vpTcurNat
  vpMk vpSetVS vpSetVR vpSetΓ cRecPos cRecMsg cRecCt cGsTy cGsSt cGsB cGsWin cGsEpoch cGsIdx
  cGsTL cGsTrans cGsChall cGsComp cGsMaxAcc cGsLeaks cGsCorrs cGsMk cGsSetWin cGsSetStP
  cGsInitE esTy esG esH esAbort esMk esSetG esSetH esSetAbort mkPartiesE realPartyE
  HooksC ConfigEC Policy modeCfgEC vSendStep1C vSendC vRecvStep1C vRecvC commitEC
  transmitEC challEC deliverEC injectEC corrEC implEC cEpMgmtE cRecordE cInTransitE
  cDeleteE cAcceptE cChallContainsE cMustBeCorrectE cTrivialE cCorrAllowedE cAfterCorrE
  leakDoomE corrDoomE optNatLit eval_bind eval_ret eval_ite eval_caseOpt eval_bind_ret
  tset_eval_eq_update)
open CryptoGames.SM.Construction (Mode ckaHsTy ckaVpTy ckaEsTy ckaUHsTy ckaUEsTy ckaBucketEsTy
  ckaStartSendC ckaStartRecvC ckaStartRecvAnsE ckaFsSendC ckaFsRecvC ckaCommitC ckaRevealC
  hooksCKAC ckaStartSendUC ckaStartRecvUAnsE hooksCKAUC ckaStartRecvBucketAnsE hooksCKABucketC
  bucketAuthCfgEC initCKAEStateC redCKAPrivProg redCKAPrivUProg redCKAAuthBucketProg
  prngHsTy prngVpTy prngEsTy prngStartSendC prngStartRecvC prngFsSendC prngFsRecvC
  prngCommitC prngRevealC hooksPRNGC abortedPartiesE initPRNGEStateC redPRNGPrivProg
  fsHsTy fsVpTy fsEsTy fsHsCache fsHsTable fsHsSessions fsHsTrans fsHsCount fsHsSCorr
  fsHsExt fsHsMk fsHsSetCache fsHsSetTable fsHsSetSessions fsHsSetTrans fsHsSetCountTrans
  fsHsSetSCorr fsHsSetExt fsHsEmptyE lookupFC extOfE rootFSC fsStartSendC fsStartRecvC
  fsFsSendC fsFsRecvC fsCommitC rangeListC unliftEntryE unliftVRE fsRevealC hooksFSC
  initFSEStateC implUniEC redFSPrivUniProg redFSPrivUniCoinProg fsClamp
  fsaeadMultiHeaderAdIface)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (
  prngBucketAuthStartSendC prngBucketAuthStartRecvC prngBucketAuthMainStartRecvC
  prngBucketAuthFsSendC prngBucketAuthFsRecvC prngBucketAuthCommitC prngBucketAuthRevealC
  prngBucketAuthForgedHdrRevealC hooksPRNGBucketAuthC hooksPRNGBucketAuthMainC
  hooksPRNGBucketAuthForgedHdrC initPRNGBucketAuthEStateC redPRNGAuthBucketHybridProg
  fsMultiBucketHsTy fsMultiBucketVpTy fsMultiBucketRedEsTy mbHsCache mbHsTableTbl
  mbHsSessionsTbl mbHsBook mbHsLfWin mbHsMk mbHsSetCache mbHsSetTableAt mbHsSetSessionsAt
  mbHsSetBookAt mbHsGetBookAt mbHsSetLfWin mbHsEmptyE lookupMultiBucketFC
  regSessMultiBucketE regSessOptMultiBucketE rootFSMultiBucketAuthC
  fsMultiBucketAuthStartSendC fsMultiBucketAuthStartRecvC fsMultiBucketAuthFsSendC
  fsMultiBucketAuthFsRecvC fsMultiBucketAuthCommitC rangeListBucketC
  anyExtMultiBucketVRE unliftMultiBucketEntryE unliftMultiBucketVRE
  fsMultiBucketAuthRevealC hooksFSMultiBucketAuthC initFSMultiBucketAuthEStateC
  redFSAuthMultiBucketProg)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadAtomic aeadAtomicEnc fsAtomic)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow
  ckaPureAuxBundle_query_eval prngPureAuxBundle_query_eval)
open Computational.Proofs.SessionCostedFig8.BundlesEval (fsAtomicB_receive_rsReach)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (substQueryComp
  substQueryRed substQueryComp_eval hybSessStTy saltSlotStAtomTy slotSessStTy routerStTy
  initRouterStExpr ensureSessInit initRealSessComp initSlotSessComp mapRrWithPubExpr
  runLazyPubSess toFsTag routerQueryMacro fsaeadMultiAtomicIface fsMultiPureAuxBundle
  compileFsMultiAtomic realTrStep realChStep realCsStep realCrStep realDlStep realIjStep
  slotTrStep slotChStep slotCsStep slotCrStep slotDlStep slotIjStep slotOtccaImpl
  liftSlotHybStep)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval (dslRouterImpl)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey SignalMessageProtoCodec
  SignalMessage SignalHeader maxForwardJumps macLength signalWireCodec ProtoSignalMessage)
open CryptoGames.LibsignalSM (Fig8Adv lBlank)
open CryptoGames.Ratchet.LibsignalInst (Salt32 LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lPubOf lChainPRG)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.SM (RecvResult admissibleLastLeakGuesses deliverQuery injectQuery
  challSimProg privRedBProg simInitC_eval MirrorBoundInv mirrorEnc mirrorDec mirrorDec_mirrorEnc
  mirrorEnc_mirrorDec mirrorBoundInv_record mirrorBoundInv_accept_take mirrorBoundInv_afterCorr
  handlerImpl_simHandleC_tr handlerImpl_simHandleC_ch_none handlerImpl_simHandleC_ch_some
  handlerImpl_simHandleC_dl_trunc handlerImpl_simHandleC_ij_trunc handlerImpl_simHandleC_cr)
open CryptoGames.SM.Construction (Header PartyState healEpoch)
open CryptoVerification.LibsignalProtoCodec (WireType emptyProtoSignalMessage
  protoSignalCodec decodeVarintAux decodeVarint decodeKey skipBytes skipScalar skipField skipGroup
  mergeBytes mergeUint32 mergeField decodeLoop recursionLimit)
open CryptoVerification.LibsignalSession (Fig8CostedReds fig8CostedBounds LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem Bytes)
open CryptoVerification.E2E (SessionCostedReductions sessionCostedReductionsBounded
  ratchetCostBudgetN v1SessionRedsHaltedClamped v1SessionRedsHaltedRaw_eq
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (SessPrimArgs CkaG PrngG FsG Fig8G gameOf runAdv
  sessionRAMTimeMax sessionWireMin fsQ)
open ReductionDsl (Sig Ty Var Expr Comp Env Ops Iface GameCodec CostedReduction handlerImpl
  atomicSig atomicFig8Ops ckaStT ckaStV fig8HdrT fig8CtT fig8CtV fig8StT fig8StV
  lpubT lpubV lpubOfV wireSaltCtT wireSaltCtV slotAdT lctT lctV lctOfV
  fsSendStT fsSendStV fsSendStOfV fsRecvStT fsRecvStV fsRecvStOfV
  fsRrT fsRrEnc fsRrDec smRrT smRrEnc PlainT FSAEADTag SMTag ckaTargetIface prngTargetIface
  fsaeadHeaderIface fig8SmIface fig8SmCodec fsaeadPubCodec)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb fsAtomicB boolToParty_partyToBool
  lpubOfV_lpubV fig8CtOfV_fig8CtV)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy toVal mapEnvAux guardRed guardRed_pos)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle PureAuxAdapters
  callAdaptR_eval compilePureAuxExpr compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.QuerySubsumes (QuerySubsumes)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8RedsInst compileSmAtomic
  compileCkaAtomic compilePrngAtomic compileFsAtomic smPureAuxBundle ckaPureAuxBundle
  prngPureAuxBundle fsPureAuxBundle smToFig8Adapters ckaToFig8Adapters fSortSM toDenSM
  fSortCKA toDenCKA fig8SplitIn_eval smOpMacro_eval ckaOpMacro_eval fig8AdaptQ_eval_sm
  fig8AdaptR_eval_sm fig8AdaptQ_eval_cka fig8AdaptR_eval_cka smPureAuxBundle_samp_eval
  smPureAuxBundle_query_eval fsPureAuxBundle_samp_querySubsumes
  fsPureAuxBundle_query_eval querySubsumes_liftP_of_support_subset)
open Computational.Proofs.SessionCostedFig8.BundlesEval (compileSmAtomic_eval)
open Computational.Proofs.SessionCostedHalt (qepClamp clampFig8CostedReds clampSessionCostedReductions
  clampSessionCostedReductionFamily dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_unit_len encode_bool_len
  encode_bitvec_len encode_party_len encode_option_none_len encode_option_some_len
  encode_option_len_le encode_prod_len encode_sum_inl_len encode_sum_inr_len
  encode_list_len_eq encode_list_len_le encode_bv8_list_len encode_plain_len encode_salt32_len)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (encode_nat_length_eq
  encode_nat_length_mono)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp fig8ToSessOps
  Fig8RedParams compileFig8Reds)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (fig8QOutBounds_of_bounded)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (Fig8UnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij ckaWireBij prngWireBij
  fsaeadHeaderWireBij fig8OfQ fig8ToQ fig8AnsBack fig8AnsFwd fsHdrOfQ fsHdrToQ fsHdrAnsBack
  fsHdrAnsFwd ckaTarget_fwdU prngTarget_fwdU fsaeadHeader_fwdU fig8Sm_fwdU)
open Computational.Proofs.WordRAM.Session.LinkInst (natFitClasses sessionClasses pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessSendMaxF8 sessQueryMaxF8 sessQueryMaxFs
  sessQueryMaxSlot sessQueryMaxSlot_fits_headroom sessQueryMaxSlot_fits_headroom48
  fig8QueryFit fig8QueryFit_imp_allGameQueriesFit fig8EqualPubChall queryFitClasses
  sessionClassesAbs fsAnsCap fig8AnsCap NatLeavesLt sharedWF_fs sharedWF_f8 sharedWF_f8_dflt)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes WFits AdvEq AdvEqW advEqW_true_iff
  ImplWFit Fig8CongrW)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit dsl_congrW
  compileFig8Adv_congrW_at allGameQueries_and allGameQueries_mono)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)

open Computational.Proofs.WordRAM.Session.Fig8WFitBase (fig8QIn allGameQueriesFit_eq_allGameQueries sessionClassesAbs_f8_allGameQueries sessionClassesAbs_f8_isQueryBoundP two_pow_60_lt_of_ramWordWindow fig8AnsCap_cr_lt_two_pow fig8AnsCap_lt_two_pow natToBits_length_le encode_nat_len_le_124_of_lt_two_pow_60 lPubOf_protoSignalCodec_encode_le fig8QIn_dl_bounds fig8QIn_ij_bounds fig8QIn_tr_msg_len fig8QIn_ch_msg_len encode_lBlank_len elem_encode_le_list_encode skippedKeys_len_le_encode mk_hcr sharedWF_f8_of_len_and_nats sharedWF_f8_default fig8Range_eqRec_eq fig8AnsBack_tr_eq fig8AnsBack_ch_eq fig8AnsBack_dl_eq sharedWF_f8_ch_of_tr sharedWF_f8_ch_of_ch sharedWF_f8_dl_erase_msg AllWFPaths dslRedWFit_guardRed_pos dslRedWFit_dummyFig8SmRed dslRedWFit_compilePureAuxRed fig8RedsInst_privRedB_dslRedWFit)

open Computational.Proofs.WordRAM.Session.Fig8WFitPrivFS (sharedWF_f8_tr_some vrSkippedSum sharedWF_f8_cr_of_skSum encode_hdr_ct_short_le short_ct_le_fig8AnsCap_tr short_ct_le_fig8AnsCap_ch fsAtomicB_receive_wfit liftP_congr fig8CkaSig allWFPaths_ret allWFPaths_ite allWFPaths_caseOpt allWFPaths_handlerImpl_inr opt_none_ne_some opt_some_ne_none opt_some_none_ne_some_some pGet_eval_ite esMk_eval_fst le_qk_lt_two_pow_60 eval_caseSum_gb fig8RedsInst_redCKAPriv_dslRedWFit fig8RedsInst_redCKAPrivU_dslRedWFit fig8RedsInst_redPRNGPriv_dslRedWFit fig8RedsInst_redCKAAuth_dslRedWFit fig8RedsInst_redPRNGAuth_dslRedWFit AllWFPathsQ AllWFPathsG AllWFPathsG.toQ allWFPathsQ_ret allWFPathsQ_bind_00 allWFPathsQ_bind_02 allWFPathsQ_bind_20 allWFPathsQ_bind_10 allWFPathsQ_bind_11 allWFPathsQ_ite allWFPathsQ_caseOpt allWFPathsQ_caseSum allWFPathsQ_handlerImpl_inr allWFPathsG_ret allWFPathsG_bind_20 liftP_eq_liftM_of_fwdU allWFPathsQ_noQuery_true foldr_update_none_or_apply sum_map_le_sum_map sharedWF_fs_cs_some sharedWF_fs_cr_some fsRange_eqRec_eq sharedWF_fs_tr_some sharedWF_fs_ch_some sharedWF_fs_dl_accepted sharedWF_fs_ij_accepted encode_hdr_fsCt_le_fig8AnsCap encode_accepted_fsMsg_le_fig8AnsCap skipKeys_index_bound fsAtomicB_receive_ext_wfit allWFPathsQ_sample_true fig8GenVpTy GenVpWFit GenGsWFit genGsWFit_pGet_st gen_cAfterCorrE_wfit gen_cEpMgmtE_step gen_cRecordE_wfit GenHooksCWFit gen_vSendC_wfit gen_deliverEC_wfit gen_injectEC_wfit gen_bucketAuth_tr_wfit gen_bucketAuth_tr_record_wfit gen_bucketAuth_cr_wfit fsAtomicB_send_step fsAtomicB_initSender_lastIndex fsAtomicB_initReceiver_skippedKeys fsAtomicB_initReceiver_rsReach eq_of_ite_some_none ite_eq_function_update_inst fig8RedsInst_redFSPriv_dslRedWFit fig8RedsInst_redFSPrivCoin_dslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter (RouterStInv RouterRawAns routerQueryMacro_eval_same routerQueryMacro_step_raw)

namespace Computational.Proofs.WordRAM.Session.Fig8WFitProofs
/-! ### 5.3 Multi-Session Router (`compileFsMultiAtomic`) and `redFSAuth` `DslRedWFit` -/

section MultiSessionFSAuth

open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (
  hybSessStTy saltSlotStAtomTy slotSessStTy routerStTy initRouterStExpr initHybSessStExpr
  emptySaltSlotAtomExpr ensureSessInit initRealSessComp initSlotSessComp mapRrWithPubExpr
  runLazyPubSess toFsTag routerQueryMacro fsaeadMultiAtomicIface fsMultiSampMacro
  fsMultiPureAuxBundle compileFsMultiAtomic liftFsExpr liftFsExpr_eval liftFsCoinComp
  liftFsCoinComp_queries liftFsSlotComp liftNoQuerySlotComp liftNoQuerySlotComp_queries
  slotOtccaImpl liftSlotHybStep realTrStep realChStep realCsStep realCrStep realDlStep realIjStep
  slotTrStep slotChStep slotCsStep slotCrStep slotDlStep slotIjStep substQueryComp
  substQueryComp_eval substQueryComp_queries_le substExpr substExpr_eval evalEnvMap liftEnv1
  liftEnvFst envId1 envFst2 envSwapFst2 exprWk1 callBinaryComp renEmpty renId1 renId2 renSwap2
  renUnit2 liftBaseSamp liftBaseSamp_queries stateT_run_lift)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval (dslRouterImpl)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (
  hybBaseTy hybOpMacro prgZeroMacroBundle multiMacroBundle slotSwMacroBundle swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (
  compWkTop1 compWkTop1_eval mapPureCtx mapPureVar compilePureExpr compilePureComp)
open Computational.Proofs.ReductionDsl.FsAtomicOps (
  clampedProtoSignalCodec aeadKEncExpr aeadREncExpr signalEncodeSerOnlyExpr sampleIdealComp
  lPubOfExpr lPubOfExpr_eval exprWkTop1 exprWkTop1_eval)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (
  hooksFSMultiBucketAuthC initFSMultiBucketAuthEStateC
  redFSAuthMultiBucketProg fsMultiBucketAuthRevealC fsMultiBucketAuthStartSendC
  fsMultiBucketAuthStartRecvC fsMultiBucketAuthFsSendC fsMultiBucketAuthFsRecvC
  fsMultiBucketAuthCommitC rootFSMultiBucketAuthC lookupMultiBucketFC rangeListBucketC
  unliftMultiBucketVRE unliftMultiBucketEntryE)

/-- Multi-session FS-AEAD challenger well-formedness predicate produced by `dslRouterImpl`
from single-session `sharedWF_fs Pt ℓ w n q` (at session `j`) and local hybrid/slot simulation
(at sessions `s ≠ j`, after `< 2 * q` total router queries). -/
@[expose] def wfMultiFs (Pt : Type) [BitCodec Pt] (ℓ n : ℕ) :
    ∀ t : (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Domain,
      (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Range t → Prop
  | ⟨_, .inl (.inl (.inl (.inl (.inl _))))⟩, y =>
      ∀ ct, y = some ct →
        ct.1 < 2 ^ 60 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25
  | ⟨_, .inl (.inl (.inl (.inl (.inr _))))⟩, y =>
      ∀ ct, y = some ct →
        ct.1 < 2 ^ 60 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25
  | ⟨_, .inl (.inl (.inl (.inr ())))⟩, y =>
      ∀ ss, y = some ss → ss.lastIndex < 2 ^ 60
  | ⟨_, .inl (.inl (.inr ()))⟩, _ => True
  | ⟨_, .inl (.inr (_, c))⟩, y =>
      ∀ msgIdx mo', y = some (ReceiveResult.accepted msgIdx mo') →
        (c.1 < 2 ^ 60 → msgIdx < 2 ^ 60) ∧
        (9 * c.2.1.1.length ≤ sessQueryMaxF8 ℓ n →
          ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
  | ⟨_, .inr (_, c)⟩, y =>
      ∀ msgIdx mo', y = some (ReceiveResult.accepted msgIdx mo') →
        (c.1 < 2 ^ 60 → msgIdx < 2 ^ 60) ∧
        (9 * c.2.1.1.length ≤ sessQueryMaxF8 ℓ n →
          ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)

private theorem sharedWF_fs_to_wfMultiFs {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} (sIdx : ℕ) (qy : (FsG Pt ℓ).Domain) (y : (FsG Pt ℓ).Range qy)
    (hy : sharedWF_fs Pt ℓ w n q qy y) :
    wfMultiFs Pt ℓ n ⟨sIdx, qy⟩ y := by
  rcases qy with (((((⟨hdr, pm⟩ | ⟨hdr, pm0, pm1⟩) | ⟨⟩) | ⟨⟩) | ⟨hdr, c⟩) | ⟨hdr, c⟩)
  · intro ct hct; subst hct
    obtain ⟨h58, hlen⟩ := sharedWF_fs_tr_some hy
    exact ⟨by omega, hlen⟩
  · intro ct hct; subst hct
    obtain ⟨h58, hlen⟩ := sharedWF_fs_ch_some hy
    exact ⟨by omega, hlen⟩
  · intro ss hss; subst hss
    have h58 := sharedWF_fs_cs_some hy
    omega
  · trivial
  · intro msgIdx mo' hacc; subst hacc
    obtain ⟨h58, hpm⟩ := sharedWF_fs_dl_accepted hy
    exact ⟨fun _ => by omega, fun _ => hpm⟩
  · intro msgIdx mo' hacc; subst hacc
    obtain ⟨h58, hpm⟩ := sharedWF_fs_ij_accepted hy
    exact ⟨fun _ => by omega, fun _ => hpm⟩

private theorem encode_some_lct_short_le {ℓ : ℕ} {idx : ℕ} {wsc : LibsignalCiphertextWithSalt32}
    (hidx60 : idx < 2 ^ 60) (hser : wsc.1.1.length ≤ 2 * ℓ + 768) :
    (BitCodec.encode (some (idx, wsc))).length ≤ 48 * ℓ + 2 ^ 25 := by
  have hidx_len := encode_nat_len_le_124_of_lt_two_pow_60 hidx60
  simp only [encode_option_some_len, encode_prod_len, encode_bv8_list_len,
    encode_bitvec_len, encode_salt32_len]
  omega


private theorem comp_queries_zero_weights {S' : Sig} {O' : Ops S'} {ι : Type} {T : OracleSpec ι}
    {I' : Iface S' T} {Γ' : List (Ty S')} {τ : Ty S'} (c : Comp O' I' Γ' τ) :
    c.queries (fun _ => 0) (fun _ => 0) = 0 := by
  induction c <;> simp [Comp.queries, *]


/-! #### Zero-Query Support Lifting & `dslRouterImpl` Step via `Fig8WFitRouter` -/

private theorem allWFPathsQ_noQuery_support {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)}
    (hIU : ∀ n, I'.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (Fin (n + 1))))
    (WF_W : ∀ t : W.Domain, W.Range t → Prop)
    {Γ' : List (Ty S')} {τ : Ty S'} (c : Comp O' I' Γ' τ)
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) (ρ : Env Γ') :
    AllWFPathsQ WF_W 0 (fun y => y ∈ support (c.eval ρ)) (c.eval ρ) :=
  (allWFPathsQ_noQuery_true hIU WF_W c hq ρ).support_of_zero

private theorem slotOtccaImpl_queries_zero {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (nf : Bool) (qSim : ℕ) (g : ReductionDsl.OTCCATag) :
    (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim g).queries
      (fun _ => 1) (fun _ => 0) ≤ (fun _ => 0) g := by
  dsimp only [slotOtccaImpl]
  cases g <;>
    (dsimp only [Comp.queries];
     try erw [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.comp_renameM_queries];
     try erw [liftNoQuerySlotComp_queries])

private theorem liftSlotHybStep_queries_zero {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    {qTy rTy : Ty (ReductionDsl.atomicSig ℓ Pt)} (nf : Bool) (qSim : ℕ)
    (c : Comp (ReductionDsl.atomicFsOps ℓ Pt C encT) (ReductionDsl.slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt))) :
    (liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim c).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
  dsimp only [liftSlotHybStep, Comp.queries]
  rw [Nat.add_zero]
  exact Nat.eq_zero_of_le_zero
    ((substQueryComp_queries_le
      (I₁ := ReductionDsl.slotOtccaTargetIface ℓ Pt) (I₂ := ReductionDsl.fsaeadHeaderIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e)
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
      (fun _ => 0) (fun _ => 1)
      (fun s _ e => liftBaseSamp_queries s e _)
      (slotOtccaImpl_queries_zero C Dh encPt encT idOf lam nf qSim)
      envSwapFst2 (.snd (.var (.succ .zero))) (liftFsSlotComp c)).trans
      (le_of_eq (comp_queries_zero_weights _)))

private theorem runLazyPubSess_queries_zero {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt)
    {sTy : Ty (ReductionDsl.atomicSig ℓ Pt)}
    (mkInit : Comp (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ReductionDsl.fsaeadHeaderIface ℓ Pt) [] sTy)
    (trS : Comp (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ReductionDsl.fsaeadHeaderIface ℓ Pt)
      [.prod ReductionDsl.fig8PubAdT ReductionDsl.PlainT, sTy] (.prod (.opt ReductionDsl.lctT) sTy))
    (chS : Comp (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ReductionDsl.fsaeadHeaderIface ℓ Pt)
      [.prod ReductionDsl.fig8PubAdT (.prod ReductionDsl.PlainT ReductionDsl.PlainT), sTy] (.prod (.opt ReductionDsl.lctT) sTy))
    (csS : Comp (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ReductionDsl.fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt ReductionDsl.fsSendStT) sTy))
    (crS : Comp (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ReductionDsl.fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt (.prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT)) sTy))
    (dlS : Comp (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ReductionDsl.fsaeadHeaderIface ℓ Pt)
      [.prod ReductionDsl.fig8PubAdT ReductionDsl.lctT, sTy] (.prod (.opt (ReductionDsl.fsRrT ReductionDsl.PlainT)) sTy))
    (ijS : Comp (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ReductionDsl.fsaeadHeaderIface ℓ Pt)
      [.prod ReductionDsl.fig8PubAdT ReductionDsl.lctT, sTy] (.prod (.opt (ReductionDsl.fsRrT ReductionDsl.PlainT)) sTy))
    (hInit : mkInit.queries (fun _ => 1) (fun _ => 0) = 0)
    (hTr : trS.queries (fun _ => 1) (fun _ => 0) = 0)
    (hCh : chS.queries (fun _ => 1) (fun _ => 0) = 0)
    (hCs : csS.queries (fun _ => 1) (fun _ => 0) = 0)
    (hCr : crS.queries (fun _ => 1) (fun _ => 0) = 0)
    (hDl : dlS.queries (fun _ => 1) (fun _ => 0) = 0)
    (hIj : ijS.queries (fun _ => 1) (fun _ => 0) = 0)
    (g : ReductionDsl.FSAEADTag) :
    (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
  cases g <;>
    (dsimp only [runLazyPubSess, ensureSessInit, Comp.queries];
     repeat rw [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.comp_renameM_queries];
     simp [Comp.queries, hInit, hTr, hCh, hCs, hCr, hDl, hIj])

attribute [local irreducible] liftSlotHybStep liftFsCoinComp

private theorem routerQueryMacro_ne_allWFPathsQ
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n q m : ℕ}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qR sIdx : ℕ) (hNe : sIdx ≠ j)
    (g : FSHdrTag)
    (payload : ((ReductionDsl.fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote)
    {rSt : (routerStTy ℓ Pt).denote} (hr : RouterStInv ℓ Pt m rSt) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 1
      (fun y => RouterStInv ℓ Pt (m + 1) y.2 ∧ RouterRawAns ℓ Pt m (toFsTag g) payload y.1)
      ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons (sIdx, payload) (.cons rSt .nil))) := by
  let N := Computational.Proofs.E2E.SessionAuthBridge.authHopCutoff maxForwardJumps qR la
  let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0
  let mSlotR := if stage then N else 0
  have hRealStepQ : ∀ g0,
      (runLazyPubSess ℓ Pt C Dh encPt encT lam
        (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
        (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
        (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
        (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la)
        (realCrStep ℓ Pt C Dh encPt encT lam)
        (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la)
        (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la) g0).queries
        (fun _ => 1) (fun _ => 0) = 0 := fun g0 =>
    runLazyPubSess_queries_zero C Dh encPt encT lam _ _ _ _ _ _ _
      (by simp [initRealSessComp, Comp.queries])
      (by unfold realTrStep; exact liftFsCoinComp_queries _ _)
      (by unfold realChStep; exact liftFsCoinComp_queries _ _)
      (by unfold realCsStep; exact liftFsCoinComp_queries _ _)
      (by simp [realCrStep, Comp.queries])
      (by unfold realDlStep; exact liftFsCoinComp_queries _ _)
      (by unfold realIjStep; exact liftFsCoinComp_queries _ _) g0
  have hSlotStepQ : ∀ g0,
      (runLazyPubSess ℓ Pt C Dh encPt encT lam
        (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
        (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
        (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
        (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la)
        (slotCrStep ℓ Pt C Dh encPt encT lam)
        (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
        (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) g0).queries
        (fun _ => 1) (fun _ => 0) = 0 := fun g0 =>
    runLazyPubSess_queries_zero C Dh encPt encT lam _ _ _ _ _ _ _
      (by simp [initSlotSessComp, Comp.queries])
      (by unfold slotTrStep; exact liftSlotHybStep_queries_zero C Dh encPt encT idOf lam stage qSim _)
      (by unfold slotChStep; exact liftSlotHybStep_queries_zero C Dh encPt encT idOf lam stage qSim _)
      (by
        unfold slotCsStep
        simp only [Comp.queries]
        erw [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.comp_renameM_queries]
        unfold realCsStep
        simpa using liftFsCoinComp_queries _ _)
      (by simp [slotCrStep, Comp.queries])
      (by unfold slotDlStep; exact liftSlotHybStep_queries_zero C Dh encPt encT idOf lam stage qSim _)
      (by unfold slotIjStep; exact liftSlotHybStep_queries_zero C Dh encPt encT idOf lam stage qSim _) g0
  have hne : decide (sIdx = j) = false := decide_eq_false hNe
  let realStep := runLazyPubSess ℓ Pt C Dh encPt encT lam
    (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
    (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
    (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
    (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la)
    (realCrStep ℓ Pt C Dh encPt encT lam)
    (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la)
    (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la)
    (toFsTag g)
  let slotStep := runLazyPubSess ℓ Pt C Dh encPt encT lam
    (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
    (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
    (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
    (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la)
    (slotCrStep ℓ Pt C Dh encPt encT lam)
    (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
    (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
    (toFsTag g)
  let runRealBranch : Comp (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (ReductionDsl.fsaeadHeaderIface ℓ Pt)
      [.prod .nat ((ReductionDsl.fsaeadHeaderIface ℓ Pt).dom (toFsTag g)), routerStTy ℓ Pt]
      (.prod ((ReductionDsl.fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
    .bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.var .zero))))
      (.bind (.ret (.snd (.var (.succ .zero))))
        (.bind
          (realStep.renameM renId2)
          (.ret (.pair (.fst (.var .zero))
            (.pair
              (.tset (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
                (.fst (.var (.succ (.succ (.succ .zero)))))
                (.snd (.var .zero)))
              (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))
  let runSlotBranch : Comp (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (ReductionDsl.fsaeadHeaderIface ℓ Pt)
      [.prod .nat ((ReductionDsl.fsaeadHeaderIface ℓ Pt).dom (toFsTag g)), routerStTy ℓ Pt]
      (.prod ((ReductionDsl.fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
    .bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.var .zero))))
      (.bind (.ret (.snd (.var (.succ .zero))))
        (.bind
          (slotStep.renameM renId2)
          (.ret (.pair (.fst (.var .zero))
            (.pair
              (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
              (.tset (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
                (.fst (.var (.succ (.succ (.succ .zero)))))
                (.snd (.var .zero))))))))
  let elseBr : Comp (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (ReductionDsl.fsaeadHeaderIface ℓ Pt)
      [.prod .nat ((ReductionDsl.fsaeadHeaderIface ℓ Pt).dom (toFsTag g)), routerStTy ℓ Pt]
      (.prod ((ReductionDsl.fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
    .ite (.lt (.fst (.var .zero)) (.nat j))
      (if stage then runRealBranch else runSlotBranch)
      (if stage then runSlotBranch else runRealBranch)
  have hEvalEq :
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons (sIdx, payload) (.cons rSt .nil)) =
      elseBr.eval (.cons (sIdx, payload) (.cons rSt .nil)) := by
    dsimp only [routerQueryMacro, elseBr, runRealBranch, runSlotBranch, realStep, slotStep,
      N, qSim, jPosR, mSlotR]
    change (if decide (sIdx = j) = true then _ else _) = _
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hElseQ : elseBr.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [elseBr, runRealBranch, runSlotBranch, realStep, slotStep]
    cases stage <;>
      (simp only [↓reduceIte, Bool.false_eq_true, Comp.queries];
       repeat erw [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.comp_renameM_queries];
       simp only [hRealStepQ (toFsTag g), hSlotStepQ (toFsTag g), Nat.add_zero, max_self])
  have hSupp0 :
      AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 0
        (fun y => y ∈ support (elseBr.eval (.cons (sIdx, payload) (.cons rSt .nil))))
        (elseBr.eval (.cons (sIdx, payload) (.cons rSt .nil))) :=
    allWFPathsQ_noQuery_support (fsaeadHeader_fwdU ℓ Pt) (sharedWF_fs Pt ℓ w n q)
      elseBr hElseQ (.cons (sIdx, payload) (.cons rSt .nil))
  have hEqEval2 :
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons (sIdx, payload) (.cons rSt .nil)) =
      elseBr.eval (.cons (sIdx, payload) (.cons rSt .nil)) := hEvalEq
  rw [hEqEval2]
  refine hSupp0.mono (fun y hy => ?_) (Nat.zero_le 1)
  rw [← hEqEval2] at hy
  exact routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx m hNe g payload hr hy

private theorem dslRouterImpl_inr_wfit
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n q m : ℕ} (hm32 : m + 1 < 2 ^ 32)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qR : ℕ)
    (sIdx : ℕ) (qy : (FsG Pt ℓ).Domain)
    (rSt : (routerStTy ℓ Pt).denote) (hr : RouterStInv ℓ Pt m rSt) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 1
      (fun res => wfMultiFs Pt ℓ n ⟨sIdx, qy⟩ res.1 ∧ RouterStInv ℓ Pt (m + 1) res.2)
      ((dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inr ⟨sIdx, qy⟩)).run rSt) := by
  have hm60 : m + 1 < 2 ^ 60 := by
    have : (2 ^ 32 : ℕ) < 2 ^ 60 := by decide
    omega
  have hm_jumps60 : (m + 1) * (maxForwardJumps + 1) < 2 ^ 60 := by
    have h25k : maxForwardJumps + 1 < 2 ^ 28 := by unfold maxForwardJumps; decide
    have hmul := Nat.mul_lt_mul'' hm32 h25k
    omega
  by_cases hEq : sIdx = j
  · subst hEq
    rcases qy with (((((⟨hdr, pub, msg⟩ | ⟨hdr, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩) | u_cs) | u_cr) | ⟨hdr, c⟩) | ⟨hdr, c⟩)
    · dsimp only [dslRouterImpl, StateT.run_mk]
      erw [routerQueryMacro_eval_same C Dh encPt encT idOf lam stage la sIdx qR .tr
        (hdr, (ReductionDsl.lpubV pub, msg)) rSt]
      dsimp only [toFsTag, ReductionDsl.fsaeadHeaderIface]
      rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubOfV_lpubV]
      simp only [map_bind, bind_map_left, map_pure]
      refine allWFPathsQ_bind_10 (AllWFPathsQ.query_inr (W := FsG Pt ℓ) (sharedWF_fs Pt ℓ w n q) _) fun y hy =>
        AllWFPathsQ.pure ?_
      have hdec : Option.map (ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt)) (Option.map ReductionDsl.lctV y) = y := by
        cases y <;> simp [Computational.Proofs.ReductionDsl.FsAtomicMacros.lctOfV_lctV]
      dsimp only [Prod.map, id]
      rw [hdec]
      exact ⟨sharedWF_fs_to_wfMultiFs sIdx (.inl (.inl (.inl (.inl (.inl (hdr, pub, msg)))))) y hy,
        hr.mono (Nat.le_succ m)⟩
    · dsimp only [dslRouterImpl, StateT.run_mk]
      erw [routerQueryMacro_eval_same C Dh encPt encT idOf lam stage la sIdx qR .ch
        (hdr, ((ReductionDsl.lpubV pub0, m0), (ReductionDsl.lpubV pub1, m1))) rSt]
      dsimp only [toFsTag, ReductionDsl.fsaeadHeaderIface]
      rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubOfV_lpubV,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubOfV_lpubV]
      simp only [map_bind, bind_map_left, map_pure]
      refine allWFPathsQ_bind_10 (AllWFPathsQ.query_inr (W := FsG Pt ℓ) (sharedWF_fs Pt ℓ w n q) _) fun y hy =>
        AllWFPathsQ.pure ?_
      have hdec : Option.map (ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt)) (Option.map ReductionDsl.lctV y) = y := by
        cases y <;> simp [Computational.Proofs.ReductionDsl.FsAtomicMacros.lctOfV_lctV]
      dsimp only [Prod.map, id]
      rw [hdec]
      exact ⟨sharedWF_fs_to_wfMultiFs sIdx (.inl (.inl (.inl (.inl (.inr (hdr, (pub0, m0), (pub1, m1))))))) y hy,
        hr.mono (Nat.le_succ m)⟩
    · cases u_cs
      dsimp only [dslRouterImpl, StateT.run_mk]
      erw [routerQueryMacro_eval_same C Dh encPt encT idOf lam stage la sIdx qR .cs () rSt]
      dsimp only [toFsTag, ReductionDsl.fsaeadHeaderIface]
      simp only [map_bind, bind_map_left, map_pure]
      refine allWFPathsQ_bind_10 (AllWFPathsQ.query_inr (W := FsG Pt ℓ) (sharedWF_fs Pt ℓ w n q) _) fun y hy =>
        AllWFPathsQ.pure ?_
      have hdec : Option.map (ReductionDsl.fsSendStOfV (ℓ := ℓ) (Pt := Pt)) (Option.map ReductionDsl.fsSendStV y) = y := by
        cases y <;> simp [Computational.Proofs.ReductionDsl.FsAtomicMacros.fsSendStOfV_fsSendStV]
      dsimp only [Prod.map, id]
      rw [hdec]
      exact ⟨sharedWF_fs_to_wfMultiFs sIdx (.inl (.inl (.inl (.inr ())))) y hy,
        hr.mono (Nat.le_succ m)⟩
    · cases u_cr
      dsimp only [dslRouterImpl, StateT.run_mk]
      erw [routerQueryMacro_eval_same C Dh encPt encT idOf lam stage la sIdx qR .cr () rSt]
      dsimp only [toFsTag, ReductionDsl.fsaeadHeaderIface]
      simp only [map_bind, bind_map_left, map_pure]
      refine allWFPathsQ_bind_10 (AllWFPathsQ.query_inr (W := FsG Pt ℓ) (sharedWF_fs Pt ℓ w n q) _) fun y hy =>
        AllWFPathsQ.pure ?_
      have hdec : Option.map (Prod.map (ReductionDsl.fsSendStOfV (ℓ := ℓ) (Pt := Pt))
          (ReductionDsl.fsRecvStOfV (ℓ := ℓ) (Pt := Pt)))
          (Option.map (fun x => (ReductionDsl.fsSendStV x.1, ReductionDsl.fsRecvStV x.2)) y) = y := by
        rcases y with _ | ⟨_, _⟩ <;>
          simp [Prod.map,
            Computational.Proofs.ReductionDsl.FsAtomicMacros.fsSendStOfV_fsSendStV,
            Computational.Proofs.ReductionDsl.FsAtomicMacros.fsRecvStOfV_fsRecvStV]
      dsimp only [Prod.map, id]
      rw [hdec]
      exact ⟨sharedWF_fs_to_wfMultiFs sIdx (.inl (.inl (.inr ()))) y hy,
        hr.mono (Nat.le_succ m)⟩
    · dsimp only [dslRouterImpl, StateT.run_mk]
      erw [routerQueryMacro_eval_same C Dh encPt encT idOf lam stage la sIdx qR .dl
        (hdr, ReductionDsl.lctV c) rSt]
      dsimp only [toFsTag, ReductionDsl.fsaeadHeaderIface]
      rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lctOfV_lctV]
      simp only [map_bind, bind_map_left, map_pure]
      refine allWFPathsQ_bind_10 (AllWFPathsQ.query_inr (W := FsG Pt ℓ) (sharedWF_fs Pt ℓ w n q) _) fun y hy =>
        AllWFPathsQ.pure ?_
      have hdec : Option.map (ReductionDsl.fsRrDec (ℓ := ℓ) (Pt := Pt)
          (msgT := .prod ReductionDsl.lpubT ReductionDsl.PlainT)
          fun pm => (ReductionDsl.lpubOfV pm.1, pm.2))
          (Option.map (ReductionDsl.fsRrEnc (ℓ := ℓ) (Pt := Pt)
            (msgT := .prod ReductionDsl.lpubT ReductionDsl.PlainT)
            fun (pub, m0) => (ReductionDsl.lpubV pub, m0)) y) = y := by
        rcases y with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩) <;>
          simp [ReductionDsl.fsRrEnc, ReductionDsl.fsRrDec,
            Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubOfV_lpubV]
      dsimp only [Prod.map, id]
      rw [hdec]
      exact ⟨sharedWF_fs_to_wfMultiFs sIdx (.inl (.inr (hdr, c))) y hy,
        hr.mono (Nat.le_succ m)⟩
    · dsimp only [dslRouterImpl, StateT.run_mk]
      erw [routerQueryMacro_eval_same C Dh encPt encT idOf lam stage la sIdx qR .ij
        (hdr, ReductionDsl.lctV c) rSt]
      dsimp only [toFsTag, ReductionDsl.fsaeadHeaderIface]
      rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lctOfV_lctV]
      simp only [map_bind, bind_map_left, map_pure]
      refine allWFPathsQ_bind_10 (AllWFPathsQ.query_inr (W := FsG Pt ℓ) (sharedWF_fs Pt ℓ w n q) _) fun y hy =>
        AllWFPathsQ.pure ?_
      have hdec : Option.map (ReductionDsl.fsRrDec (ℓ := ℓ) (Pt := Pt)
          (msgT := .prod ReductionDsl.lpubT ReductionDsl.PlainT)
          fun pm => (ReductionDsl.lpubOfV pm.1, pm.2))
          (Option.map (ReductionDsl.fsRrEnc (ℓ := ℓ) (Pt := Pt)
            (msgT := .prod ReductionDsl.lpubT ReductionDsl.PlainT)
            fun (pub, m0) => (ReductionDsl.lpubV pub, m0)) y) = y := by
        rcases y with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩) <;>
          simp [ReductionDsl.fsRrEnc, ReductionDsl.fsRrDec,
            Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubOfV_lpubV]
      dsimp only [Prod.map, id]
      rw [hdec]
      exact ⟨sharedWF_fs_to_wfMultiFs sIdx (.inr (hdr, c)) y hy,
        hr.mono (Nat.le_succ m)⟩
  · rcases qy with (((((⟨hdr, pub, msg⟩ | ⟨hdr, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨hdr, c⟩) | ⟨hdr, c⟩)
    · dsimp only [dslRouterImpl, StateT.run_mk]
      refine
        (routerQueryMacro_ne_allWFPathsQ C Dh encPt encT idOf lam stage la j qR sIdx hEq .tr
          (hdr, (ReductionDsl.lpubV pub, msg)) hr).map
        fun ⟨ans, rSt'⟩ ⟨hr', hRaw⟩ => ⟨?_, hr'⟩
      dsimp only [wfMultiFs, Prod.map, id]
      intro ct hct
      rcases ans with _ | cv
      · exact (opt_none_ne_some hct).elim
      · injection hct with hct; subst hct
        obtain ⟨hidx, hser⟩ := hRaw cv rfl
        have hidx60 : (ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) cv).1 < 2 ^ 60 := lt_of_le_of_lt hidx hm60
        rcases hcv : ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) cv with ⟨cIdx, wsc⟩
        rw [hcv] at hidx60 hser
        dsimp only at hser
        exact ⟨hidx60, encode_some_lct_short_le hidx60 (by omega)⟩
    · dsimp only [dslRouterImpl, StateT.run_mk]
      refine
        (routerQueryMacro_ne_allWFPathsQ C Dh encPt encT idOf lam stage la j qR sIdx hEq .ch
          (hdr, ((ReductionDsl.lpubV pub0, m0), (ReductionDsl.lpubV pub1, m1))) hr).map
        fun ⟨ans, rSt'⟩ ⟨hr', hRaw⟩ => ⟨?_, hr'⟩
      dsimp only [wfMultiFs, Prod.map, id]
      intro ct hct
      rcases ans with _ | cv
      · exact (opt_none_ne_some hct).elim
      · injection hct with hct; subst hct
        obtain ⟨hidx, hser⟩ := hRaw cv rfl
        have hidx60 : (ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) cv).1 < 2 ^ 60 := lt_of_le_of_lt hidx hm60
        rcases hcv : ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) cv with ⟨cIdx, wsc⟩
        rw [hcv] at hidx60 hser
        dsimp only at hser
        exact ⟨hidx60, encode_some_lct_short_le hidx60 (by omega)⟩
    · dsimp only [dslRouterImpl, StateT.run_mk]
      refine
        (routerQueryMacro_ne_allWFPathsQ C Dh encPt encT idOf lam stage la j qR sIdx hEq .cs () hr).map
        fun ⟨ans, rSt'⟩ ⟨hr', hRaw⟩ => ⟨?_, hr'⟩
      dsimp only [wfMultiFs, Prod.map, id]
      intro ss hss
      rcases ans with _ | sv
      · exact (opt_none_ne_some hss).elim
      · injection hss with hss; subst hss
        have hle := hRaw sv rfl
        omega
    · dsimp only [dslRouterImpl, StateT.run_mk]
      refine
        (routerQueryMacro_ne_allWFPathsQ C Dh encPt encT idOf lam stage la j qR sIdx hEq .cr () hr).map
        fun ⟨ans, rSt'⟩ ⟨hr', _⟩ => ⟨trivial, hr'⟩
    · dsimp only [dslRouterImpl, StateT.run_mk]
      refine
        (routerQueryMacro_ne_allWFPathsQ C Dh encPt encT idOf lam stage la j qR sIdx hEq .dl
          (hdr, ReductionDsl.lctV c) hr).map
        fun ⟨ans, rSt'⟩ ⟨hr', hRaw⟩ => ⟨?_, hr'⟩
      dsimp only [wfMultiFs, Prod.map, id]
      intro msgIdx mo' hacc
      obtain ⟨hidx_le, hpub_fn⟩ := hRaw msgIdx mo' hacc
      refine ⟨fun _ => lt_of_le_of_lt hidx_le hm_jumps60, fun hser_in pm hpm => ?_⟩
      have hpub := hpub_fn pm hpm
      rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lctOfV_lctV] at hpub
      have h1 := lPubOf_protoSignalCodec_encode_le hpub
      rw [encode_prod_len (p := pm), encode_plain_len]
      unfold sessQueryMaxF8 at hser_in
      omega
    · dsimp only [dslRouterImpl, StateT.run_mk]
      refine
        (routerQueryMacro_ne_allWFPathsQ C Dh encPt encT idOf lam stage la j qR sIdx hEq .ij
          (hdr, ReductionDsl.lctV c) hr).map
        fun ⟨ans, rSt'⟩ ⟨hr', hRaw⟩ => ⟨?_, hr'⟩
      dsimp only [wfMultiFs, Prod.map, id]
      intro msgIdx mo' hacc
      obtain ⟨hidx_le, hpub_fn⟩ := hRaw msgIdx mo' hacc
      refine ⟨fun _ => lt_of_le_of_lt hidx_le hm_jumps60, fun hser_in pm hpm => ?_⟩
      have hpub := hpub_fn pm hpm
      rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lctOfV_lctV] at hpub
      have h1 := lPubOf_protoSignalCodec_encode_le hpub
      rw [encode_prod_len (p := pm), encode_plain_len]
      unfold sessQueryMaxF8 at hser_in
      omega

private theorem simulateQ_dslRouterImpl_allWFPathsQ
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n q c m : ℕ} {α : Type}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qR : ℕ)
    {Post : α → Prop}
    {oa : OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)) α}
    (hoa : AllWFPathsQ (wfMultiFs Pt ℓ n) c Post oa)
    {rSt : (routerStTy ℓ Pt).denote} (hr : RouterStInv ℓ Pt m rSt)
    (hmc : m + c < 2 ^ 32) :
    AllWFPaths (sharedWF_fs Pt ℓ w n q)
      (fun ar => Post ar.1 ∧ RouterStInv ℓ Pt (m + c) ar.2)
      ((simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR) oa).run rSt) := by
  induction oa using OracleComp.inductionOn generalizing c m rSt with
  | pure a =>
    simp only [AllWFPathsQ, construct_pure] at hoa
    simp only [simulateQ_pure, StateT.run_pure]
    exact AllWFPaths.pure ⟨hoa, hr.mono (Nat.le_add_right m c)⟩
  | query_bind qy mx ih =>
    rcases qy with u | ⟨sIdx, fsQ⟩
    · simp only [AllWFPathsQ, construct_query_bind] at hoa
      rw [run_simulateQ_query_bind]
      have hInl : (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inl u)).run rSt =
          ((ReductionDsl.fsaeadHeaderIface ℓ Pt).fwdU u >>= fun v => pure (v, rSt)) :=
        stateT_run_lift _ _
      rw [hInl, fsaeadHeader_fwdU ℓ Pt u, bind_assoc]
      change AllWFPaths _ _ (liftM (OracleSpec.query (spec := unifSpec + FsG Pt ℓ) (.inl u)) >>= _)
      rw [AllWFPaths, construct_query_bind]
      intro v
      have hih := ih v (hoa v) hr hmc
      rw [AllWFPaths] at hih
      simpa only [pure_bind] using hih
    · cases c with
      | zero =>
        rw [AllWFPathsQ, construct_query_bind] at hoa
        exact hoa.elim
      | succ c' =>
        rw [AllWFPathsQ, construct_query_bind] at hoa
        rw [run_simulateQ_query_bind]
        have hm1 : m + 1 < 2 ^ 32 := by omega
        have hStep := (dslRouterImpl_inr_wfit (w := w) (n := n) (q := q) hm1 C Dh encPt encT idOf lam
          stage la j qR sIdx fsQ rSt hr).to_allWFPaths
        refine hStep.bind fun ⟨y, rSt₁⟩ ⟨hy, hr₁⟩ => ?_
        have hEqAdd : (m + 1) + c' = m + (c' + 1) := by omega
        rw [← hEqAdd]
        exact ih y (hoa y hy) hr₁ (by omega)

private theorem fsMultiPureAuxBundle_samp_querySubsumes
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep qR B0 : ℕ) (s : CKASamp)
    (z : ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))).smp.sDom s).denote) :
    QuerySubsumes
      (((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)))
      (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt)
        ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))).smp.sTy s) <$>
        (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))).liftP
          ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
            (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
            (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
            ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))).smp.samp s z)) := by
  apply QuerySubsumes.of_eq
  cases s <;> cases z <;> symm <;> exact id_map _

private theorem comp_query_var_zero_eval_multi {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface S T} {Γ : List (Ty S)} (g : I.Tag) (x : (I.dom g).denote) (ρ : Env Γ) :
    (Comp.query (O := O) (I := I) g (.var .zero)).eval (.cons x ρ) =
      I.dec g x <$> liftM (OracleSpec.query (I.enc g x)) := rfl

private theorem fsMultiPureAuxBundle_query_eval_local
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep qR B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      sampBV sampBV sampBV ($ᵗ Pt) sampBV).Tag)
    (z : ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      sampBV sampBV sampBV ($ᵗ Pt) sampBV).dom g).denote) :
    ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 sampBV).queryMacro g).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z)
        (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ <$>
        ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          sampBV sampBV sampBV ($ᵗ Pt) sampBV).dec g z <$>
          (liftM (OracleSpec.query
            (spec := unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ))
            ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
              (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
              (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
              (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
              sampBV sampBV sampBV ($ᵗ Pt) sampBV).enc g z)) :
            OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)) _)) := by
  cases g with
  | tr =>
    rcases z with ⟨sIdx, ⟨ep, _ | T⟩, pub, m⟩ <;>
      (dsimp only [fsMultiPureAuxBundle]
       erw [comp_query_var_zero_eval_multi]
       dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, ReductionDsl.fsaeadHeaderIface,
         fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
       rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubOfV_lpubV]
       erw [Functor.map_map])
  | ch =>
    rcases z with ⟨sIdx, ⟨ep, _ | T⟩, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩ <;>
      (dsimp only [fsMultiPureAuxBundle]
       erw [comp_query_var_zero_eval_multi]
       dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, ReductionDsl.fsaeadHeaderIface,
         fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
       rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubOfV_lpubV pub0,
         Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubOfV_lpubV pub1]
       erw [Functor.map_map])
  | cs | cr =>
    rcases z with ⟨sIdx, ⟨⟩⟩
    dsimp only [fsMultiPureAuxBundle]
    erw [comp_query_var_zero_eval_multi]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, ReductionDsl.fsaeadHeaderIface,
      fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
    erw [Functor.map_map]
  | dl | ij =>
    rcases z with ⟨sIdx, ⟨ep, _ | T⟩, c⟩ <;>
      (dsimp only [fsMultiPureAuxBundle]
       erw [comp_query_var_zero_eval_multi]
       dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, ReductionDsl.fsaeadHeaderIface,
         fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
       rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lctOfV_lctV, Functor.map_map]
       congr 1; funext r; rcases r with _ | (_ | ⟨idx, _ | ⟨pub, m⟩⟩) <;> rfl)

private theorem simulateQ_dslRouterImpl_liftP_local
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qep qR B0 : ℕ)
    {α : Type} (p : ProbComp α) (r : (routerStTy ℓ Pt).denote) :
    (simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
      ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).liftP p)).run r =
      ((ReductionDsl.fsaeadHeaderIface ℓ Pt).liftP p >>= fun x => pure (x, r)) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    simp only [ReductionDsl.Iface.liftP, simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind n k ih =>
    dsimp only [ReductionDsl.Iface.liftP]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    have hstep : (simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
        ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).fwdU n)).run r =
        ((ReductionDsl.fsaeadHeaderIface ℓ Pt).fwdU n >>= fun u => pure (u, r)) := by
      dsimp only [fsaeadMultiAtomicIface]
      erw [simulateQ_query]
      exact stateT_run_lift ((ReductionDsl.fsaeadHeaderIface ℓ Pt).fwdU n) r
    rw [hstep]
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun u => ih u

private theorem fsRrEnc_fsRrDec_lpub_local {ℓ : ℕ} {Pt : Type}
    (r : (ReductionDsl.fsRrT (ℓ := ℓ) (Pt := Pt) (.prod lpubT ReductionDsl.PlainT)).denote) :
    fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT ReductionDsl.PlainT)
      (fun pm : LibsignalMsgPublicPart × Plain ℓ => (lpubV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2))
      (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT ReductionDsl.PlainT)
        (fun pm : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ =>
          (ReductionDsl.lpubOfV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2)) r) = r := by
  rcases r with ⟨⟩ | ⟨st, _ | ⟨pv, m⟩⟩
  · rfl
  · rfl
  · dsimp only [ReductionDsl.fsRrDec, ReductionDsl.fsRrEnc, Option.map]
    rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubV_lpubOfV]

private theorem dslRouterImpl_hQuery_local
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qep qR B0 : ℕ)
    (g : FSHdrTag) (sx : ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g).denote)
    (r : (routerStTy ℓ Pt).denote) :
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
      (.cons sx (.cons r .nil)) =
      ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dec g sx <$>
        dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).enc g sx)).run r := by
  rcases sx with ⟨sIdx, x⟩
  cases g with
  | tr =>
    rcases x with ⟨hdr, pv, m⟩
    conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
      stage la j qR .tr).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, ReductionDsl.fsaeadHeaderIface, dslRouterImpl]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubV_lpubOfV]
    congr 1; funext ⟨optC, r'⟩
    cases optC <;> simp [Prod.map, Computational.Proofs.ReductionDsl.FsAtomicMacros.lctV_lctOfV]
  | ch =>
    rcases x with ⟨hdr, ⟨pv0, m0⟩, ⟨pv1, m1⟩⟩
    conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
      stage la j qR .ch).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, ReductionDsl.fsaeadHeaderIface, dslRouterImpl]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.lpubV_lpubOfV]
    congr 1; funext ⟨optC, r'⟩
    cases optC <;> simp [Prod.map, Computational.Proofs.ReductionDsl.FsAtomicMacros.lctV_lctOfV]
  | cs =>
    rcases x with ⟨⟩
    conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
      stage la j qR .cs).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, ReductionDsl.fsaeadHeaderIface, dslRouterImpl]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map]
    congr 1; funext ⟨optS, r'⟩
    cases optS <;> simp [Prod.map, Computational.Proofs.ReductionDsl.FsAtomicMacros.fsSendStV_fsSendStOfV]
  | cr =>
    rcases x with ⟨⟩
    conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
      stage la j qR .cr).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, ReductionDsl.fsaeadHeaderIface, dslRouterImpl]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map]
    congr 1; funext ⟨optSR, r'⟩
    rcases optSR with _ | ⟨ss, rs⟩ <;>
      simp [Prod.map, Computational.Proofs.ReductionDsl.FsAtomicMacros.fsSendStV_fsSendStOfV,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.fsRecvStV_fsRecvStOfV]
  | dl =>
    rcases x with ⟨hdr, cv⟩
    conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
      stage la j qR .dl).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, ReductionDsl.fsaeadHeaderIface, dslRouterImpl]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.lctV_lctOfV]
    congr 1; funext ⟨optR, r'⟩
    cases optR <;> simp [Prod.map, fsRrEnc_fsRrDec_lpub_local]
  | ij =>
    rcases x with ⟨hdr, cv⟩
    conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
      stage la j qR .ij).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, ReductionDsl.fsaeadHeaderIface, dslRouterImpl]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.lctV_lctOfV]
    congr 1; funext ⟨optR, r'⟩
    cases optR <;> simp [Prod.map, fsRrEnc_fsRrDec_lpub_local]

attribute [local irreducible] routerQueryMacro dslRouterImpl

private theorem compilePureAuxRed_allWFPathsQ {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
    {I₁ : Iface S₁ (unifSpec + W)} {I₂ : Iface S₂ (unifSpec + W)}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (Ad : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT .unit .unit .bool .bool .unit .unit .bool .bool)
    (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote)
    (aux₀ : auxT.denote)
    (hSplitIn : Ad.splitIn.eval (.cons () .nil) = ((), aux₀))
    (hOp : ∀ (o : O₁.Op) (x : (O₁.dom o).denote),
      (M.opMacro o).eval (.cons (toVal M.fSort toDen (O₁.dom o) x) (.cons aux₀ .nil)) =
        toVal M.fSort toDen (O₁.cod o) (O₁.eval o x))
    (hSamp : ∀ s z, QuerySubsumes
      ((M.sampMacro s).eval (.cons (toVal M.fSort toDen (I₁.smp.sDom s) z) (.cons aux₀ .nil)))
      (toVal M.fSort toDen (I₁.smp.sTy s) <$> I₁.liftP (I₁.smp.samp s z)))
    (hQuery : ∀ g x, QuerySubsumes
      ((M.queryMacro g).eval (.cons (toVal M.fSort toDen (I₁.dom g) x) (.cons aux₀ .nil)))
      (toVal M.fSort toDen (I₁.cod g) <$>
        (I₁.dec g x <$> (liftM (OracleSpec.query (spec := unifSpec + W) (I₁.enc g x)) :
          OracleComp (unifSpec + W) _))))
    (hAdaptQ : ∀ q : G.Domain,
      Ad.adaptQ.eval (.cons (C₂.qenc q) .nil) = toVal M.fSort toDen C₁.Q (C₁.qenc q))
    (hAdaptR : ∀ (q : G.Domain) (r₁ : C₁.R.denote),
      C₂.rdec q (Ad.adaptR.eval (.cons (toVal M.fSort toDen C₁.R r₁) (.cons (C₂.qenc q) .nil))) =
        C₁.rdec q r₁)
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF cStep : ℕ}
    (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPathsQ WF_W 0 (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k, k < qF → ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPathsQ WF_W cStep (fun p => WF_G t (C₁.rdec t p.1) ∧ InvR k p.2)
        (R.handle.eval (.cons s₁ (.cons (C₁.qenc t) .nil)))) :
    ∃ InvMid : ℕ → (compilePureAuxRed M Ad R).σ.denote → Prop,
      AllWFPathsQ WF_W 0 (fun p => InvMid qF p.2)
        ((compilePureAuxRed M Ad R).init.eval (.cons () .nil)) ∧
      ∀ k, k < qF → ∀ t, Q_in t → ∀ sMid : (compilePureAuxRed M Ad R).σ.denote,
        InvMid (k + 1) sMid →
        AllWFPathsQ WF_W cStep
          (fun p : C₂.R.denote × (compilePureAuxRed M Ad R).σ.denote =>
            WF_G t (C₂.rdec t p.1) ∧ InvMid k p.2)
          ((compilePureAuxRed M Ad R).handle.eval (.cons sMid (.cons (C₂.qenc t) .nil))) := by
  refine ⟨fun k sMid => ∃ s₁ : R.σ.denote, sMid = (toVal M.fSort toDen R.σ s₁, aux₀) ∧ InvR k s₁,
    ?_, ?_⟩
  · have hInitSub :
        QuerySubsumes
          ((compilePureAuxRed M Ad R).init.eval (.cons () .nil))
          ((fun (p : (Ty.unit.prod R.σ).denote) =>
            ((), (toVal M.fSort toDen R.σ p.2, aux₀))) <$> R.init.eval (.cons () .nil)) := by
      simp only [compilePureAuxRed, Comp.eval, pure_bind, Expr.eval, Env.get, hSplitIn]
      rw [Comp.wkTop2_eval]
      change QuerySubsumes
        (do
          let x ← (compilePureAuxComp M R.init).eval (mapEnvAux M.fSort toDen aux₀ (.cons () .nil))
          _)
        _
      rw [map_eq_bind_pure_comp, Function.comp_def]
      refine ((QuerySubsumes.compilePureAuxComp_querySubsumes M toDen aux₀ hOp hSamp hQuery R.init
        (.cons () .nil)).bind fun _ => .refl _).trans ?_
      rw [bind_map_left]
      exact QuerySubsumes.of_eq (bind_congr fun _ => rfl)
    exact AllWFPathsQ.of_querySubsumes hInitSub (hInit.map fun p hp => ⟨p.2, rfl, hp⟩)
  · intro k hk t ht sMid ⟨s₁, hsMid, hs₁⟩
    subst hsMid
    have hStepSub :
        QuerySubsumes
          ((compilePureAuxRed M Ad R).handle.eval
            (.cons (toVal M.fSort toDen R.σ s₁, aux₀) (.cons (C₂.qenc t) .nil)))
          ((fun p : (C₁.R.prod R.σ).denote =>
            (Ad.adaptR.eval (.cons (toVal M.fSort toDen C₁.R p.1) (.cons (C₂.qenc t) .nil)),
              (toVal M.fSort toDen R.σ p.2, aux₀))) <$>
            R.handle.eval (.cons s₁ (.cons (C₁.qenc t) .nil))) := by
      simp only [compilePureAuxRed, Comp.eval, pure_bind, Expr.eval, Env.get]
      have hq' :
          (Expr.wkTop1 Ad.adaptQ).eval
            (Env.cons (C₂.qenc t)
              (Env.cons aux₀
                (Env.cons (t := .prod (mapTy M.fSort R.σ) auxT)
                  (toVal M.fSort toDen R.σ s₁, aux₀) (Env.cons (C₂.qenc t) Env.nil)))) =
            toVal M.fSort toDen C₁.Q (C₁.qenc t) := by
        rw [Expr.wkTop1_eval]; exact hAdaptQ t
      rw [hq', Comp.wkTop3_eval]
      have hm :
          Env.cons (toVal M.fSort toDen R.σ s₁)
            (Env.cons (toVal M.fSort toDen C₁.Q (C₁.qenc t)) (Env.cons aux₀ Env.nil)) =
            mapEnvAux M.fSort toDen aux₀ (.cons s₁ (.cons (C₁.qenc t) .nil)) := rfl
      rw [hm, map_eq_bind_pure_comp, Function.comp_def]
      refine ((QuerySubsumes.compilePureAuxComp_querySubsumes M toDen aux₀ hOp hSamp hQuery R.handle
        (.cons s₁ (.cons (C₁.qenc t) .nil))).bind fun _ => .refl _).trans ?_
      rw [bind_map_left]
      refine QuerySubsumes.of_eq (bind_congr fun p => ?_)
      simp only [toVal]
      congr 1; congr 1
      rw [callAdaptR_eval]
    refine AllWFPathsQ.of_querySubsumes hStepSub
      ((hStep k hk t ht s₁ hs₁).map fun p ⟨hwf, hinv⟩ => ?_)
    dsimp only
    rw [hAdaptR t p.1]
    exact ⟨hwf, p.2, rfl, hinv⟩

private theorem dslRedWFit_substQueryRed_router {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j_idx qep_c qR B0 : ℕ)
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (C₂ : GameCodec (ReductionDsl.atomicSig ℓ Pt) (Fig8G Pt ℓ))
    (R_mid : CostedReduction (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (fsaeadMultiAtomicIface ℓ Pt qep_c qR B0) (Fig8G Pt ℓ) C₂ .unit .unit .bool .bool)
    (InvMid : ℕ → R_mid.σ.denote → Prop)
    (hMidInit : AllWFPathsQ (wfMultiFs Pt ℓ n) 0 (fun p => InvMid q p.2)
      (R_mid.init.eval (.cons () .nil)))
    (hMidStep : ∀ k, k < q → ∀ t, Q_in t → ∀ sMid, InvMid (k + 1) sMid →
      AllWFPathsQ (wfMultiFs Pt ℓ n) 2
        (fun p => sharedWF_f8 Pt ℓ w n q t (C₂.rdec t p.1) ∧ InvMid k p.2)
        (R_mid.handle.eval (.cons sMid (.cons (C₂.qenc t) .nil)))) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) Q_in q
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.substQueryRed
        (I₁ := fsaeadMultiAtomicIface ℓ Pt qep_c qR B0)
        (I₂ := ReductionDsl.fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (fun s {_} e => Comp.sample (O := ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (I := ReductionDsl.fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j_idx qR)
        R_mid) := by
  refine Computational.Proofs.WordRAM.Session.Fig8WFitBase.DslRedWFit.of_allWFPaths
    (sharedWF_f8_default ℓ w n q)
    (fun k (sr : R_mid.σ.denote × (routerStTy ℓ Pt).denote) =>
      InvMid k sr.1 ∧ RouterStInv ℓ Pt (2 * (q - k)) sr.2) ?_ ?_
  · dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.substQueryRed,
      Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
      Env.get_cons_zero, Env.get_cons_succ]
    erw [substQueryComp_eval
      (I₁ := fsaeadMultiAtomicIface ℓ Pt qep_c qR B0) (I₂ := ReductionDsl.fsaeadHeaderIface ℓ Pt)
      (fun s {_} e => Comp.sample (O := ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (I := ReductionDsl.fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j_idx qR)
      (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j_idx qR)
      (fun s _ e ρ r =>
        (simulateQ_dslRouterImpl_liftP_local ℓ Pt C Dh encPt encT idOf lam stage la j_idx qep_c qR B0
          ((ReductionDsl.atomicSamplers ℓ Pt).samp s (e.eval ρ)) r).symm)
      (dslRouterImpl_hQuery_local ℓ Pt C Dh encPt encT idOf lam stage la j_idx qep_c qR B0)
      envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam) R_mid.init (.cons () .nil)]
    dsimp only [evalEnvMap, envId1, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      Expr.v6, Expr.v7, Env.get_cons_zero, Env.get_cons_succ]
    have hRouterInit :
        RouterStInv ℓ Pt 0
          ((initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])).eval (.cons (t := .unit) () .nil)) :=
      RouterStInv.init ℓ Pt C Dh encPt encT lam
    have hSimInit := simulateQ_dslRouterImpl_allWFPathsQ (w := w) (q := q) C Dh encPt encT idOf lam stage la j_idx qR
      hMidInit hRouterInit (by decide : 0 + 0 < 2 ^ 32)
    refine hSimInit.bind fun ⟨⟨_, sMid⟩, rSt'⟩ ⟨hsMid, hr'⟩ => AllWFPaths.pure ?_
    rw [Nat.sub_self]
    exact ⟨hsMid, hr'⟩
  · intro k hk t ht ⟨sMid, rSt⟩ ⟨hsMid, hrSt⟩
    dsimp only [CostedReduction.impl, handlerImpl, StateT.run_mk,
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.substQueryRed,
      Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
      Env.get_cons_zero, Env.get_cons_succ]
    rw [bind_assoc]
    erw [substQueryComp_eval
      (I₁ := fsaeadMultiAtomicIface ℓ Pt qep_c qR B0) (I₂ := ReductionDsl.fsaeadHeaderIface ℓ Pt)
      (fun s {_} e => Comp.sample (O := ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (I := ReductionDsl.fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j_idx qR)
      (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j_idx qR)
      (fun s _ e ρ r =>
        (simulateQ_dslRouterImpl_liftP_local ℓ Pt C Dh encPt encT idOf lam stage la j_idx qep_c qR B0
          ((ReductionDsl.atomicSamplers ℓ Pt).samp s (e.eval ρ)) r).symm)
      (dslRouterImpl_hQuery_local ℓ Pt C Dh encPt encT idOf lam stage la j_idx qep_c qR B0)
      envFst2 (.snd (.var .zero)) R_mid.handle
      (.cons (sMid, rSt) (.cons (C₂.qenc t) .nil))]
    dsimp only [evalEnvMap, envFst2, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      Expr.v6, Expr.v7, Env.get_cons_zero, Env.get_cons_succ]
    have hm32 : 2 * (q - (k + 1)) + 2 < 2 ^ 32 := by omega
    have hSimStep := simulateQ_dslRouterImpl_allWFPathsQ (w := w) (q := q) C Dh encPt encT idOf lam stage la j_idx qR
      (hMidStep k hk t ht sMid hsMid) hrSt hm32
    refine hSimStep.bind fun ⟨⟨rOut, sMid'⟩, rSt'⟩ ⟨⟨hwf, hsMid'⟩, hrSt'⟩ => ?_
    simp only [pure_bind]
    refine AllWFPaths.pure ⟨hwf, hsMid', ?_⟩
    have hEqM : 2 * (q - (k + 1)) + 2 = 2 * (q - k) := by omega
    rwa [← hEqM]

attribute [local irreducible] compilePureAuxRed
  Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.substQueryRed

/-- `DslRedWFit` wrapper for `compileFsMultiAtomic`: reduces single-session `sharedWF_fs` fit on
`compileFsMultiAtomic` to `AllWFPathsQ (wfMultiFs Pt ℓ n)` with budget `0` on `R.init` and budget `2`
per `R.handle` step (zero `Function.Injective encT` and zero `j` range hypotheses). -/
theorem dslRedWFit_compileFsMultiAtomic {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j_idx qep_c qR B0 : ℕ)
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8G Pt ℓ)
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPathsQ (wfMultiFs Pt ℓ n) 0 (fun p => InvR q p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k, k < q → ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPathsQ (wfMultiFs Pt ℓ n) 2
        (fun p => sharedWF_f8 Pt ℓ w n q t
          ((prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
            (BitVec 256) (BitVec 256) (BitVec 256)
            (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).rdec t p.1) ∧
          InvR k p.2)
        (R.handle.eval (.cons s₁ (.cons
          ((prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
            (BitVec 256) (BitVec 256) (BitVec 256)
            (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).qenc t) .nil)))) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) Q_in q
      (compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j_idx qep_c qR B0 R) := by
  unfold compileFsMultiAtomic
  split_ifs with hcond
  · obtain ⟨InvMid, hMidInit, hMidStep⟩ := compilePureAuxRed_allWFPathsQ
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep_c qR B0 ($ᵗ (BitVec 256)))
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
      R (toDenCKA ℓ Pt)
      ((idOf .A, idOf .B) : (Ty.prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt))
        (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt))).denote)
      (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
      (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
      (fsMultiPureAuxBundle_samp_querySubsumes ℓ Pt C Dh encPt encT idOf lam qep_c qR B0)
      (fun g z => .of_eq (fsMultiPureAuxBundle_query_eval_local ℓ Pt C Dh encPt encT idOf lam qep_c qR B0 _ g z))
      (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam)
      (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
      InvR hInit hStep
    exact dslRedWFit_substQueryRed_router hq32 C Dh encPt encT idOf lam stage la j_idx qep_c qR B0
      (fig8SmCodec ℓ Pt) _ InvMid hMidInit hMidStep
  · refine Computational.Proofs.WordRAM.Session.Fig8WFitBase.DslRedWFit.of_allWFPaths
      (sharedWF_f8_default ℓ w n q) (fun _ _ => True)
      (AllWFPaths.pure trivial) (fun _ _ t _ _ _ => ?_)
    dsimp only [CostedReduction.impl, handlerImpl, StateT.run_mk, Comp.eval, Expr.eval]
    rcases t with (((_ | _) | _) | _) | _ <;>
      exact AllWFPaths.pure ⟨sharedWF_f8_dflt ℓ w n q _, trivial⟩

/-! #### Instantiation for `hooksFSMultiBucketAuthC` and `redFSAuthMultiBucketProg` -/

section MultiBucketFSAuthProg

set_option linter.unusedSectionVars false

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}

local notation "OO_mb" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "IIM_mb" =>
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private abbrev locSS_mb :
    RatchetSenderState (BitVec 256) ⊕ ℕ → Option (RatchetSenderState (BitVec 256))
  | .inl ss => some ss
  | .inr _ => none

private abbrev locRS_mb :
    RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ →
      Option (RatchetReceiverState (BitVec 256) (BitVec 256))
  | .inl rs => some rs
  | .inr _ => none

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem iim_fwdU [SampleableType Pt] (u : ℕ) :
    (IIM_mb).fwdU u =
      (liftM ((unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).query (.inl u)) :
        OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)) (Fin (u + 1))) := rfl

private theorem multiFsQuery_tr [BitCodec Pt] {n : ℕ} {Γ'}
    (e : Expr OO_mb Γ' ((IIM_mb).dom .tr)) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 1
      (fun ctOpt => ∀ ct, ctOpt = some ct →
        ct.1 < 2 ^ 60 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25)
      ((Comp.query (O := OO_mb) (I := IIM_mb) .tr e).eval ρ) := by
  dsimp only [Comp.eval, fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface]
  rcases e.eval ρ with ⟨sIdx, ⟨ep, _ | T⟩, pm⟩ <;>
    exact (AllWFPathsQ.query_inr (wfMultiFs Pt ℓ n) _).map fun y hy => hy

private theorem multiFsQuery_ch [BitCodec Pt] {n : ℕ} {Γ'}
    (e : Expr OO_mb Γ' ((IIM_mb).dom .ch)) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 1
      (fun ctOpt => ∀ ct, ctOpt = some ct →
        ct.1 < 2 ^ 60 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25)
      ((Comp.query (O := OO_mb) (I := IIM_mb) .ch e).eval ρ) := by
  dsimp only [Comp.eval, fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface]
  rcases e.eval ρ with ⟨sIdx, ⟨ep, _ | T⟩, mPair⟩ <;>
    exact (AllWFPathsQ.query_inr (wfMultiFs Pt ℓ n) _).map fun y hy => hy

private theorem multiFsQuery_cs [BitCodec Pt] {n : ℕ} {Γ'}
    (e : Expr OO_mb Γ' ((IIM_mb).dom .cs)) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 1
      (fun csOpt => ∀ ss, csOpt = some ss → ss.lastIndex < 2 ^ 60)
      ((Comp.query (O := OO_mb) (I := IIM_mb) .cs e).eval ρ) := by
  dsimp only [Comp.eval, fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface]
  rcases e.eval ρ with ⟨sIdx, ⟨⟩⟩
  exact (AllWFPathsQ.query_inr (wfMultiFs Pt ℓ n) _).map fun y hy => hy

private theorem multiFsQuery_dl [BitCodec Pt] {n : ℕ} {Γ'}
    (e : Expr OO_mb Γ' ((IIM_mb).dom .dl)) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 1
      (fun resOpt => ∀ msgIdx mo', resOpt = some (.inr (msgIdx, mo')) →
        ((e.eval ρ).2.2.1 < 2 ^ 60 → msgIdx < 2 ^ 60) ∧
        (9 * (e.eval ρ).2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n →
          ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25))
      ((Comp.query (O := OO_mb) (I := IIM_mb) .dl e).eval ρ) := by
  dsimp only [Comp.eval, fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface]
  rcases h : e.eval ρ with ⟨sIdx, ⟨ep, _ | T⟩, c⟩ <;>
    (refine (AllWFPathsQ.query_inr (wfMultiFs Pt ℓ n) _).map fun y hy msgIdx mo' hAcc => ?_
     rcases y with _ | (_ | ⟨idxY, moY⟩) <;> dsimp only [Option.map, fsHdrRrEnc] at hAcc
     · exact (opt_none_ne_some hAcc).elim
     · injection hAcc with hAcc; cases hAcc
     · injection hAcc with hAcc; injection hAcc with hAcc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hAcc
       exact hy idxY moY rfl)

private theorem multiFsQuery_ij [BitCodec Pt] {n : ℕ} {Γ'}
    (e : Expr OO_mb Γ' ((IIM_mb).dom .ij)) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 1
      (fun resOpt => ∀ msgIdx mo', resOpt = some (.inr (msgIdx, mo')) →
        ((e.eval ρ).2.2.1 < 2 ^ 60 → msgIdx < 2 ^ 60) ∧
        (9 * (e.eval ρ).2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n →
          ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25))
      ((Comp.query (O := OO_mb) (I := IIM_mb) .ij e).eval ρ) := by
  dsimp only [Comp.eval, fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface]
  rcases h : e.eval ρ with ⟨sIdx, ⟨ep, _ | T⟩, c⟩ <;>
    (refine (AllWFPathsQ.query_inr (wfMultiFs Pt ℓ n) _).map fun y hy msgIdx mo' hAcc => ?_
     rcases y with _ | (_ | ⟨idxY, moY⟩) <;> dsimp only [Option.map, fsHdrRrEnc] at hAcc
     · exact (opt_none_ne_some hAcc).elim
     · injection hAcc with hAcc; cases hAcc
     · injection hAcc with hAcc; injection hAcc with hAcc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hAcc
       exact hy idxY moY rfl)

private abbrev mbSsvTy (ℓ : ℕ) (Pt : Type) : Ty (fig8CkaSig ℓ Pt) :=
  .sum (.base .ss) .nat

private abbrev mbRsvTy (ℓ : ℕ) (Pt : Type) : Ty (fig8CkaSig ℓ Pt) :=
  .sum (.base .rs) .nat

private abbrev mbHsTy (ℓ : ℕ) (Pt : Type) : Ty (fig8CkaSig ℓ Pt) :=
  @fsMultiBucketHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private theorem lookupMultiBucketFC_noQuery [BitCodec Pt] (L n : ℕ) {Γ'}
    (hE : Expr OO_mb Γ' (mbHsTy ℓ Pt)) (tE : Expr OO_mb Γ' .nat) (xE : Expr OO_mb Γ' (.base .i)) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 0 (fun _ => True)
      ((lookupMultiBucketFC L hE tE xE : Comp OO_mb IIM_mb Γ' _).eval ρ) :=
  allWFPathsQ_noQuery_true iim_fwdU (wfMultiFs Pt ℓ n) _
    (by dsimp only [lookupMultiBucketFC, Comp.queries]; rfl) ρ

private theorem rootFSMultiBucketAuthC_noQuery [BitCodec Pt]
    (L Δcka qep n : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Expr OO_mb Γ' (mbHsTy ℓ Pt)) (tE : Expr OO_mb Γ' .nat) (postLeakE : Expr OO_mb Γ' .bool)
    (iE : Expr OO_mb Γ' (.base .i)) (σE : Expr OO_mb Γ' (.base .sig)) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 0 (fun _ => True)
      ((rootFSMultiBucketAuthC L Δcka qep tL par hE tE postLeakE iE σE : Comp OO_mb IIM_mb Γ' _).eval ρ) :=
  allWFPathsQ_noQuery_true iim_fwdU (wfMultiFs Pt ℓ n) _
    (by dsimp only [rootFSMultiBucketAuthC, lookupMultiBucketFC, Comp.queries]; rfl) ρ

attribute [local irreducible] fsAtomic aeadAtomic

private theorem mbStartSendC_genWFit [BitCodec Pt] [Inhabited Pt]
    {n q : ℕ} (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    {Γ'}
    (hE : Expr OO_mb Γ' (mbHsTy ℓ Pt))
    (ctxE : Expr OO_mb Γ' (cGsTy (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt))))
    (pE : Expr OO_mb Γ' .bool)
    (tE : Expr OO_mb Γ' .nat)
    (γE : Expr OO_mb Γ' (.base .γ))
    (σE : Expr OO_mb Γ' (.base .sig))
    (rE : Expr OO_mb Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ')
    (_hh : True) :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 0
      (fun res => True ∧
        ∀ x, res.1 = some x → ∀ ss, locSS_mb x.2.2.2 = some ss → ss.lastIndex = 0)
      (((hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la :
        HooksC OO_mb IIM_mb (.base .γ) (.base .sig)
          (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt) (mbHsTy ℓ Pt)).startSend
        hE ctxE pE tE γE σE rE).eval ρ) := by
    dsimp only [hooksFSMultiBucketAuthC, fsMultiBucketAuthStartSendC]
    rw [eval_bind_ret, eval_bind]
    refine allWFPathsQ_bind_00
      (allWFPathsQ_caseOpt
        (fun _ => allWFPathsQ_sample_true iim_fwdU (wfMultiFs Pt ℓ n) _ _ _)
        (fun _ _ => allWFPathsQ_ret trivial))
      fun _ _ => ?_
    rw [eval_bind]
    refine allWFPathsQ_bind_00 (rootFSMultiBucketAuthC_noQuery (q + 1) 1 qep_c n tL par _ _ _ _ _ _)
      fun _ _ => allWFPathsQ_ret ⟨trivial, fun res hres ss hss => ?_⟩
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Env.get_cons_zero, Env.get_cons_succ] at hres
    injection hres with hres
    rw [← hres] at hss
    dsimp only [locSS_mb, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
      Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Env.get_cons_zero, Env.get_cons_succ] at hss
    split at hss; swap; · cases hss
    injection hss with hss_eq; subst hss_eq
    rename_i heq; split at heq <;> cases heq
    exact fsAtomicB_initSender_lastIndex C ℓ encT idOf B0 _

private theorem mbStartRecvC_genWFit [BitCodec Pt] [Inhabited Pt]
    {n q : ℕ} (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    {Γ'}
    (hE : Expr OO_mb Γ' (mbHsTy ℓ Pt))
    (ctxE : Expr OO_mb Γ' (cGsTy (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt))))
    (pE : Expr OO_mb Γ' .bool)
    (tE : Expr OO_mb Γ' .nat)
    (γE : Expr OO_mb Γ' (.base .γ))
    (σE : Expr OO_mb Γ' (.base .sig))
    (tnE : Expr OO_mb Γ' (.base .t))
    (ρ : Env Γ')
    (vp : (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt)).denote)
    (_hh : True) (_hex : True) (_ht_eq : tE.eval ρ = vp.2.2.2.2.2.2 + 1) :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 0
      (fun res => True ∧
        ∀ x, res.1 = some (some x) →
          (∀ rs, locRS_mb x.2.2 = some rs →
            RSReach maxForwardJumps 0 rs ∧ rs.skippedKeys.length = 0) ∧
          True)
      (((hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la :
        HooksC OO_mb IIM_mb (.base .γ) (.base .sig)
          (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt) (mbHsTy ℓ Pt)).startRecv
        hE ctxE pE tE γE σE tnE).eval ρ) := by
    dsimp only [hooksFSMultiBucketAuthC, fsMultiBucketAuthStartRecvC]
    rw [eval_bind_ret]
    refine allWFPathsQ_caseOpt (fun _ => ?_) (fun _ _ => ?_)
    · refine allWFPathsQ_ite
        (fun _ => allWFPathsQ_ite
          (fun _ => allWFPathsQ_ret ⟨trivial, fun _ h => (opt_none_ne_some h).elim⟩)
          (fun _ => allWFPathsQ_ret ⟨trivial, fun _ h => (opt_some_none_ne_some_some h).elim⟩))
        (fun _ => ?_)
      refine allWFPathsQ_ite (fun _ => ?_)
        (fun _ => allWFPathsQ_ret ⟨trivial, fun _ h => (opt_some_none_ne_some_some h).elim⟩)
      refine allWFPathsQ_ite
        (fun _ => allWFPathsQ_ret ⟨trivial, fun _ h => (opt_none_ne_some h).elim⟩)
        (fun _ => ?_)
      refine allWFPathsQ_ite (fun _ => allWFPathsQ_ret ⟨trivial, fun x hx => ?_⟩) (fun _ => ?_)
      · dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2,
          Env.get_cons_zero, Env.get_cons_succ] at hx
        injection hx with hx; injection hx with hx; subst hx
        refine ⟨fun rs hrs => ?_, trivial⟩
        dsimp only [locRS_mb, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
          Expr.eval, Expr.v0, Expr.v1, Expr.v2,
          Env.get_cons_zero, Env.get_cons_succ] at hrs
        injection hrs with hrs; subst hrs
        exact ⟨fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 _,
          fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 _⟩
      · refine allWFPathsQ_ite (fun _ => ?_) (fun _ => ?_)
        · rw [eval_bind]
          refine allWFPathsQ_bind_00 (lookupMultiBucketFC_noQuery (q + 1) n _ _ _ _) fun _ _ =>
            allWFPathsQ_ret ⟨trivial, fun x hx => ?_⟩
          dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            Env.get_cons_zero, Env.get_cons_succ] at hx
          injection hx with hx; injection hx with hx; subst hx
          exact ⟨fun _ hrs => (opt_none_ne_some hrs).elim, trivial⟩
        · refine allWFPathsQ_ite (fun _ => ?_)
            (fun _ => allWFPathsQ_ret ⟨trivial, fun _ h => (opt_some_none_ne_some_some h).elim⟩)
          rw [eval_bind]
          refine allWFPathsQ_bind_00 (lookupMultiBucketFC_noQuery (q + 1) n _ _ _ _) fun _ _ =>
            allWFPathsQ_ret ⟨trivial, fun x hx => ?_⟩
          dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            Env.get_cons_zero, Env.get_cons_succ] at hx
          injection hx with hx; injection hx with hx; subst hx
          refine ⟨fun rs hrs => ?_, trivial⟩
          dsimp only [locRS_mb, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
            Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            Env.get_cons_zero, Env.get_cons_succ] at hrs
          injection hrs with hrs; subst hrs
          exact ⟨fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 _,
            fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 _⟩
    · refine allWFPathsQ_ret ⟨trivial, fun x hx => ?_⟩
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2,
        Env.get_cons_zero, Env.get_cons_succ] at hx
      injection hx with hx; injection hx with hx; subst hx
      refine ⟨fun rs hrs => ?_, trivial⟩
      dsimp only [locRS_mb, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
        Expr.eval, Expr.v0, Expr.v1, Expr.v2,
        Env.get_cons_zero, Env.get_cons_succ] at hrs
      split at hrs; swap; · cases hrs
      injection hrs with hrs_eq; subst hrs_eq
      rename_i heq; split at heq <;> cases heq
      exact ⟨fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 _,
        fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 _⟩

private theorem mbFsSendC_genWFit [BitCodec Pt] [Inhabited Pt]
    {n q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    {m : ℕ} (_hm : m < q) {Γ'}
    (hE : Expr OO_mb Γ' (mbHsTy ℓ Pt))
    (ctxE : Expr OO_mb Γ' (cGsTy (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt))))
    (pE : Expr OO_mb Γ' .bool)
    (tE : Expr OO_mb Γ' .nat)
    (ssvE : Expr OO_mb Γ' (mbSsvTy ℓ Pt))
    (hdrE : Expr OO_mb Γ' (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (mE : Expr OO_mb Γ' (.base .msg))
    (pairE : Expr OO_mb Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ')
    (_hh : True)
    (hss : ∀ ss, locSS_mb (ssvE.eval ρ) = some ss → ss.lastIndex ≤ m)
    (hhdr60 : (hdrE.eval ρ).1 < 2 ^ 60) :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 2
      (fun res => True ∧
        ∀ ssv' ct, res.1 = some (ssv', ct) →
          (∀ ss', locSS_mb ssv' = some ss' → ss'.lastIndex ≤ m + 1) ∧
          ct.1 < 2 ^ 60 ∧
          (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
          (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .ch)
      (((hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la :
        HooksC OO_mb IIM_mb (.base .γ) (.base .sig)
          (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt) (mbHsTy ℓ Pt)).fsSend
        hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) := by
    dsimp only [hooksFSMultiBucketAuthC, fsMultiBucketAuthFsSendC]
    rw [eval_bind_ret]
    refine allWFPathsQ_caseSum
      (fun ss hss_inl => ?_)
      (fun sIdx _ => ?_)
    · refine allWFPathsQ_ret (c := 2) ⟨trivial, fun ssv' ct hEq => ?_⟩
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2,
        Env.get_cons_zero, Env.get_cons_succ] at hss_inl hEq
      injection hEq with hEq
      obtain ⟨hss', hct⟩ := Prod.mk.inj hEq
      have hss_le : ss.lastIndex ≤ m := hss ss (by rw [hss_inl])
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Ty.denote] at hss' hct hhdr60
      have hSend := fsAtomicB_send_step C ℓ encT idOf B0
        ss (hdrE.eval ρ) (mE.eval ρ)
      rw [← hct]
      have hm60 : m + 1 < 2 ^ 60 := by
        have : (2 ^ 32 : ℕ) < 2 ^ 60 := by decide
        omega
      have hidx60 : ((fsAtomicB C ℓ encT idOf B0).send
          ss (hdrE.eval ρ) (mE.eval ρ)).2.1 < 2 ^ 60 := by
        rw [hSend.2.1]; omega
      rcases hct_pair : ((fsAtomicB C ℓ encT idOf B0).send
          ss (hdrE.eval ρ) (mE.eval ρ)).2 with ⟨cIdx, wsc⟩
      rw [hct_pair] at hidx60
      have hwsc : wsc.1.1.length ≤ 2 * ℓ + 768 := by
        have := hSend.2.2; rwa [hct_pair] at this
      have hshort := encode_hdr_ct_short_le hPtFixed hhdr60 hidx60 hwsc
      refine ⟨fun ss'' hss'' => ?_, hidx60,
        hshort.trans short_ct_le_fig8AnsCap_tr,
        hshort.trans short_ct_le_fig8AnsCap_ch⟩
      rw [← hss'] at hss''; injection hss'' with hss''; rw [← hss'', hSend.1]; omega
    · rw [eval_bind]
      refine allWFPathsQ_bind_11 (P := fun _ => True) ?_ fun ⟨ok, h1⟩ _ => ?_
      · refine allWFPathsQ_ite (fun _ => ?_) (fun _ => allWFPathsQ_ret (c := 1) trivial)
        rw [eval_bind]
        refine allWFPathsQ_bind_10 (multiFsQuery_cs _ _) fun csOpt _ =>
          allWFPathsQ_caseOpt (fun _ => allWFPathsQ_ret trivial) (fun _ _ => allWFPathsQ_ret trivial)
      refine allWFPathsQ_ite
        (fun _ => allWFPathsQ_ret (c := 1) ⟨trivial, fun _ _ h => (opt_none_ne_some h).elim⟩)
        (fun _ => ?_)
      rw [eval_bind]
      refine allWFPathsQ_bind_10
        (P := fun ctOpt : Option (ℕ × LibsignalCiphertextWithSalt32) =>
          ∀ ct, ctOpt = some ct →
            ct.1 < 2 ^ 60 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25) ?_
        fun ctOpt hctOpt => ?_
      · refine allWFPathsQ_caseOpt (fun _ => multiFsQuery_tr _ _) (fun _ _ => multiFsQuery_ch _ _)
      refine allWFPathsQ_caseOpt
        (fun _ => allWFPathsQ_ret ⟨trivial, fun _ _ h => (opt_none_ne_some h).elim⟩)
        (fun ct hct_eq => allWFPathsQ_ret ⟨trivial, fun ssv' ctOut hEq => ?_⟩)
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
        Env.get_cons_zero, Env.get_cons_succ] at hct_eq hEq
      obtain ⟨hidx60, hct_len⟩ := hctOpt ct hct_eq
      injection hEq with hEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hhdr_ct := encode_hdr_fsCt_le_fig8AnsCap (q := q) (n := n) hPtFixed hhdr60 hct_len
      exact ⟨fun _ h => (opt_none_ne_some h).elim, hidx60, hhdr_ct.1, hhdr_ct.2⟩

private theorem mbFsRecvC_genWFit [BitCodec Pt] [Inhabited Pt]
    {n q : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hB0 : B0 ≤ (q + 1) * (maxForwardJumps + 1))
    (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    {m : ℕ} (_hm : m < q) {Γ'}
    (hE : Expr OO_mb Γ' (mbHsTy ℓ Pt))
    (ctxE : Expr OO_mb Γ' (cGsTy (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt))))
    (pE : Expr OO_mb Γ' .bool)
    (tE : Expr OO_mb Γ' .nat)
    (rsvE : Expr OO_mb Γ' (mbRsvTy ℓ Pt))
    (hdrE : Expr OO_mb Γ' (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (eE : Expr OO_mb Γ' (.base .ct))
    (recE : Expr OO_mb Γ' (.opt (.prod (.prod .bool (.prod .nat .nat))
      (.prod (.base .msg) (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))))
    (ρ : Env Γ')
    (_hh : True)
    (hrs : ∀ rs, locRS_mb (rsvE.eval ρ) = some rs → RSReach maxForwardJumps m rs)
    (_hhdr60 : (hdrE.eval ρ).1 < 2 ^ 60)
    (he60 : (eE.eval ρ).1 < 2 ^ 60)
    (hser_in : 9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec_len : ∀ r, recE.eval ρ = some r → (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n) :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 2
      (fun res => True ∧
        ∀ rsv' msgIdx pm, res.1 = some (some (rsv', msgIdx, pm)) →
          (∀ rs', locRS_mb rsv' = some rs' → RSReach maxForwardJumps (m + 1) rs') ∧
          (locRS_mb rsv' = none → locRS_mb (rsvE.eval ρ) = none) ∧
          (match locRS_mb rsv' with | none => 0 | some rs' => rs'.skippedKeys.length) ≤
            (match locRS_mb (rsvE.eval ρ) with | none => 0 | some rs => rs.skippedKeys.length) +
              maxForwardJumps ∧
          msgIdx < 2 ^ 60 ∧
          (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
      (((hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la :
        HooksC OO_mb IIM_mb (.base .γ) (.base .sig)
          (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt) (mbHsTy ℓ Pt)).fsRecv
        hE ctxE pE tE rsvE hdrE eE recE).eval ρ) := by
    dsimp only [hooksFSMultiBucketAuthC, fsMultiBucketAuthFsRecvC]
    rw [eval_bind_ret]
    refine allWFPathsQ_caseSum
      (fun rs hrs_inl => ?_)
      (fun sIdx hsIdx_inr => ?_)
    · dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hrs_inl
      have hrs_reach : RSReach maxForwardJumps m rs := hrs rs (by rw [hrs_inl])
      refine allWFPathsQ_caseOpt
        (fun _ => allWFPathsQ_ret (c := 2)
          ⟨trivial, fun _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
        (fun ⟨rs', idxMsg⟩ hrec_some => ?_)
      dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps, fsClamp,
        Expr.eval, Expr.v0, Expr.v1, Expr.v2,
        Env.get_cons_zero, Env.get_cons_succ, Ty.denote] at hrec_some
      rw [Option.map_eq_some_iff] at hrec_some
      obtain ⟨⟨rs_raw, rawIdx, m_raw⟩, hrec, hpair⟩ := hrec_some
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rcases he_val : eE.eval ρ with ⟨cIdx, wsc⟩
      rw [he_val] at hrec hser_in
      dsimp only at hser_in
      obtain ⟨hraw, hrs', hsk_grow, hm_len⟩ :=
        fsAtomicB_receive_wfit C ℓ encT idOf B0 m hrs_reach hrec
      refine allWFPathsQ_ret (c := 2) ⟨trivial, fun rsv' idx' pm' hOut => ?_⟩
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2,
        Env.get_cons_zero, Env.get_cons_succ, locRS_mb] at hOut hrs_inl ⊢
      injection hOut with hOut; injection hOut with hOut
      rcases Prod.mk.inj hOut with ⟨rfl, hOut2⟩
      rcases Prod.mk.inj hOut2 with ⟨rfl, rfl⟩
      rw [hrs_inl]
      have hidx60 : min rawIdx B0 < 2 ^ 60 := by
        have hle : min rawIdx B0 ≤ (q + 1) * 25001 := by
          unfold maxForwardJumps at hB0
          exact le_trans (Nat.min_le_right _ _) hB0
        have hq_lt : q + 1 < 2 ^ 32 := by omega
        have h25k : 25001 < 2 ^ 28 := by decide
        have hmul : (q + 1) * 25001 < 2 ^ 32 * 2 ^ 28 := Nat.mul_lt_mul'' hq_lt h25k
        omega
      unfold sessQueryMaxF8 at hser_in
      exact ⟨fun rs'' hrs'' => by injection hrs'' with hrs''; subst hrs''; exact hrs',
        fun h => (opt_some_ne_none h).elim, hsk_grow, hidx60, by omega⟩
    · dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hsIdx_inr
      have hrsv_none : locRS_mb (rsvE.eval ρ) = none := by rw [hsIdx_inr]
      rw [eval_bind]
      refine allWFPathsQ_bind_11 (P := fun _ => True) ?_ fun ⟨ok, h1⟩ _ => ?_
      · refine allWFPathsQ_caseOpt (fun _ => ?_) (fun _ _ => allWFPathsQ_ret (c := 1) trivial)
        refine allWFPathsQ_ite (fun _ => ?_) (fun _ => allWFPathsQ_ret (c := 1) trivial)
        rw [eval_bind]
        refine allWFPathsQ_bind_10 (multiFsQuery_cs _ _) fun csOpt _ =>
          allWFPathsQ_caseOpt (fun _ => allWFPathsQ_ret trivial) (fun _ _ => allWFPathsQ_ret trivial)
      refine allWFPathsQ_ite
        (fun _ => allWFPathsQ_ret (c := 1) ⟨trivial, fun _ _ _ h => (opt_none_ne_some h).elim⟩)
        (fun _ => ?_)
      rw [eval_bind]
      refine allWFPathsQ_bind_10
        (P := fun resOpt : Option (Unit ⊕ ℕ × Option (LibsignalMsgPublicPart × Plain ℓ)) =>
          ∀ msgIdx mo', resOpt = some (.inr (msgIdx, mo')) →
            msgIdx < 2 ^ 60 ∧
              ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) ?_
        fun resOpt hresOpt => ?_
      · refine allWFPathsQ_caseOpt (fun _ => ?_) (fun _ _ => ?_)
        · refine (multiFsQuery_ij _ _).mono (fun _ hy msgIdx mo' hAcc => ?_) le_rfl
          have h1 := hy msgIdx mo' hAcc
          dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
            Env.get_cons_zero, Env.get_cons_succ] at h1
          exact ⟨h1.1 he60, h1.2 hser_in⟩
        · refine (multiFsQuery_dl _ _).mono (fun _ hy msgIdx mo' hAcc => ?_) le_rfl
          have h1 := hy msgIdx mo' hAcc
          dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
            Env.get_cons_zero, Env.get_cons_succ] at h1
          exact ⟨h1.1 he60, h1.2 hser_in⟩
      refine allWFPathsQ_caseOpt
        (fun _ => allWFPathsQ_ret ⟨trivial, fun _ _ _ h => (opt_none_ne_some h).elim⟩)
        (fun resSum hres_eq => ?_)
      refine allWFPathsQ_caseSum
        (fun _ _ => allWFPathsQ_ret ⟨trivial, fun _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
        (fun ⟨msgIdx, mo'⟩ hInr => ?_)
      dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hres_eq hInr
      obtain ⟨hidx60, hmo_len⟩ := hresOpt msgIdx mo' (hres_eq.trans (congrArg some hInr))
      refine allWFPathsQ_ite
        (fun _ => allWFPathsQ_ret ⟨trivial, fun _ _ _ h => (opt_none_ne_some h).elim⟩)
        (fun _ => allWFPathsQ_ret ⟨trivial, fun rsv' idx' pm' hOut => ?_⟩)
      dsimp only [cRecMsg, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        Env.get_cons_zero, Env.get_cons_succ, locRS_mb, Ty.denote] at hOut ⊢
      rcases hmo : mo' with _ | pm <;> rw [hmo] at hOut
      · rcases hrec0 : recE.eval ρ with _ | r0 <;> rw [hrec0] at hOut
        · exact (opt_none_ne_some hOut).elim
        · injection hOut with hOut; injection hOut with hOut
          rcases Prod.mk.inj hOut with ⟨rfl, hOut2⟩
          rcases Prod.mk.inj hOut2 with ⟨rfl, rfl⟩
          have hr0_len := hrec_len r0 hrec0
          unfold sessQueryMaxF8 at hr0_len
          exact ⟨fun _ h => (opt_none_ne_some h).elim, fun _ => hrsv_none, Nat.zero_le _, hidx60, by omega⟩
      · injection hOut with hOut; injection hOut with hOut
        rcases Prod.mk.inj hOut with ⟨rfl, hOut2⟩
        rcases Prod.mk.inj hOut2 with ⟨rfl, rfl⟩
        exact ⟨fun _ h => (opt_none_ne_some h).elim, fun _ => hrsv_none, Nat.zero_le _, hidx60, hmo_len pm hmo⟩

private theorem mbRevealC_genWFit [BitCodec Pt] [Inhabited Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    {m : ℕ} (_hm : m < q) {Γ'}
    (hE : Expr OO_mb Γ' (mbHsTy ℓ Pt))
    (ctxE : Expr OO_mb Γ' (cGsTy (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt))))
    (pE : Expr OO_mb Γ' .bool)
    (vpE : Expr OO_mb Γ' (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt)))
    (ρ : Env Γ') (P : Party)
    (_hh : True)
    (hvp : GenVpWFit locSS_mb locRS_mb (fun _ => True) m (vpE.eval ρ)) :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 2
      (fun res => True ∧
        ∀ ps, res.1 = some ps →
          sharedWF_f8 Pt ℓ w n q (.inr P) (some (ckaPsDec ps)))
      (((hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la :
        HooksC OO_mb IIM_mb (.base .γ) (.base .sig)
          (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt) (mbHsTy ℓ Pt)).reveal
        hE ctxE pE vpE).eval ρ) := by
    obtain ⟨htc_vp, hvs_vp, hnone_vp, hvr_vp, hsk_vp, _⟩ := hvp
    dsimp only [hooksFSMultiBucketAuthC, fsMultiBucketAuthRevealC]
    rw [eval_bind_ret]
    refine allWFPathsQ_ite
      (fun _ => allWFPathsQ_ret (c := 2) ⟨trivial, fun _ h => (opt_none_ne_some h).elim⟩)
      (fun _ => ?_)
    rw [eval_bind]
    refine allWFPathsQ_bind_20
      (P := fun p : Option (Option (RatchetSenderState (BitVec 256))) × _ =>
        ∀ ssReal, p.1 = some ssReal → ∀ ss, ssReal = some ss → ss.lastIndex < 2 ^ 60) ?_
      fun ⟨ssOptOpt, h1⟩ hssReal => ?_
    · refine allWFPathsQ_caseOpt
        (fun _ => allWFPathsQ_ret (c := 2) fun _ h _ hss => by
          injection h with h; subst h; exact (opt_none_ne_some hss).elim)
        (fun ssv hssv => ?_)
      dsimp only [vpVS, Expr.eval, Expr.v0, Env.get_cons_zero] at hssv
      refine allWFPathsQ_caseSum
        (fun ss hss_inl => allWFPathsQ_ret (c := 2) fun _ h ss' hss' => by
          dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hss_inl h
          injection h with h; rw [← h] at hss'; injection hss' with hss'; subst hss'
          have hle := hvs_vp ssv hssv ss (by rw [hss_inl])
          have : (2 ^ 32 : ℕ) < 2 ^ 60 := by decide
          omega)
        (fun sIdx _ => ?_)
      rw [eval_bind]
      refine AllWFPathsQ.mono (fun _ hx => hx) (by decide : 1 ≤ 2)
        (allWFPathsQ_bind_10 (multiFsQuery_cs _ _) fun csOpt hy => ?_)
      refine allWFPathsQ_caseOpt
        (fun _ => allWFPathsQ_ret fun _ h => (opt_none_ne_some h).elim)
        (fun ss hss_eq => allWFPathsQ_ret fun _ h ss' hss' => ?_)
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
        Env.get_cons_zero, Env.get_cons_succ] at hss_eq h
      injection h with h; rw [← h] at hss'; injection hss' with hss'; subst hss'
      exact hy ss hss_eq
    refine allWFPathsQ_caseOpt
      (fun _ => allWFPathsQ_ret ⟨trivial, fun _ h => (opt_none_ne_some h).elim⟩)
      (fun ssReal hssReal_eq => ?_)
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hssReal_eq
    have hss_bound := hssReal ssReal hssReal_eq
    dsimp only [fig8GenVpTy, vpTblTy, vpTy, mbSsvTy, mbRsvTy, Ty.denote] at htc_vp hvs_vp hnone_vp hvr_vp hsk_vp ssReal hss_bound
    rw [eval_bind]
    refine allWFPathsQ_bind_00
      (allWFPathsQ_noQuery_true iim_fwdU (wfMultiFs Pt ℓ n) _
        (by simp [rangeListBucketC, Comp.queries]) _)
      fun rng _ => ?_
    refine allWFPathsQ_ite
      (fun _ => allWFPathsQ_ret ⟨trivial, fun _ h => (opt_none_ne_some h).elim⟩)
      (fun _ => allWFPathsQ_ret ⟨trivial, fun ps hps => ?_⟩)
    dsimp only [realPartyE, vpMk, vpId, vpRoot, vpΓ, vpTcur, vpTcurNat, vpVR, unliftMultiBucketVRE,
      unliftMultiBucketEntryE, letE_eval, pair_eval,
      Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
      Env.get_cons_zero, Env.get_cons_succ] at hps
    injection hps with hps
    let f_unlift : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256)) :=
      fun idx =>
        match (vpE.eval ρ).2.2.2.1 idx with
        | none => none
        | some sumV =>
          match sumV with
          | .inl rs => some rs
          | .inr _ => none
    let vR_out : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256)) :=
      (rng.take (q + 1)).foldr
        (fun idx acc => Function.update acc idx (f_unlift idx))
        (fun _ => none)
    have hvR_eq : (ckaPsDec ps).vR = vR_out := by
      rw [← hps]
      funext ep
      dsimp only [ckaPsDec, vR_out, f_unlift]
      refine congrFun (congrArg (fun F => List.foldr F (fun _ => none) (rng.take (q + 1))) ?_) ep
      funext idx acc
      refine ite_eq_function_update_inst ?_
      cases (vpE.eval ρ).2.2.2.1 idx with
      | none => rfl
      | some sumV => cases sumV <;> rfl
    have htcur_eq : (ckaPsDec ps).tcur = (vpE.eval ρ).2.2.2.2.2.2 := by rw [← hps]; rfl
    have hvS_eq : (ckaPsDec ps).vS = ssReal := by rw [← hps]; rfl
    have hm_reach60 : (m + 1) * (maxForwardJumps + 1) < 2 ^ 60 := by
      have hle : (m + 1) * (maxForwardJumps + 1) ≤ (q + 1) * 25001 := by
        unfold maxForwardJumps; nlinarith
      have hq_lt : q + 1 < 2 ^ 32 := by omega
      have h25k : 25001 < 2 ^ 28 := by decide
      have hmul : (q + 1) * 25001 < 2 ^ 32 * 2 ^ 28 := Nat.mul_lt_mul'' hq_lt h25k
      omega
    refine sharedWF_f8_cr_of_skSum (qep := qep) hPtFixed hWin hℓ hW
      (by rw [htcur_eq]; omega)
      (by
        rw [htcur_eq]
        have : (2 ^ 32 : ℕ) < 2 ^ 60 := by decide
        omega)
      (fun ss hss => hss_bound ss (hvS_eq ▸ hss))
      (fun ep hep => ?_)
      (fun ep rs hrs => ?_)
      ?_
    · rw [htcur_eq] at hep
      rw [hvR_eq]
      dsimp only [vR_out]
      rcases foldr_update_none_or_apply f_unlift (rng.take (q + 1)) ep with h0 | hf
      · exact h0
      · rw [hf]; dsimp only [f_unlift]; rw [hnone_vp ep hep]
    · rw [hvR_eq] at hrs
      dsimp only [vR_out] at hrs
      rcases foldr_update_none_or_apply f_unlift (rng.take (q + 1)) ep with h0 | hf
      · rw [h0] at hrs; exact (opt_none_ne_some hrs).elim
      · rw [hf] at hrs
        dsimp only [f_unlift] at hrs
        rcases hvp_ep : (vpE.eval ρ).2.2.2.1 ep with _ | (rs_loc | _) <;> rw [hvp_ep] at hrs
        · exact (opt_none_ne_some hrs).elim
        · rcases Option.some.inj hrs.symm with rfl
          obtain ⟨hlast, hsk⟩ := hvr_vp ep (.inl rs) hvp_ep rs rfl
          have hm_reach60' : m * (maxForwardJumps + 1) < 2 ^ 60 :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ m)) hm_reach60
          exact ⟨lt_of_le_of_lt hlast hm_reach60',
            fun kv hkv => lt_of_le_of_lt (le_trans (hsk kv hkv) hlast) hm_reach60'⟩
        · exact (opt_none_ne_some hrs).elim
    · rw [hvR_eq, htcur_eq]
      have hle_vp :
          vrSkippedSum (vpE.eval ρ).2.2.2.2.2.2 vR_out ≤
          vrSkippedSum (vpE.eval ρ).2.2.2.2.2.2
            (fun ep => ((vpE.eval ρ).2.2.2.1 ep).bind locRS_mb) := by
        unfold vrSkippedSum
        refine sum_map_le_sum_map _ fun ep _ => ?_
        dsimp only [vR_out]
        rcases foldr_update_none_or_apply f_unlift (rng.take (q + 1)) ep with h0 | hf
        · rw [h0]; exact Nat.zero_le _
        · rw [hf]
          dsimp only [f_unlift]
          cases (vpE.eval ρ).2.2.2.1 ep with
          | none => dsimp only [Option.bind, locRS_mb]; omega
          | some innerSum =>
              cases innerSum <;> (dsimp only [Option.bind, locRS_mb]; omega)
      have hvp_sk : vrSkippedSum (vpE.eval ρ).2.2.2.2.2.2
          (fun ep => ((vpE.eval ρ).2.2.2.1 ep).bind locRS_mb) ≤ 350000 * (q + 2) := by
        unfold maxForwardJumps at hsk_vp; nlinarith
      exact hle_vp.trans hvp_sk

private theorem hooksFSMultiBucketAuthC_genWFit [BitCodec Pt] [Inhabited Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hB0 : B0 ≤ (q + 1) * (maxForwardJumps + 1))
    (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) :
    GenHooksCWFit (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := B0)
      (I' := IIM_mb)
      true (wfMultiFs Pt ℓ n) w n q locSS_mb locRS_mb
      (fun _ => True) (fun _ _ => True)
      (hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la) where
  hs_mono _ _ _ := trivial
  vpExtra_setVS _ := trivial
  vpExtra_setVR_same _ _ _ := trivial
  startSend_wf {_ Γ'} := mbStartSendC_genWFit (ℓ := ℓ) (n := n) (q := q) (Γ' := Γ')
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) qep_c gMain tL par la
  startRecv_wf {_ Γ'} := mbStartRecvC_genWFit (ℓ := ℓ) (n := n) (q := q) (Γ' := Γ')
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) qep_c gMain tL par la
  fsSend_wf {m} hm {Γ'} := mbFsSendC_genWFit (ℓ := ℓ) (n := n) (q := q) (m := m) (Γ' := Γ')
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) hPtFixed hq32 qep_c gMain tL par la hm
  fsRecv_wf {m} hm {Γ'} hE ctxE pE tE rsvE hdrE eE recE ρ hh hrsv hhdr60 he60 hser hrec := by
    refine AllWFPathsQ.mono ?_ le_rfl
      (mbFsRecvC_genWFit (ℓ := ℓ) (n := n) (q := q) (m := m) (Γ' := Γ')
        (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (lam := lam) (B0 := B0) hq32 hB0 qep_c gMain tL par la hm
        hE ctxE pE tE rsvE hdrE eE recE ρ hh hrsv hhdr60 he60 hser hrec)
    rintro ⟨out, h'⟩ ⟨hh', hout⟩
    refine ⟨hh', fun rsv' msgIdx pm hsome => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hout rsv' msgIdx pm hsome
    refine ⟨h1, h2, ?_, h4, h5⟩
    cases h1' : locRS_mb rsv' <;> cases h2' : locRS_mb (rsvE.eval ρ) <;>
      simp only [h1', h2'] at h3 ⊢ <;> exact h3
  commit_wf _ _ _ _ _ _ hh hnew :=
    allWFPathsQ_ret ⟨hh, fun _ h => by injection h with h; exact h ▸ hnew⟩
  reveal_wf {m} hm {Γ'} := mbRevealC_genWFit (ℓ := ℓ) (w := w) (n := n) (qep := qep) (q := q) (m := m) (Γ' := Γ')
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) hPtFixed hWin hℓ hq32 hW qep_c gMain tL par la hm

private theorem vrSkippedSum_zero_mb
    {v : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ}
    (h0 : ∀ rs, locRS_mb v = some rs → rs.skippedKeys.length = 0) :
    vrSkippedSum 0 (fun ep => (if ep = 0 then some v else none).bind locRS_mb) = 0 := by
  unfold vrSkippedSum
  have hr1 : List.range (0 + 1) = [0] := rfl
  rw [hr1, List.map_singleton, List.sum_singleton]
  simp only [↓reduceIte, Option.bind]
  cases hv : locRS_mb v with
  | none => rfl
  | some rs => exact h0 rs hv

private theorem initFSMultiBucketAuthEStateC_wfit [BitCodec Pt]
    (n q qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool) {Γ'}
    (bE : Expr OO_mb Γ' .bool) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 0
      (fun es => GenGsWFit locSS_mb locRS_mb (fun _ => True) n q q es.1)
      ((initFSMultiBucketAuthEStateC (q + 1) 1 qep_c gMain tL par bE :
        Comp OO_mb IIM_mb Γ'
          (esTy (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (mbSsvTy ℓ Pt) (mbRsvTy ℓ Pt))
            (mbHsTy ℓ Pt))).eval ρ) := by
  unfold initFSMultiBucketAuthEStateC
  rw [eval_bind_ret, eval_bind]
  refine allWFPathsQ_bind_00
    (allWFPathsQ_sample_true iim_fwdU (wfMultiFs Pt ℓ n) _ _ _)
    fun kr _ => ?_
  rw [eval_bind]
  refine allWFPathsQ_bind_00
    (allWFPathsQ_sample_true iim_fwdU (wfMultiFs Pt ℓ n) _ _ _)
    fun kc _ => ?_
  rw [eval_bind]
  refine allWFPathsQ_bind_00 (rootFSMultiBucketAuthC_noQuery (q + 1) 1 qep_c n tL par _ _ _ _ _ _)
    fun ⟨⟨σ, kVal, sid⟩, h1⟩ _ => allWFPathsQ_ret ?_
  dsimp only [GenGsWFit, GenVpWFit, esMk, cGsInitE, cGsMk, mkPartiesE, vpMk,
    ite_eval, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
    Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Env.get_cons_zero, Env.get_cons_succ, Ty.denote]
  rw [Nat.sub_self]
  refine ⟨⟨le_rfl, fun _ h => (opt_none_ne_some h).elim, ?_, ?_, ?_, trivial⟩,
    ⟨le_rfl, ?_, fun _ _ => rfl, fun _ _ h => (opt_none_ne_some h).elim, ?_, trivial⟩,
    le_rfl, le_rfl, le_rfl, le_rfl, fun _ hr => by cases hr⟩
  · intro ep hep
    have hne : ep ≠ 0 := by omega
    simp [hne]
  · intro ep rsv hrsv rs hrs
    by_cases he0 : ep = 0
    · simp only [he0, ↓reduceIte, Option.some.injEq] at hrsv
      subst hrsv
      dsimp only [locRS_mb] at hrs
      split at hrs; swap; · cases hrs
      injection hrs with hrs_eq; subst hrs_eq
      rename_i heq; split at heq <;> cases heq
      exact fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 _
    · simp only [he0, ↓reduceIte] at hrsv
      exact (opt_none_ne_some hrsv).elim
  · refine le_of_eq_of_le (vrSkippedSum_zero_mb fun rs hrs => ?_) (Nat.zero_le _)
    dsimp only [locRS_mb] at hrs
    split at hrs; swap; · cases hrs
    injection hrs with hrs_eq; subst hrs_eq
    rename_i heq; split at heq <;> cases heq
    exact fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 _
  · intro ssv hssv ss hss
    injection hssv with hssv; subst hssv
    dsimp only [locSS_mb] at hss
    split at hss; swap; · cases hss
    injection hss with hss_eq; subst hss_eq
    rename_i heq; split at heq <;> cases heq
    rw [fsAtomicB_initSender_lastIndex]
  · simp [vrSkippedSum]

attribute [local irreducible]
  vSendC deliverEC injectEC
  fsMultiBucketAuthStartSendC fsMultiBucketAuthStartRecvC
  fsMultiBucketAuthFsSendC fsMultiBucketAuthFsRecvC fsMultiBucketAuthRevealC
  initFSMultiBucketAuthEStateC

private theorem redFSAuthMultiBucketProg_step_wfit [BitCodec Pt] [Inhabited Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (qep_c : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (hHk : GenHooksCWFit (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := B0)
      (I' := IIM_mb) true (wfMultiFs Pt ℓ n) w n q locSS_mb locRS_mb
      (fun _ => True) (fun _ _ => True)
      (hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la))
    {k : ℕ} (hk : k < q) {tQ : (Fig8G Pt ℓ).Domain} (hqIn : fig8QIn Pt ℓ w n tQ)
    (st : ((redFSAuthMultiBucketProg (q + 1) B0 1 qep_c maxForwardJumps gMain la tL par :
      CostedReduction OO_mb IIM_mb (Fig8G Pt ℓ) _ .unit .unit .bool .bool).σ).denote)
    (hInv : GenGsWFit locSS_mb locRS_mb (fun _ => True) n q (k + 1) st.1.1) :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 2
      (fun p => sharedWF_f8 Pt ℓ w n q tQ
        ((prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).rdec tQ p.1) ∧
        GenGsWFit locSS_mb locRS_mb (fun _ => True) n q k p.2.1.1)
      (((redFSAuthMultiBucketProg (q + 1) B0 1 qep_c maxForwardJumps gMain la tL par :
        CostedReduction OO_mb IIM_mb (Fig8G Pt ℓ) _ .unit .unit .bool .bool).handle).eval
        (.cons st (.cons
          ((prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
            (BitVec 256) (BitVec 256) (BitVec 256)
            (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).qenc tQ) .nil))) := by
  dsimp only [redFSAuthMultiBucketProg] at st hInv ⊢
  have hInv0 := GenGsWFit.mono (Nat.le_succ k) hInv
  rw [eval_bind_ret]
  dsimp only [pair_eval, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
  rcases tQ with (((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
    rw [eval_bind_ret]
    apply AllWFPathsG.toQ
    refine gen_bucketAuth_tr_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk qep_c hk
      (stT := fsMultiBucketRedEsTy) Prod.fst ?_ ?_ ?_ ?_ ?_ ?_
    · exact hInv
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact fun _ => ⟨_, _, _, _, rfl⟩
    · exact fun _ _ => ⟨rfl, rfl⟩
    · refine fun _ _ _ _ => ⟨rfl, fun h1 h2 h3 h4 h5 h6 => ?_⟩
      refine gen_bucketAuth_tr_record_wfit hqIn hInv h1 h2 h3 h4 h5 h6 ?_ ?_ ?_ ?_ <;> rfl
  · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
    exact allWFPathsQ_ret (c := 2) ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
  · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
    rw [eval_bind]
    apply allWFPathsQ_bind_20
    · apply AllWFPathsG.toQ
      refine gen_deliverEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk (q + 1)
        (bucketAuthCfgEC 1 tL) hk hqIn _ _ _ ?_ trivial ?_
      · rfl
      · exact hInv
    · rintro ⟨_, _⟩ ⟨hout, _, hes'⟩; exact allWFPathsQ_ret (c := 0) ⟨hout, hes'⟩
  · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
    rw [eval_bind]
    apply allWFPathsQ_bind_20
    · apply AllWFPathsG.toQ
      refine gen_injectEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk (q + 1) 3 qep_c
        (bucketAuthCfgEC 1 tL) hk hqIn _ _ _ ?_ trivial ?_
      · rfl
      · exact hInv
    · rintro ⟨_, _⟩ ⟨hout, _, hes'⟩; exact allWFPathsQ_ret (c := 0) ⟨hout, hes'⟩
  · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
    apply AllWFPathsG.toQ
    refine gen_bucketAuth_cr_wfit hHk hk P (stT := fsMultiBucketRedEsTy) Prod.fst ?_ ?_ ?_ ?_ ?_
    · exact hInv
    · exact ⟨rfl, rfl⟩
    · rfl
    · exact fun _ => ⟨rfl, rfl⟩
    · exact fun _ _ => ⟨rfl, _, _, rfl, rfl⟩

end MultiBucketFSAuthProg

/-- Semantic `DslRedWFit` for `(fig8RedsInst ...).redFSAuth stage la j tL t` at `fig8QIn Pt ℓ w n`
(zero `Function.Injective encT` and zero index range restrictions). -/
theorem fig8RedsInst_redFSAuth_dslRedWFit {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
    (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep_c : ℕ)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redFSAuth stage la j tL t) := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let gMain := decide (j = 0)
  let par := decide (CryptoGames.Party.senderOf t == .A)
  let j_idx := (q + 1) * (t - CryptoGames.SM.Construction.healEpoch tL) + j
  let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8G Pt ℓ)
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool :=
    redFSAuthMultiBucketProg (q + 1) B0 1 qep_c maxForwardJumps gMain la tL par
  have hRedEq :
      (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redFSAuth stage la j tL t =
        compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j_idx qep_c (min (2 * q) (q + 2)) B0 R := rfl
  rw [hRedEq]
  have hHk := hooksFSMultiBucketAuthC_genWFit (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (qep := qep) (q := q)
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) (B0 := B0)
    hPtFixed hWin hℓ hq32 hW le_rfl qep_c gMain tL par la
  refine dslRedWFit_compileFsMultiAtomic hq32 C Dh encPt encT idOf lam
    stage la j_idx qep_c (min (2 * q) (q + 2)) B0 R
    (fun k st => GenGsWFit locSS_mb locRS_mb (fun _ => True) n q k st.1.1) ?_ ?_
  · dsimp only [R, redFSAuthMultiBucketProg]
    rw [eval_bind]
    refine allWFPathsQ_bind_00
      (initFSMultiBucketAuthEStateC_wfit (Pt := Pt) (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (idOf := idOf) (lam := lam) (B0 := B0) n q qep_c gMain tL par _ _)
      fun es hes => allWFPathsQ_ret
        (by dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero]; exact hes)
  · intro k hk tQ hqIn st hInv
    exact redFSAuthMultiBucketProg_step_wfit (Pt := Pt) (ℓ := ℓ) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) (B0 := B0)
      (qep := qep) hPtFixed hWin hℓ hq32 hW qep_c gMain la tL par hHk hk hqIn st hInv
end MultiSessionFSAuth


/-! ## 6. Full 10-Field `Fig8DslFitAt` Bundle and `Fig8Slice.congr_fig8` Closers -/

section Fig8SliceCongr

open _root_.CryptoVerification.E2E (Fig8AdvDF Fig8Maps SessionCostedReductions idsOf
  ratchetCostBudgetN v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open _root_.CryptoVerification.E2E.RAM (SessPrimArgs Fig8G FsG CkaG PrngG gameOf runAdv)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (Fig8CostedReds)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoGames.LibsignalSession (SignalMessageProtoCodec)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fig8DslMaps)
open Computational.Proofs.WordRAM.Session.Fig8Compile (Fig8RedParams compileFig8Reds fig8ToSessOps)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (fig8QOutBounds_clamped)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (Fig8UnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij fig8Sm_fwdU ckaWireBij
  ckaTarget_fwdU prngWireBij prngTarget_fwdU fsaeadHeaderWireBij fsaeadHeader_fwdU)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW WFits Fig8CongrW advEqW_true_iff)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (dsl_congrW compileFig8Adv_congrW_at)

/-- Semantic `DslRedWFit` across all 10 reductions of a `Fig8CostedReds` bundle at `fig8QIn Pt ℓ w n`. -/
structure Fig8DslFitAt {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {ℓ : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt}
    (w n q : ℕ) (R : Fig8CostedReds Dh encPt C codec ℓ encT idOf lam) : Prop where
  challSim : DslRedWFit (sharedWF_f8 Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
    R.challSim
  privRedB : ∀ i, DslRedWFit (sharedWF_f8 Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
    (R.privRedB i)
  redCKAAuth : ∀ tL, DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
    (R.redCKAAuth tL)
  redPRNGAuth : ∀ tL t, DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
    (R.redPRNGAuth tL t)
  redFSAuth : ∀ stage la j tL t,
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      (R.redFSAuth stage la j tL t)
  redCKAPriv : ∀ tL i, DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
    (R.redCKAPriv tL i)
  redCKAPrivU : ∀ tL i, DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
    (R.redCKAPrivU tL i)
  redPRNGPriv : ∀ tL i, DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
    (R.redPRNGPriv tL i)
  redFSPriv : ∀ i, DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
    (R.redFSPriv i)
  redFSPrivCoin : ∀ i,
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      (R.redFSPrivCoin i)

/-- Every field of `dummyFig8CostedReds` satisfies `DslRedWFit` unconditionally. -/
theorem dummyFig8CostedReds_dslFitAt {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
    (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) :
    Fig8DslFitAt w n q (dummyFig8CostedReds Dh encPt C codec ℓ encT idOf lam) where
  challSim := dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
  privRedB _ := dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
  redCKAAuth _ := dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
  redPRNGAuth _ _ := dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
  redFSAuth _ _ _ _ _ := dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
  redCKAPriv _ _ := dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
  redCKAPrivU _ _ := dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
  redPRNGPriv _ _ := dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
  redFSPriv _ := dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
  redFSPrivCoin _ := dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _

/-- Clamping preserves `Fig8DslFitAt`. -/
theorem clampFig8CostedReds_dslFitAt {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt}
    (qep_c : ℕ)
    {base dummy : Fig8CostedReds Dh encPt C codec ℓ encT idOf lam}
    (hb : Fig8DslFitAt w n q base) (hd : Fig8DslFitAt w n q dummy) :
    Fig8DslFitAt w n q (clampFig8CostedReds qep_c base dummy) where
  challSim := hb.challSim
  privRedB i := by dsimp only [clampFig8CostedReds]; split_ifs <;> [exact hb.privRedB i; exact hd.privRedB i]
  redCKAAuth tL := by dsimp only [clampFig8CostedReds]; split_ifs <;> [exact hb.redCKAAuth tL; exact hd.redCKAAuth tL]
  redPRNGAuth tL t := by dsimp only [clampFig8CostedReds]; split_ifs <;> [exact hb.redPRNGAuth tL t; exact hd.redPRNGAuth tL t]
  redFSAuth stage la j tL t := by
    dsimp only [clampFig8CostedReds]
    split_ifs <;> [exact hb.redFSAuth stage la j tL t; exact hd.redFSAuth stage la j tL t]
  redCKAPriv tL i := by dsimp only [clampFig8CostedReds]; split_ifs <;> [exact hb.redCKAPriv tL i; exact hd.redCKAPriv tL i]
  redCKAPrivU tL i := by dsimp only [clampFig8CostedReds]; split_ifs <;> [exact hb.redCKAPrivU tL i; exact hd.redCKAPrivU tL i]
  redPRNGPriv tL i := by dsimp only [clampFig8CostedReds]; split_ifs <;> [exact hb.redPRNGPriv tL i; exact hd.redPRNGPriv tL i]
  redFSPriv i := by dsimp only [clampFig8CostedReds]; split_ifs <;> [exact hb.redFSPriv i; exact hd.redFSPriv i]
  redFSPrivCoin i := by dsimp only [clampFig8CostedReds]; split_ifs <;> [exact hb.redFSPrivCoin i; exact hd.redFSPrivCoin i]

private theorem fig8RedsInst_challSim_dslRedWFit_at {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
    (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep_c : ℕ) :
    DslRedWFit (sharedWF_f8 Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).challSim := by
  dsimp only [fig8RedsInst]
  unfold compileSmAtomic
  refine dslRedWFit_guardRed_pos hℓ ?_
  refine dslRedWFit_compilePureAuxRed
    (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
    (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    _ (toDenSM ℓ Pt) (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (smOpMacro_eval ℓ Pt C Dh encPt encT idOf lam)
    (fun s z => .of_eq (smPureAuxBundle_samp_eval ℓ Pt C Dh encPt encT idOf lam s z))
    (fun g z => .of_eq (smPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam g z))
    (fig8AdaptQ_eval_sm ℓ Pt C Dh encPt encT lam)
    (fig8AdaptR_eval_sm ℓ Pt C Dh encPt encT lam)
    (sharedWF_f8_default ℓ w n q)
    (fun k v => MirrorBoundInv q k v)
    ?_ ?_
  · dsimp only [challSimProg]
    rw [simInitC_eval]
    refine (AllWFPaths.liftM_probComp (sharedWF_f8 Pt ℓ w n q) ($ᵗ Bool)
      (fun _ _ => trivial)).bind fun b _ => ?_
    refine AllWFPaths.pure ?_
    simp [MirrorBoundInv]
  · intro k hk t _ v hInv
    set st := mirrorDec v
    have hv : v = mirrorEnc st := (mirrorEnc_mirrorDec v).symm
    have hTrans : st.trans.length ≤ q := by
      have : st.trans.length + (k + 1) ≤ q := hInv.1; omega
    have hChall : st.chall.length ≤ q := by
      have : st.chall.length + (k + 1) ≤ q := hInv.2; omega
    have hInv0 : MirrorBoundInv (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Coins := BitVec 256) (RCoins := Unit) q k (mirrorEnc st) := by
      rw [← hv]; exact hInv.mono (Nat.le_succ k)
    rw [hv]
    rcases t with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
    · rw [show (((challSimProg _ _ _).impl (.inr (.inl (.inl (.inl (.inl (P, msg, r))))))).run (mirrorEnc st)) = _ from
        handlerImpl_simHandleC_tr q (2 + 1) qep_c none st P msg r]
      simp only [CryptoGames.SM.Thm1.simTransmit, StateT.run_bind, StateT.run_get,
        StateT.run_lift, bind_assoc, pure_bind, map_bind]
      refine (AllWFPaths.query_inr (sharedWF_f8 Pt ℓ w n q)
        (.inl (.inl (.inl (.inl (P, msg, r)))))).bind fun res hres => ?_
      rcases res with _ | ct
      · simp only [StateT.run_pure, map_pure, Prod.map]
        exact AllWFPaths.pure ⟨hres, hInv0⟩
      · rcases hep : st.epMgmt (2 + 1) qep_c P r.isSome with _ | s₁
        · simp only [StateT.run_pure, map_pure, Prod.map]
          exact AllWFPaths.pure ⟨hres, hInv0⟩
        · exact AllWFPaths.pure ⟨hres, mirrorBoundInv_record _ hInv hep⟩
    · rw [show (((challSimProg _ _ _).impl (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (mirrorEnc st)) = _ from
        handlerImpl_simHandleC_ch_none q (2 + 1) qep_c st P m₀ m₁ r]
      simp only [CryptoGames.SM.Thm1.simChall, StateT.run_bind, StateT.run_get, pure_bind]
      rcases hep : st.epMgmt (2 + 1) qep_c P r.isSome with _ | s₁
      · simp only [StateT.run_pure, map_pure, Prod.map]
        exact AllWFPaths.pure ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
      · dsimp only
        by_cases hsc : !(s₁.safeCh (2 + 1) P)
        · simp only [hsc, ↓reduceIte, StateT.run_pure, map_pure, Prod.map]
          exact AllWFPaths.pure ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte, CryptoGames.SM.Thm1.simSend,
            StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
          refine (AllWFPaths.query_inr (sharedWF_f8 Pt ℓ w n q)
            (.inl (.inl (.inl (.inl (P, if st.b then m₁ else m₀, r)))))).bind fun res hres => ?_
          rcases res with _ | ct
          · simp only [StateT.run_pure, map_pure, Prod.map]
            exact AllWFPaths.pure ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
          · exact AllWFPaths.pure ⟨sharedWF_f8_ch_of_tr hres, mirrorBoundInv_record _ hInv hep⟩
    · rw [show (((challSimProg _ _ _).impl (.inr (.inl (.inl (.inr (P, c)))))).run (mirrorEnc st)) = _ from
        handlerImpl_simHandleC_dl_trunc q (2 + 1) qep_c none rfl st P c hTrans hChall]
      refine (AllWFPaths.query_inr (sharedWF_f8 Pt ℓ w n q)
        (.inl (.inl (.inr (P, c))))).bind fun res hres => ?_
      rcases res with _ | (_ | ⟨t', i', m'⟩)
      · exact AllWFPaths.pure ⟨hres, hInv0⟩
      · exact AllWFPaths.pure ⟨hres, hInv0⟩
      · rcases htr : st.inTransit P.other c with _ | rec_
        · exact AllWFPaths.pure ⟨hres, hInv0⟩
        · refine AllWFPaths.pure ⟨?_, mirrorBoundInv_accept_take P rec_.pos hInv⟩
          split_ifs
          · exact sharedWF_f8_dl_erase_msg hPtFixed hWin hℓ hW hres
          · exact hres
    · rw [show (((challSimProg _ _ _).impl (.inr (.inl (.inr (P, c))))).run (mirrorEnc st)) = _ from
        handlerImpl_simHandleC_ij_trunc q (2 + 1) qep_c none st P c hTrans hChall]
      refine (AllWFPaths.query_inr (sharedWF_f8 Pt ℓ w n q)
        (.inl (.inr (P, c)))).bind fun res hres => ?_
      rcases res with _ | (_ | ⟨t', i', m'⟩)
      · exact AllWFPaths.pure ⟨hres, hInv0⟩
      · exact AllWFPaths.pure ⟨hres, hInv0⟩
      · exact AllWFPaths.pure ⟨hres, mirrorBoundInv_accept_take P ⟨P.other, t', i'⟩ hInv⟩
    · rw [show (((challSimProg _ _ _).impl (.inr (.inr P))).run (mirrorEnc st)) = _ from
        handlerImpl_simHandleC_cr q (2 + 1) qep_c none st P hTrans]
      simp only [CryptoGames.SM.Thm1.simCorr, StateT.run_bind, StateT.run_get, StateT.run_lift,
        bind_assoc, pure_bind, map_bind]
      refine (AllWFPaths.query_inr (sharedWF_f8 Pt ℓ w n q) (.inr P)).bind fun res hres => ?_
      rcases res with _ | stP
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        map_pure, Prod.map]
        exact AllWFPaths.pure ⟨hres, hInv0⟩
      · simp only [Option.isSome_some, ↓reduceIte]
        exact AllWFPaths.pure ⟨hres, mirrorBoundInv_afterCorr P hInv⟩

/-- Semantic `Fig8DslFitAt` across all 10 reductions of `fig8RedsInst` (at any epoch cap `qep_c`). -/
theorem fig8RedsInst_dslFitAt {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
    (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep_c : ℕ) :
    Fig8DslFitAt w n q (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q) where
  challSim := fig8RedsInst_challSim_dslRedWFit_at hPtFixed hWin hℓ hW Dh encPt C codec encT idOf lam qep_c
  privRedB i := fig8RedsInst_privRedB_dslRedWFit hPtFixed hWin hℓ hW Dh encPt C codec encT idOf lam qep_c i
  redCKAAuth tL := fig8RedsInst_redCKAAuth_dslRedWFit hPtFixed hWin hℓ hq32 hW Dh encPt C codec encT idOf lam qep_c tL
  redPRNGAuth tL t := fig8RedsInst_redPRNGAuth_dslRedWFit hPtFixed hWin hℓ hq32 hW Dh encPt C codec encT idOf lam qep_c tL t
  redFSAuth stage la j tL t :=
    fig8RedsInst_redFSAuth_dslRedWFit hPtFixed hWin hℓ hq32 hW Dh encPt C codec encT idOf lam qep_c stage la j tL t
  redCKAPriv tL i := fig8RedsInst_redCKAPriv_dslRedWFit hPtFixed hWin hℓ hq32 hW Dh encPt C codec encT idOf lam qep_c tL i
  redCKAPrivU tL i := fig8RedsInst_redCKAPrivU_dslRedWFit hPtFixed hWin hℓ hq32 hW Dh encPt C codec encT idOf lam qep_c tL i
  redPRNGPriv tL i := fig8RedsInst_redPRNGPriv_dslRedWFit hPtFixed hWin hℓ hq32 hW Dh encPt C codec encT idOf lam qep_c tL i
  redFSPriv i := fig8RedsInst_redFSPriv_dslRedWFit hPtFixed hWin hℓ hq32 hW Dh encPt C codec encT idOf lam qep_c i
  redFSPrivCoin i := fig8RedsInst_redFSPrivCoin_dslRedWFit hPtFixed hWin hℓ hq32 hW Dh encPt C codec encT idOf lam qep_c i

/-- **All 10 `Fig8` reductions of `(v1SessionRedsHaltedClamped ... lam qep q).fig8` satisfy
`DslRedWFit` at `fig8QIn Pt ℓ w n`** (zero `Function.Injective encT`). -/
theorem v1SessionRedsHaltedClamped_fig8_dslFitAt {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8DslFitAt w n q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact fig8RedsInst_dslFitAt hPtFixed hWin hℓ hq32 hW Dh encPt C protoSignalCodec encT (idsOf idA idB) lam (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    exact clampFig8CostedReds_dslFitAt _
      (fig8RedsInst_dslFitAt hPtFixed hWin hℓ hq32 hW Dh encPt C protoSignalCodec encT (idsOf idA idB) lam _)
      (dummyFig8CostedReds_dslFitAt ℓ w n q Dh encPt C protoSignalCodec encT (idsOf idA idB) lam)

/-- **Pure-DSL `Fig8CongrW` on `(dslMaps q R).fig8` (`(Fig8Slice.congr_fig8 ...).2`)** for
`R := v1SessionRedsHaltedClamped ... 0 qep q`. -/
theorem fig8_dslCongrW_clamped {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (wf : Crypto → ℕ → ℕ → WFits Pt ℓ)
    (hwf : ∀ C qep q, (wf C qep q).f8 = sharedWF_f8 Pt ℓ w n q ∧
      (wf C qep q).fs = sharedWF_fs Pt ℓ w n q)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    Fig8CongrW (wf C qep q) (sessionClassesAbs Pt ℓ w n q) (qep + 1) q (dslMaps q R).fig8 := by
  intro R
  obtain ⟨hf8, hfs⟩ := hwf C qep q
  have hFit := v1SessionRedsHaltedClamped_fig8_dslFitAt hPtFixed hWin hℓ hq32 hW
    C K idA idB Dh encPt encT decT 0
  have hQB := sessionClassesAbs_f8_isQueryBoundP (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (q := q)
  have hAG := sessionClassesAbs_f8_allGameQueries (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (q := q)
  refine
    { challSim := fun {_ X'} hX' hXX' => by
        rw [hf8] at hXX' ⊢
        exact dsl_congrW (I := withAtomicSmp (ReductionDsl.fig8SmIface ℓ Pt)) (fig8Sm_fwdU ℓ Pt)
          hFit.challSim (hQB X' hX') (hAG X' hX') hXX'
      privRedB := fun i _ {_ X'} hX' hXX' => by
        rw [hf8] at hXX' ⊢
        exact dsl_congrW (I := withAtomicSmp (ReductionDsl.fig8SmIface ℓ Pt)) (fig8Sm_fwdU ℓ Pt)
          (hFit.privRedB i) (hQB X' hX') (hAG X' hX') hXX'
      redCKAAuth := fun tL _ {_ X'} hX' hXX' => advEqW_true_iff.mp <| by
        rw [hf8] at hXX'
        exact dsl_congrW (I := withAtomicSmp (ReductionDsl.ckaTargetIface ℓ Pt)) (ckaTarget_fwdU ℓ Pt)
          (hFit.redCKAAuth tL) (hQB X' hX') (hAG X' hX') hXX'
      redPRNGAuth := fun tL _ t _ {_ X'} hX' hXX' => advEqW_true_iff.mp <| by
        rw [hf8] at hXX'
        exact dsl_congrW (I := withAtomicSmp (ReductionDsl.prngTargetIface ℓ Pt)) (prngTarget_fwdU ℓ Pt)
          (hFit.redPRNGAuth tL t) (hQB X' hX') (hAG X' hX') hXX'
      redFSAuth := fun tL _ t _ j _ stage la {_ X'} hX' hXX' => by
        rw [hf8] at hXX'; rw [hfs]
        exact dsl_congrW (I := withAtomicSmp (ReductionDsl.fsaeadHeaderIface ℓ Pt)) (fsaeadHeader_fwdU ℓ Pt)
          (hFit.redFSAuth stage la j tL t) (hQB X' hX') (hAG X' hX') hXX'
      redCKAPriv := fun i _ tL _ {_ X'} hX' hXX' => advEqW_true_iff.mp <| by
        rw [hf8] at hXX'
        exact dsl_congrW (I := withAtomicSmp (ReductionDsl.ckaTargetIface ℓ Pt)) (ckaTarget_fwdU ℓ Pt)
          (hFit.redCKAPriv tL i) (hQB X' hX') (hAG X' hX') hXX'
      redCKAPrivU := fun i _ tL _ {_ X'} hX' hXX' => advEqW_true_iff.mp <| by
        rw [hf8] at hXX'
        exact dsl_congrW (I := withAtomicSmp (ReductionDsl.ckaTargetIface ℓ Pt)) (ckaTarget_fwdU ℓ Pt)
          (hFit.redCKAPrivU tL i) (hQB X' hX') (hAG X' hX') hXX'
      redPRNGPriv := fun i _ tL _ {_ X'} hX' hXX' => advEqW_true_iff.mp <| by
        rw [hf8] at hXX'
        exact dsl_congrW (I := withAtomicSmp (ReductionDsl.prngTargetIface ℓ Pt)) (prngTarget_fwdU ℓ Pt)
          (hFit.redPRNGPriv tL i) (hQB X' hX') (hAG X' hX') hXX'
      redFSPriv := fun i _ {_ X'} hX' hXX' => by
        rw [hf8] at hXX'; rw [hfs]
        exact dsl_congrW (I := withAtomicSmp (ReductionDsl.fsaeadHeaderIface ℓ Pt)) (fsaeadHeader_fwdU ℓ Pt)
          (hFit.redFSPriv i) (hQB X' hX') (hAG X' hX') hXX'
      redFSPrivCoin := fun i _ {_ X'} hX' hXX' => by
        rw [hf8] at hXX'; rw [hfs]
        exact dsl_congrW (I := withAtomicSmp (ReductionDsl.fsaeadHeaderIface ℓ Pt)) (fsaeadHeader_fwdU ℓ Pt)
          (hFit.redFSPrivCoin i) (hQB X' hX') (hAG X' hX') hXX' }

/-- **Compiled `Fig8CongrW` on `(compileFig8Reds w R.fig8 P).toMaps` (`(Fig8Slice.congr_fig8 ...).1`)**
from `Fig8UnliftSimHoles` + `v1SessionRedsHaltedClamped_fig8_dslFitAt`. -/
theorem fig8_compiledCongrW_clamped {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (wf : Crypto → ℕ → ℕ → WFits Pt ℓ)
    (hwf : ∀ C qep q, (wf C qep q).f8 = sharedWF_f8 Pt ℓ w n q ∧
      (wf C qep q).fs = sharedWF_fs Pt ℓ w n q)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ)
    (P : Fig8RedParams ℓ Pt C K Dh encPt encT decT 0)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hs : Fig8UnliftSimHoles (wf C qep q) w q (qep + 1) (sessionClassesAbs Pt ℓ w n q).f8
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).fig8 P) :
    let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    Fig8CongrW (wf C qep q) (sessionClassesAbs Pt ℓ w n q) (qep + 1) q
      ((compileFig8Reds w R.fig8 P).toMaps
        (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q (qep + 1)) := by
  intro R
  obtain ⟨hf8, hfs⟩ := hwf C qep q
  have hFit := v1SessionRedsHaltedClamped_fig8_dslFitAt hPtFixed hWin hℓ hq32 hW
    C K idA idB Dh encPt encT decT 0
  have hB := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).2.1
  rcases hB with ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, _, _, _, _, _, _, _, _⟩
  have hQOut := fig8QOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q
  have hF80 : ∀ Z : Fig8Adv Pt ℓ,
      IsQueryBoundP Z (fun qy => qy.isRight = true) q → (qbClasses Pt ℓ 0 q).f8 Z := fun Z hZ =>
    hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  have hAG := sessionClassesAbs_f8_allGameQueries (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (q := q)
  dsimp only [compileFig8Reds, CryptoVerification.E2E.RAM.Fig8RAMReds.toMaps]
  refine
    { challSim := fun {_ X'} hX' hXX' =>
        compileFig8Adv_congrW_at (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt) _ w q q _
          (sessionClassesAbs Pt ℓ w n q).f8 P.challSim R.fig8.challSim hB1.1 hs.challSim
          (fun Z hZ => hQOut.challSim Z (hF80 Z hZ))
          (fig8QIn Pt ℓ w n) hAG (hf8.symm ▸ hFit.challSim) hX' hXX'
      privRedB := fun i hi {_ X'} hX' hXX' =>
        compileFig8Adv_congrW_at (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt) _ w q q _
          (sessionClassesAbs Pt ℓ w n q).f8 (P.privRedB i) (R.fig8.privRedB i) (hB2 i hi).1
          (hs.privRedB i hi) (fun Z hZ => hQOut.privRedB i hi Z (hF80 Z hZ))
          (fig8QIn Pt ℓ w n) hAG (hf8.symm ▸ hFit.privRedB i) hX' hXX'
      redCKAAuth := fun tL htL {_ X'} hX' hXX' => advEqW_true_iff.mp <|
        compileFig8Adv_congrW_at (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ w q _ _
          (sessionClassesAbs Pt ℓ w n q).f8 (P.redCKAAuth tL) (R.fig8.redCKAAuth tL) (hB3 tL htL).1
          (hs.redCKAAuth tL htL) (fun Z hZ => hQOut.redCKAAuth tL htL Z (hF80 Z hZ))
          (fig8QIn Pt ℓ w n) hAG (hf8.symm ▸ hFit.redCKAAuth tL) hX' hXX'
      redPRNGAuth := fun tL htL t ht {_ X'} hX' hXX' => advEqW_true_iff.mp <|
        compileFig8Adv_congrW_at (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) _ w q _ _
          (sessionClassesAbs Pt ℓ w n q).f8 (P.redPRNGAuth tL t) (R.fig8.redPRNGAuth tL t)
          (hB4 tL htL t ht).1 (hs.redPRNGAuth tL htL t ht)
          (fun Z hZ => hQOut.redPRNGAuth tL htL t ht Z (hF80 Z hZ))
          (fig8QIn Pt ℓ w n) hAG (hf8.symm ▸ hFit.redPRNGAuth tL t) hX' hXX'
      redFSAuth := fun tL htL t ht j hj stage la {_ X'} hX' hXX' =>
        compileFig8Adv_congrW_at (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) _ w q _ _
          (sessionClassesAbs Pt ℓ w n q).f8 (P.redFSAuth stage la j tL t)
          (R.fig8.redFSAuth stage la j tL t) (hB5 tL htL t ht j hj stage la).1
          (hs.redFSAuth tL htL t ht j hj stage la)
          (fun Z hZ => hQOut.redFSAuth tL htL t ht j hj stage la Z (hF80 Z hZ))
          (fig8QIn Pt ℓ w n) hAG (hfs.symm ▸ hf8.symm ▸ hFit.redFSAuth stage la j tL t) hX' hXX'
      redCKAPriv := fun i hi tL htL {_ X'} hX' hXX' => advEqW_true_iff.mp <|
        compileFig8Adv_congrW_at (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ w q _ _
          (sessionClassesAbs Pt ℓ w n q).f8 (P.redCKAPriv tL i) (R.fig8.redCKAPriv tL i)
          (hB6 i hi tL htL).1 (hs.redCKAPriv i hi tL htL)
          (fun Z hZ => hQOut.redCKAPriv i hi tL htL Z (hF80 Z hZ))
          (fig8QIn Pt ℓ w n) hAG (hf8.symm ▸ hFit.redCKAPriv tL i) hX' hXX'
      redCKAPrivU := fun i hi tL htL {_ X'} hX' hXX' => advEqW_true_iff.mp <|
        compileFig8Adv_congrW_at (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ w q _ _
          (sessionClassesAbs Pt ℓ w n q).f8 (P.redCKAPrivU tL i) (R.fig8.redCKAPrivU tL i)
          (hB7 i hi tL htL).1 (hs.redCKAPrivU i hi tL htL)
          (fun Z hZ => hQOut.redCKAPrivU i hi tL htL Z (hF80 Z hZ))
          (fig8QIn Pt ℓ w n) hAG (hf8.symm ▸ hFit.redCKAPrivU tL i) hX' hXX'
      redPRNGPriv := fun i hi tL htL {_ X'} hX' hXX' => advEqW_true_iff.mp <|
        compileFig8Adv_congrW_at (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) _ w q _ _
          (sessionClassesAbs Pt ℓ w n q).f8 (P.redPRNGPriv tL i) (R.fig8.redPRNGPriv tL i)
          (hB8 i hi tL htL).1 (hs.redPRNGPriv i hi tL htL)
          (fun Z hZ => hQOut.redPRNGPriv i hi tL htL Z (hF80 Z hZ))
          (fig8QIn Pt ℓ w n) hAG (hf8.symm ▸ hFit.redPRNGPriv tL i) hX' hXX'
      redFSPriv := fun i hi {_ X'} hX' hXX' =>
        compileFig8Adv_congrW_at (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) _ w q _ _
          (sessionClassesAbs Pt ℓ w n q).f8 (P.redFSPriv i) (R.fig8.redFSPriv i)
          (hB9 i hi).1 (hs.redFSPriv i hi)
          (fun Z hZ => hQOut.redFSPriv i hi Z (hF80 Z hZ))
          (fig8QIn Pt ℓ w n) hAG (hfs.symm ▸ hf8.symm ▸ hFit.redFSPriv i) hX' hXX'
      redFSPrivCoin := fun i hi {_ X'} hX' hXX' =>
        compileFig8Adv_congrW_at (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) _ w q _ _
          (sessionClassesAbs Pt ℓ w n q).f8 (P.redFSPrivCoin i) (R.fig8.redFSPrivCoin i)
          (hB10 i hi).1 (hs.redFSPrivCoin i hi)
          (fun Z hZ => hQOut.redFSPrivCoin i hi Z (hF80 Z hZ))
          (fig8QIn Pt ℓ w n) hAG (hfs.symm ▸ hf8.symm ▸ hFit.redFSPrivCoin i) hX' hXX' }

/-- **Combined `Fig8Slice.congr_fig8` closer** (both compiled `toMaps` and pure-DSL `dslMaps`) from
`sim_fig8`. -/
theorem fig8_slice_congrW_clamped {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (fig8P : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → Fig8RedParams ℓ Pt C K Dh encPt encT decT lam)
    (hSim : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      sessionWireMin ≤ n →
      ∀ (wf : Crypto → ℕ → ℕ → WFits Pt ℓ),
        (∀ C qep q, (wf C qep q).f8 = sharedWF_f8 Pt ℓ w n q ∧
          (wf C qep q).fs = sharedWF_fs Pt ℓ w n q) →
        ∀ C K idA idB Dh encPt encT decT qep q,
          ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
          RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
            Fig8UnliftSimHoles (wf C qep q) w q (qep + 1) (sessionClassesAbs Pt ℓ w n q).f8
              (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).fig8
              (fig8P C K idA idB Dh encPt encT decT 0 qep q)) :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ (wf : Crypto → ℕ → ℕ → WFits Pt ℓ),
      (∀ C qep q, (wf C qep q).f8 = sharedWF_f8 Pt ℓ w n q ∧
        (wf C qep q).fs = sharedWF_fs Pt ℓ w n q) →
      ∀ C K idA idB Dh encPt encT decT qep q,
        ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
        RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
          let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
          Fig8CongrW (wf C qep q) (sessionClassesAbs Pt ℓ w n q) (qep + 1) q
            ((compileFig8Reds w R.fig8 (fig8P C K idA idB Dh encPt encT decT 0 qep q)).toMaps
              (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q (qep + 1)) ∧
          Fig8CongrW (wf C qep q) (sessionClassesAbs Pt ℓ w n q) (qep + 1) q
            (dslMaps q R).fig8 :=
  fun hLaw hPtFixed hnMin wf hwf C K idA idB Dh encPt encT decT qep q hℓ hq32 hW =>
    ⟨fig8_compiledCongrW_clamped hPtFixed hWin wf hwf C K idA idB Dh encPt encT decT qep q
        (fig8P C K idA idB Dh encPt encT decT 0 qep q) hℓ hq32 hW
        (hSim hLaw hPtFixed hnMin wf hwf C K idA idB Dh encPt encT decT qep q hℓ hq32 hW),
      fig8_dslCongrW_clamped hPtFixed hWin wf hwf C K idA idB Dh encPt encT decT qep q hℓ hq32 hW⟩

end Fig8SliceCongr

end Computational.Proofs.WordRAM.Session.Fig8WFitProofs

