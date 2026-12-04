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
  prngBucketAuthStage2RedEsTy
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

namespace Computational.Proofs.WordRAM.Session.Fig8WFitPrivFS

local macro "ewf " e:term : tactic => `(tactic| (
  dsimp only [esMk, esG, esH, esSetG, esSetH, esSetAbort, cGsSt, cRecPos,
    vpMk, vpId, vpRoot, vpVR, vpTcurNat, vpTcur, fsHsSetSCorr, fsHsSetExt, fsHsMk,
    fsHsCache, fsHsExt, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    Env.get_cons_zero, Env.get_cons_succ];
  exact $e))

abbrev CkaHdrT (ℓ : ℕ) (Pt : Type) :=
  ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev CkaHdrCtT (ℓ : ℕ) (Pt : Type) :=
  ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev CkaPsT (ℓ : ℕ) (Pt : Type) :=
  ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev CkaSmRT (ℓ : ℕ) (Pt : Type) :=
  ckaSMR (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev CkaSmCd (ℓ : ℕ) (Pt : Type) :=
  ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev PrngSmCd (ℓ : ℕ) (Pt : Type) :=
  prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev CkaIf (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

abbrev PrngIf (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

abbrev FsHdrIf (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

section LocalFsAndEngineWFit

theorem fig8AnsBack_ij_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ} {P : Party} {c : Fig8C Pt}
    {x : ((fig8SmIface ℓ Pt).dom .ij).denote}
    (h : ((.inl (.inr (P, c))) : (Fig8G Pt ℓ).Domain) = fig8ToQ ℓ Pt .ij x)
    (res : (Fig8G Pt ℓ).Range (.inl (.inr (P, c)))) :
    fig8AnsBack ℓ Pt .ij x (h ▸ res) =
      Option.map (smRrEnc (msgT := .prod lpubT ReductionDsl.PlainT) fun (pub, m) => (lpubV pub, m)) res :=
  congrArg _ (eq_of_heq (fig8Range_eqRec_eq h res))

theorem fig8AnsBack_cr_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ} {P : Party}
    {x : ((fig8SmIface ℓ Pt).dom .cr).denote}
    (h : ((.inr P) : (Fig8G Pt ℓ).Domain) = fig8ToQ ℓ Pt .cr x)
    (res : (Fig8G Pt ℓ).Range (.inr P)) :
    fig8AnsBack ℓ Pt .cr x (h ▸ res) = Option.map fig8StV res :=
  congrArg (Option.map fig8StV) (eq_of_heq (fig8Range_eqRec_eq h res))

section SharedWFF8Ctors
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
  (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
include qep hPtFixed hWin hℓ hW

theorem sharedWF_f8_tr_some {P : Party} {pm : LibsignalMsgPublicPart × Plain ℓ}
    {r : Option (BitVec 256)} {hdr : Header Pt} {idx : ℕ} {ct : LibsignalCiphertextWithSalt32}
    (hhdr : hdr.1 < 2 ^ 60) (hidx : idx < 2 ^ 60)
    (hlen : (BitCodec.encode (some (hdr, (idx, ct)))).length ≤ fig8AnsCap ℓ q n .tr) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inl (P, pm, r))))) (some (hdr, (idx, ct))) := by
  refine sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ hlen
    (fun _ _ ht => by cases ht) (fun g x hEq => ?_)
  cases g with
  | tr => rw [fig8AnsBack_tr_eq hEq _]; rcases hdr with ⟨ep, T?⟩; cases T? <;> exact ⟨⟨hhdr, trivial⟩, hidx, ⟨trivial, trivial⟩, trivial⟩
  | _ => cases hEq

theorem sharedWF_f8_ch_some {P : Party} {m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ}
    {r : Option (BitVec 256)} {hdr : Header Pt} {idx : ℕ} {ct : LibsignalCiphertextWithSalt32}
    (hhdr : hdr.1 < 2 ^ 60) (hidx : idx < 2 ^ 60)
    (hlen : (BitCodec.encode (some (hdr, (idx, ct)))).length ≤ fig8AnsCap ℓ q n .ch) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))) (some (hdr, (idx, ct))) := by
  refine sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ hlen
    (fun _ _ ht => by cases ht) (fun g x hEq => ?_)
  cases g with
  | ch => rw [fig8AnsBack_ch_eq hEq _]; rcases hdr with ⟨ep, T?⟩; cases T? <;> exact ⟨⟨hhdr, trivial⟩, hidx, ⟨trivial, trivial⟩, trivial⟩
  | _ => cases hEq

theorem sharedWF_f8_dl_rejected (P : Party) (c : Fig8C Pt) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inr (P, c)))) (some .rejected) := by
  refine sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ ?_
    (fun _ _ ht => by cases ht) (fun g x hEq => ?_)
  · change (BitCodec.encode (some (none : Option (ℕ × ℕ × Option (LibsignalMsgPublicPart × Plain ℓ))))).length ≤ _
    rw [encode_option_some_len, encode_option_none_len]; dsimp only [fig8AnsCap, fig8OfQ]; omega
  · cases g with | dl => rw [fig8AnsBack_dl_eq hEq _]; trivial | _ => cases hEq

theorem sharedWF_f8_ij_rejected (P : Party) (c : Fig8C Pt) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inr (P, c))) (some .rejected) := by
  refine sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ ?_
    (fun _ _ ht => by cases ht) (fun g x hEq => ?_)
  · change (BitCodec.encode (some (none : Option (ℕ × ℕ × Option (LibsignalMsgPublicPart × Plain ℓ))))).length ≤ _
    rw [encode_option_some_len, encode_option_none_len]; dsimp only [fig8AnsCap, fig8OfQ]; omega
  · cases g with | ij => rw [fig8AnsBack_ij_eq hEq _]; trivial | _ => cases hEq

theorem sharedWF_f8_dl_accepted {P : Party} {c : Fig8C Pt} {t' i' : ℕ}
    {m? : Option (LibsignalMsgPublicPart × Plain ℓ)} (ht' : t' < 2 ^ 60) (hi' : i' < 2 ^ 60)
    (hlen : (BitCodec.encode (some (RecvResult.accepted t' i' m?))).length ≤ fig8AnsCap ℓ q n .dl) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inr (P, c)))) (some (.accepted t' i' m?)) := by
  refine sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ hlen
    (fun _ _ ht => by cases ht) (fun g x hEq => ?_)
  cases g with
  | dl =>
      rw [fig8AnsBack_dl_eq hEq _]; dsimp only [Option.map, smRrEnc, NatLeavesLt]
      refine ⟨ht', hi', ?_⟩
      rcases m? with _ | ⟨pub, _⟩ <;> [trivial; exact ⟨⟨trivial, trivial, trivial, by dsimp only [lpubV]; cases pub.addrs <;> trivial⟩, trivial⟩]
  | _ => cases hEq

theorem sharedWF_f8_ij_accepted {P : Party} {c : Fig8C Pt} {t' i' : ℕ}
    {m? : Option (LibsignalMsgPublicPart × Plain ℓ)} (ht' : t' < 2 ^ 60) (hi' : i' < 2 ^ 60)
    (hlen : (BitCodec.encode (some (RecvResult.accepted t' i' m?))).length ≤ fig8AnsCap ℓ q n .ij) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inr (P, c))) (some (.accepted t' i' m?)) := by
  refine sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ hlen
    (fun _ _ ht => by cases ht) (fun g x hEq => ?_)
  cases g with
  | ij =>
      rw [fig8AnsBack_ij_eq hEq _]; dsimp only [Option.map, smRrEnc, NatLeavesLt]
      refine ⟨ht', hi', ?_⟩
      rcases m? with _ | ⟨pub, _⟩ <;> [trivial; exact ⟨⟨trivial, trivial, trivial, by dsimp only [lpubV]; cases pub.addrs <;> trivial⟩, trivial⟩]
  | _ => cases hEq

end SharedWFF8Ctors
/-- Total number of skipped keys across epochs `0 … tc` in receiver table `vr`. -/
@[expose] def vrSkippedSum (tc : ℕ)
    (vr : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256))) : ℕ :=
  ((List.range (tc + 1)).map fun ep =>
    match vr ep with
    | none => 0
    | some rs => rs.skippedKeys.length).sum

theorem encode_skippedKeys_len_le :
    ∀ (sk : List (ℕ × BitVec 256)),
      (∀ kv ∈ sk, kv.1 < 2 ^ 60) →
      (BitCodec.encode sk).length ≤ 1 + 381 * sk.length
  | [], _ => by change [false].length ≤ _; simp
  | (idx, mk) :: rest, h => by
      have hidx : (BitCodec.encode idx).length ≤ 124 :=
        encode_nat_len_le_124_of_lt_two_pow_60 (h (idx, mk) List.mem_cons_self)
      have ih := encode_skippedKeys_len_le rest (fun kv hkv => h kv (List.mem_cons_of_mem _ hkv))
      change (true :: (BitCodec.encode (idx, mk) ++ BitCodec.encode rest)).length ≤
        1 + 381 * (rest.length + 1)
      simp only [List.length_cons, List.length_append]
      rw [encode_prod_len (p := (idx, mk))]
      dsimp only
      rw [encode_bitvec_len]
      omega

theorem encode_skippedKeys_len_lower :
    ∀ (sk : List (ℕ × BitVec 256)),
      258 * sk.length ≤ (BitCodec.encode sk).length
  | [] => by simp [BitCodec.encode]
  | (idx, mk) :: rest => by
      have ih := encode_skippedKeys_len_lower rest
      change 258 * (rest.length + 1) ≤
        (true :: (BitCodec.encode (idx, mk) ++ BitCodec.encode rest)).length
      simp only [List.length_cons, List.length_append]
      rw [encode_prod_len (p := (idx, mk))]
      dsimp only
      rw [encode_nat_length_eq, encode_bitvec_len]
      omega

theorem encode_vrList_len_le :
    ∀ (idxs : List ℕ) (vr : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256))),
      (∀ ep ∈ idxs, ∀ rs, vr ep = some rs →
        rs.lastIndex < 2 ^ 60 ∧ ∀ kv ∈ rs.skippedKeys, kv.1 < 2 ^ 60) →
      (BitCodec.encode (idxs.map vr)).length ≤
        1 + 383 * idxs.length +
          381 * (idxs.map fun ep =>
            match vr ep with
            | none => 0
            | some rs => rs.skippedKeys.length).sum
  | [], _, _ => by change [false].length ≤ _; simp
  | ep :: rest, vr, h => by
      have ih := encode_vrList_len_le rest vr (fun e he => h e (List.mem_cons_of_mem _ he))
      change (true :: (BitCodec.encode (vr ep) ++ BitCodec.encode (rest.map vr))).length ≤ _
      simp only [List.length_cons, List.length_append, List.map_cons, List.sum_cons]
      rcases hvr : vr ep with _ | rs
      · rw [encode_option_none_len]; omega
      · obtain ⟨hlast, hsk⟩ := h ep List.mem_cons_self rs hvr
        have hl := encode_nat_len_le_124_of_lt_two_pow_60 hlast
        have hs := encode_skippedKeys_len_le rs.skippedKeys hsk
        rw [encode_option_some_len]
        have hrs0 : BitCodec.encode rs =
            BitCodec.encode (rs.chainKey, rs.lastIndex, rs.skippedKeys) := rfl
        rw [hrs0, encode_prod_len, encode_prod_len]
        dsimp only
        rw [encode_bitvec_len]
        omega

/-- Master `.cr` constructor for `sharedWF_f8`: whenever `s.tcur ≤ q + 1`, all `.nat` leaves are
`< 2 ^ 60`, `s.vR ep = none` for `ep > s.tcur`, and `vrSkippedSum s.tcur s.vR ≤ 350000 * (q + 2)`,
`some s` satisfies `sharedWF_f8 Pt ℓ w n q (.inr P)`. -/
theorem sharedWF_f8_cr_of_skSum {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {P : Party} {s : Fig8St Pt}
    (htcur_q : s.tcur ≤ q + 1)
    (htcur_60 : s.tcur < 2 ^ 60)
    (hvs : ∀ ss, s.vS = some ss → ss.lastIndex < 2 ^ 60)
    (hcr : ∀ ep > s.tcur, s.vR ep = none)
    (hvr : ∀ ep rs, s.vR ep = some rs →
      rs.lastIndex < 2 ^ 60 ∧ ∀ kv ∈ rs.skippedKeys, kv.1 < 2 ^ 60)
    (hskSum : vrSkippedSum s.tcur s.vR ≤ 350000 * (q + 2)) :
    sharedWF_f8 Pt ℓ w n q (.inr P) (some s) := by
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtFixed
  refine sharedWF_f8_of_len_and_nats (qep := qep) ⟨kPt, hkPt512, hkPt⟩ hWin hℓ hW (.inr P) (some s)
    ?_ (fun _ s' ht hs' => by cases ht; cases hs'; exact hcr) (fun g x hEq => ?_)
  · change (BitCodec.encode (some s)).length ≤ fig8AnsCap ℓ q n .cr
    rw [encode_option_some_len]
    have hs0 : BitCodec.encode s =
        BitCodec.encode (s.id, s.root, s.vS,
          (List.range (s.tcur + 1)).map s.vR, s.γ, s.curCkaMsg, s.tcur) := rfl
    rw [hs0, encode_prod_len, encode_prod_len, encode_prod_len,
      encode_prod_len, encode_prod_len, encode_prod_len]
    dsimp only
    rw [encode_party_len, encode_bitvec_len]
    have hvS_len : (BitCodec.encode s.vS).length ≤ 381 := by
      rcases hv : s.vS with _ | ss
      · rw [encode_option_none_len]; omega
      · have hss := encode_nat_len_le_124_of_lt_two_pow_60 (hvs ss hv)
        rw [encode_option_some_len]
        have hss0 : BitCodec.encode ss = BitCodec.encode (ss.chainKey, ss.lastIndex) := rfl
        rw [hss0, encode_prod_len]; dsimp only; rw [encode_bitvec_len]; omega
    have hvR_len : (BitCodec.encode ((List.range (s.tcur + 1)).map s.vR)).length ≤
        1 + 383 * (q + 2) + 381 * (350000 * (q + 2)) := by
      have h1 := encode_vrList_len_le (List.range (s.tcur + 1)) s.vR
        (fun ep _ rs hrs => hvr ep rs hrs)
      rw [List.length_range] at h1
      unfold vrSkippedSum at hskSum
      nlinarith
    have hγ_len : (BitCodec.encode s.γ).length ≤ 513 := by
      rcases s.γ with pt | bv
      · change (BitCodec.encode (Sum.inl pt : Pt ⊕ BitVec 256)).length ≤ 513
        rw [encode_sum_inl_len, hkPt pt]; omega
      · change (BitCodec.encode (Sum.inr bv : Pt ⊕ BitVec 256)).length ≤ 513
        rw [encode_sum_inr_len, encode_bitvec_len]; omega
    have hcur_len : (BitCodec.encode s.curCkaMsg).length ≤ 513 := by
      rcases s.curCkaMsg with _ | pt
      · rw [encode_option_none_len]; omega
      · rw [encode_option_some_len, hkPt pt]; omega
    have htcur_len := encode_nat_len_le_124_of_lt_two_pow_60 htcur_60
    dsimp only [fig8AnsCap]
    have h28 : 134000000 ≤ (2 ^ 28 : ℕ) := by decide
    nlinarith
  · cases g with
    | cr =>
        rw [fig8AnsBack_cr_eq hEq _]
        dsimp only [Option.map, fig8StV, NatLeavesLt]
        refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, htcur_60⟩
        · rcases hv : s.vS with _ | ss
          · trivial
          · exact ⟨trivial, hvs ss hv⟩
        · intro ep
          rcases hre : s.vR ep with _ | rs
          · trivial
          · obtain ⟨hl, hsk⟩ := hvr ep rs hre
            exact ⟨trivial, hl, fun kv hkv => ⟨hsk kv hkv, trivial⟩⟩
        · cases s.γ <;> trivial
        · cases s.curCkaMsg <;> trivial
    | _ => cases hEq

/-- Every `aeadAtomicEnc` ciphertext has `ser.length ≤ 2 * ℓ + 768`. -/
theorem aeadAtomicEnc_ser_len_le {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (seed : BitVec 256)
    (a : (ℕ × Header Pt) × LibsignalMsgPublicPart) (m : Plain ℓ) :
    ((aeadAtomicEnc C ℓ encT idOf seed a m).1.1).length ≤ 2 * ℓ + 768 := by
  unfold aeadAtomicEnc; dsimp only
  refine (List.length_take_le' _ _).trans ((List.length_take_le _ _).trans ?_)
  omega

/-- Any `(hdr, (idx, ct))` with `hdr.1 < 2 ^ 60`, `idx < 2 ^ 60`, and `ct.1.1.length ≤ 2 * ℓ + 768`
encodes in `≤ 18 * ℓ + 2 ^ 18` bits (hence fits in both `fig8AnsCap .tr` and `fig8AnsCap .ch`). -/
theorem encode_hdr_ct_short_le {Pt : Type} [BitCodec Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ℓ : ℕ} {hdr : Header Pt} {idx : ℕ} {ct : LibsignalCiphertextWithSalt32}
    (hhdr : hdr.1 < 2 ^ 60) (hidx : idx < 2 ^ 60)
    (hser : ct.1.1.length ≤ 2 * ℓ + 768) :
    (BitCodec.encode (some (hdr, (idx, ct)))).length ≤ 18 * ℓ + 2 ^ 18 := by
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtFixed
  rcases hdr with ⟨ep, T?⟩
  rcases ct with ⟨⟨ser, tag⟩, salt⟩
  have hep : (BitCodec.encode ep).length ≤ 124 := encode_nat_len_le_124_of_lt_two_pow_60 hhdr
  have hi : (BitCodec.encode idx).length ≤ 124 := encode_nat_len_le_124_of_lt_two_pow_60 hidx
  have hT : (BitCodec.encode T?).length ≤ 513 := by
    rcases T? with _ | pt
    · rw [encode_option_none_len]; omega
    · rw [encode_option_some_len, hkPt pt]; omega
  rw [encode_option_some_len, encode_prod_len, encode_prod_len, encode_prod_len,
    encode_prod_len, encode_prod_len]
  dsimp only at hser ⊢
  rw [encode_bv8_list_len, encode_bitvec_len, encode_salt32_len]
  omega

theorem short_ct_le_fig8AnsCap_tr {ℓ q n : ℕ} :
    18 * ℓ + 2 ^ 18 ≤ fig8AnsCap ℓ q n .tr := by
  dsimp only [fig8AnsCap]; omega

theorem short_ct_le_fig8AnsCap_ch {ℓ q n : ℕ} :
    18 * ℓ + 2 ^ 18 ≤ fig8AnsCap ℓ q n .ch := by
  dsimp only [fig8AnsCap]; omega

/-- Local `fsAtomicB.receive` fit properties: step-indexed `RSReach`, `+ maxForwardJumps` skipped-key
growth, and message encoding bound `≤ 9 * wsc.1.1.length + 8 * ℓ + 291`. -/
theorem fsAtomicB_receive_wfit {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B0 m : ℕ)
    {v v' : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {hdr : Header Pt} {cIdx : ℕ} {wsc : LibsignalCiphertextWithSalt32}
    {rawIdx : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (hv : RSReach maxForwardJumps m v)
    (hrec : (fsAtomicB C ℓ encT idOf B0).receive v hdr (cIdx, wsc) = some (v', rawIdx, pm)) :
    rawIdx ≤ (m + 1) * (maxForwardJumps + 1) ∧
      RSReach maxForwardJumps (m + 1) v' ∧
      v'.skippedKeys.length ≤ v.skippedKeys.length + maxForwardJumps ∧
      (BitCodec.encode pm).length ≤ 9 * wsc.1.1.length + 8 * ℓ + 291 := by
  obtain ⟨hraw, hrs'⟩ := fsAtomicB_receive_rsReach C ℓ encT idOf B0 m hv hrec
  refine ⟨hraw, hrs', ?_, ?_⟩
  · dsimp only [fsAtomicB, fsAtomic, fromAEADPRG] at hrec
    have htake : (v.skippedKeys.take B0).length ≤ v.skippedKeys.length := List.length_take_le' _ _
    rcases hlk : (v.skippedKeys.take B0).lookup cIdx with _ | key
    · rw [hlk] at hrec
      split_ifs at hrec with hbad
      have hnot := not_or.mp hbad
      rcases hdec : ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)).dec
          ((lChainPRG C.F (cIdx - 1)).gen
            (skipKeys (lChainPRG C.F) (cIdx - v.lastIndex - 1) v.chainKey v.lastIndex
              (v.skippedKeys.take B0)).1).2
          (cIdx, hdr) wsc with _ | m'
      · rw [hdec] at hrec; cases hrec
      · rw [hdec] at hrec
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
        obtain ⟨rfl, -, -⟩ := hrec
        dsimp only
        rw [Computational.Proofs.ReductionDsl.Fig8Atomic.skipKeys_length]
        omega
    · rw [hlk] at hrec; dsimp only at hrec
      rcases hdec : ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)).dec
          key (cIdx, hdr) wsc with _ | m'
      · rw [hdec] at hrec; cases hrec
      · rw [hdec] at hrec
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
        obtain ⟨rfl, -, -⟩ := hrec
        exact ((List.length_filter_le _ _).trans htake).trans (Nat.le_add_right _ _)
  · have hpub : lPubOf protoSignalCodec wsc = some pm.1 := by
      dsimp only [fsAtomicB, fsAtomic, fromAEADPRG, CryptoGames.AEADScheme.movePubPartToAD] at hrec
      rcases hlk : (v.skippedKeys.take B0).lookup cIdx with _ | key <;>
        rw [hlk] at hrec <;> dsimp only at hrec
      · split_ifs at hrec
        rcases hlp : lPubOf protoSignalCodec wsc with _ | pub <;>
          rw [hlp] at hrec <;> dsimp only at hrec
        · cases hrec
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hrec
          obtain ⟨_, ⟨_, _, rfl⟩, _, _, rfl⟩ := hrec
          rfl
      · rcases hlp : lPubOf protoSignalCodec wsc with _ | pub <;>
          rw [hlp] at hrec <;> dsimp only at hrec
        · cases hrec
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hrec
          obtain ⟨_, ⟨_, _, rfl⟩, _, _, rfl⟩ := hrec
          rfl
    have h1 := lPubOf_protoSignalCodec_encode_le hpub
    rw [encode_prod_len (p := pm), encode_plain_len]
    omega

theorem vrSkippedSum_succ_of_none {tc : ℕ}
    {vr : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hnone : vr (tc + 1) = none) :
    vrSkippedSum (tc + 1) vr = vrSkippedSum tc vr := by
  unfold vrSkippedSum
  rw [List.range_succ, List.map_append, List.sum_append]
  simp [hnone]

theorem liftP_congr {ι : Type} {T : OracleSpec.{0, 0} ι} {S₁' S₂' : Sig}
    (I₂ : Iface S₂' T) (I₁ : Iface S₁' T) (hFwdU : ∀ n, I₂.fwdU n = I₁.fwdU n)
    {α : Type} (p : ProbComp α) : I₂.liftP p = I₁.liftP p := by
  unfold Iface.liftP
  rw [funext hFwdU]

theorem ckaPureAuxBundle_samp_querySubsumes (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (s : CKASamp)
    (z : ((CkaIf ℓ Pt).smp.sDom s).denote) :
    QuerySubsumes
      (((ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro s).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)))
      (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((CkaIf ℓ Pt).smp.sTy s) <$>
        (CkaIf ℓ Pt).liftP ((CkaIf ℓ Pt).smp.samp s z)) := by
  cases s with
  | bit | i => exact QuerySubsumes.of_eq ((liftP_congr (ckaTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm)
  | kr | kc | ccoins | k => exact querySubsumes_liftP_of_support_subset (ckaTargetIface ℓ Pt) (CkaIf ℓ Pt) (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp)

theorem prngPureAuxBundle_samp_querySubsumes (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (s : CKASamp)
    (z : ((PrngIf ℓ Pt).smp.sDom s).denote) :
    QuerySubsumes
      (((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro s).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)))
      (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((PrngIf ℓ Pt).smp.sTy s) <$>
        (PrngIf ℓ Pt).liftP ((PrngIf ℓ Pt).smp.samp s z)) := by
  cases s with
  | bit | i => exact QuerySubsumes.of_eq ((liftP_congr (prngTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm)
  | kr | kc | ccoins | k => exact querySubsumes_liftP_of_support_subset (prngTargetIface ℓ Pt) (PrngIf ℓ Pt) (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp)

section CompileAtomicWFit
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n q qF B0 : ℕ} (hℓ : ℓ < 10 ^ 6)
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
  {Q_in : (Fig8G Pt ℓ).Domain → Prop}
include hℓ

theorem dslRedWFit_compileCkaAtomic {WF_W : ∀ t : (CkaG Pt).Domain, (CkaG Pt).Range t → Prop}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (CkaIf ℓ Pt)
      (Fig8G Pt ℓ) (CkaSmCd ℓ Pt) .unit .unit .bool .bool)
    (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPaths WF_W (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k < qF, ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPaths WF_W (fun p => sharedWF_f8 Pt ℓ w n q t p.1 ∧ InvR k p.2) ((R.impl (.inr t)).run s₁)) :
    DslRedWFit WF_W (sharedWF_f8 Pt ℓ w n q) Q_in qF (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  dslRedWFit_guardRed_pos hℓ (dslRedWFit_compilePureAuxRed
    (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam) (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (ckaPureAuxBundle_samp_querySubsumes ℓ Pt C Dh encPt encT idOf lam B0)
    (fun g z => .of_eq (ckaPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (sharedWF_f8_default ℓ w n q) InvR hInit hStep)

theorem dslRedWFit_compilePrngAtomic {WF_W : ∀ t : (PrngG Pt).Domain, (PrngG Pt).Range t → Prop}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (PrngIf ℓ Pt)
      (Fig8G Pt ℓ) (PrngSmCd ℓ Pt) .unit .unit .bool .bool)
    (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPaths WF_W (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k < qF, ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPaths WF_W (fun p => sharedWF_f8 Pt ℓ w n q t p.1 ∧ InvR k p.2) ((R.impl (.inr t)).run s₁)) :
    DslRedWFit WF_W (sharedWF_f8 Pt ℓ w n q) Q_in qF (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  dslRedWFit_guardRed_pos hℓ (dslRedWFit_compilePureAuxRed
    (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam) (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (prngPureAuxBundle_samp_querySubsumes ℓ Pt C Dh encPt encT idOf lam B0)
    (fun g z => .of_eq (prngPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (sharedWF_f8_default ℓ w n q) InvR hInit hStep)

theorem dslRedWFit_compileFsAtomic {WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (FsHdrIf ℓ Pt)
      (Fig8G Pt ℓ) (PrngSmCd ℓ Pt) .unit .unit .bool .bool)
    (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPaths WF_W (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k < qF, ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPaths WF_W (fun p => sharedWF_f8 Pt ℓ w n q t p.1 ∧ InvR k p.2) ((R.impl (.inr t)).run s₁)) :
    DslRedWFit WF_W (sharedWF_f8 Pt ℓ w n q) Q_in qF (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  dslRedWFit_guardRed_pos hℓ (dslRedWFit_compilePureAuxRed
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam) (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (fsPureAuxBundle_samp_querySubsumes ℓ Pt C Dh encPt encT idOf lam B0)
    (fun g z => .of_eq (fsPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (sharedWF_f8_default ℓ w n q) InvR hInit hStep)

end CompileAtomicWFit

theorem AllWFPaths.true_trivial {ιW α : Type} {W : OracleSpec ιW}
    (oa : OracleComp (unifSpec + W) α) :
    AllWFPaths (fun _ _ => True) (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact trivial
  | query_bind qy _ ih => rcases qy with u | t <;> (simp only [AllWFPaths, construct_query_bind]; first | exact fun v => ih v | exact fun y _ => ih y)

end LocalFsAndEngineWFit
abbrev fig8CkaSig (ℓ : ℕ) (Pt : Type) : Sig :=
  ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev fig8VpTblTy (ℓ : ℕ) (Pt : Type) (γvT svT : Ty (fig8CkaSig ℓ Pt)) :
    Ty (fig8CkaSig ℓ Pt) :=
  @vpTblTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    γvT svT (.base .ss) (.base .rs)

/-! ### Generic `AllWFPaths` Syntax Combinators -/

theorem allWFPaths_ret {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)} {WF_W : ∀ u, W u → Prop} {Γ' : List (Ty S')} {τ : Ty S'}
    {P : τ.denote → Prop} {e : Expr O' Γ' τ} {ρ : Env Γ'}
    (h : P (e.eval ρ)) :
    AllWFPaths WF_W P ((Comp.ret (I := I') e).eval ρ) := by
  rw [eval_ret]; exact AllWFPaths.pure h

theorem allWFPaths_ite {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)} {WF_W : ∀ u, W u → Prop} {Γ' : List (Ty S')} {τ : Ty S'}
    {P : τ.denote → Prop} {cond : Expr O' Γ' .bool} {t f : Comp O' I' Γ' τ} {ρ : Env Γ'}
    (ht : cond.eval ρ = true → AllWFPaths WF_W P (t.eval ρ))
    (hf : cond.eval ρ = false → AllWFPaths WF_W P (f.eval ρ)) :
    AllWFPaths WF_W P ((Comp.ite cond t f).eval ρ) := by
  simp only [Comp.eval]
  cases hc : cond.eval ρ
  · exact hf hc
  · exact ht hc

theorem allWFPaths_caseOpt {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)} {WF_W : ∀ u, W u → Prop} {Γ' : List (Ty S')} {α τ : Ty S'}
    {P : τ.denote → Prop} {scrut : Expr O' Γ' (.opt α)}
    {onNone : Comp O' I' Γ' τ} {onSome : Comp O' I' (α :: Γ') τ} {ρ : Env Γ'}
    (hNone : scrut.eval ρ = none → AllWFPaths WF_W P (onNone.eval ρ))
    (hSome : ∀ v, scrut.eval ρ = some v → AllWFPaths WF_W P (onSome.eval (.cons v ρ))) :
    AllWFPaths WF_W P ((Comp.caseOpt scrut onNone onSome).eval ρ) := by
  simp only [Comp.eval]
  cases h : scrut.eval ρ with
  | none => exact hNone h
  | some v => exact hSome v h

theorem allWFPaths_handlerImpl_inr {S' : Sig} {O' : Ops S'}
    {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
    {I' : Iface S' (unifSpec + W)} {Cd : ReductionDsl.GameCodec S' G} {σ : Ty S'}
    {WF_W : ∀ u, W u → Prop} {t : κ} {P : G t × σ.denote → Prop}
    (h : Comp O' I' [σ, Cd.Q] (.prod Cd.R σ)) (s : σ.denote)
    (hoa : AllWFPaths WF_W (fun p => P (Cd.rdec t p.1, p.2))
      (h.eval (.cons s (.cons (Cd.qenc t) .nil)))) :
    AllWFPaths WF_W P (((handlerImpl (C := Cd) h) (.inr t)).run s) := by
  dsimp only [handlerImpl, StateT.run]
  exact hoa.bind fun p hp => AllWFPaths.pure hp

theorem pSet_eval {S' : ReductionDsl.Sig} {O' : ReductionDsl.Ops S'} {Γ' τ}
    (mE : Expr O' Γ' (.prod τ τ)) (pE : Expr O' Γ' .bool) (vE : Expr O' Γ' τ) (ρ : Env Γ') :
    (pSet mE pE vE).eval ρ =
      if pE.eval ρ then ((mE.eval ρ).1, vE.eval ρ) else (vE.eval ρ, (mE.eval ρ).2) := by
  unfold pSet
  rw [letE_eval, pair_eval, pair_eval, ite_eval]
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero]
  by_cases hp : pE.eval ρ = true
  · simp [hp]
  · have hpf : (pE.eval ρ : Bool) = false := Bool.eq_false_iff.mpr hp
    simp [hpf]

theorem foldr_sublist {α : Type} (step : α → List α → List α)
    (hstep : ∀ a acc x, x ∈ step a acc → x = a ∨ x ∈ acc) :
    ∀ (l : List α) {x : α}, x ∈ l.foldr step [] → x ∈ l
  | [], _, hx => by cases hx
  | a :: rest, x, hx => by
      dsimp only [List.foldr] at hx
      rcases hstep a (rest.foldr step []) x hx with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (foldr_sublist step hstep rest hrest)

theorem opt_none_ne_some {α : Type} {x : α} (h : (none : Option α) = some x) : False := by
  cases h

theorem opt_some_ne_none {α : Type} {x : α} (h : (some x : Option α) = none) : False := by
  cases h

theorem opt_some_none_ne_some_some {α : Type} {x : α}
    (h : (some none : Option (Option α)) = some (some x)) : False := by
  cases h

theorem pGet_eval_ite {S' : Sig} {O' : Ops S'} {Γ t}
    (m : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (ρ : Env Γ) :
    (pGet m p).eval ρ = if p.eval ρ then (m.eval ρ).2 else (m.eval ρ).1 := by
  unfold pGet
  rw [letE_eval, pair_eval, ite_eval]
  cases (p.eval ρ : Bool) <;> rfl

theorem orE_eval_eq_false {S' : Sig} {O' : Ops S'} {Γ}
    {a b : Expr O' Γ .bool} {ρ : Env Γ}
    (h : (orE a b).eval ρ = false) : a.eval ρ = false ∧ b.eval ρ = false := by
  dsimp only [orE, Expr.eval] at h
  cases ha : a.eval ρ <;> simp_all

theorem mem_if_cons_or {α : Type} {P : Prop} [Decidable P] {a x : α} {acc : List α}
    (hx : x ∈ if P then a :: acc else acc) : x = a ∨ x ∈ acc := by
  by_cases h : P <;> simp only [h, ↓reduceIte] at hx
  · exact List.mem_cons.mp hx
  · exact Or.inr hx

theorem eq_some_some_of_ite_true {α : Type} {b : Bool} {t : Option (Option α)} {x : α}
    (h : (if b = true then t else some none) = some (some x)) : t = some (some x) := by
  cases b
  · cases h
  · exact h

theorem maxN_eval_le {S' : ReductionDsl.Sig} {O' : ReductionDsl.Ops S'} {Γ'}
    (aE bE : Expr O' Γ' .nat) (ρ : Env Γ') {M : ℕ}
    (ha : aE.eval ρ ≤ M) (hb : bE.eval ρ ≤ M) :
    (maxN aE bE).eval ρ ≤ M := by
  unfold maxN leN
  rw [letE_eval, pair_eval, ite_eval, not_eval]
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero, Ty.denote] at ha hb ⊢
  by_cases h : bE.eval ρ < aE.eval ρ <;> simp [h] <;> omega

theorem esMk_eval_fst {ℓ : ℕ} {Pt : Type} {O' : Ops (fig8CkaSig ℓ Pt)}
    {vpT hsT : Ty (fig8CkaSig ℓ Pt)} {Γ'}
    (gE : Expr O' Γ' (cGsTy vpT)) (hE : Expr O' Γ' hsT) (abE : Expr O' Γ' .bool) (ρ : Env Γ') :
    ((esMk gE hE abE).eval ρ).1 = gE.eval ρ := rfl

theorem esSetG_eval_fst {ℓ : ℕ} {Pt : Type} {O' : Ops (fig8CkaSig ℓ Pt)}
    {vpT hsT : Ty (fig8CkaSig ℓ Pt)} {Γ'}
    (esE : Expr O' Γ' (esTy vpT hsT)) (gE : Expr O' Γ' (cGsTy vpT)) (ρ : Env Γ') :
    ((esSetG esE gE).eval ρ).1 = gE.eval ρ := rfl

theorem esSetG_eval_snd_fst {ℓ : ℕ} {Pt : Type} {O' : Ops (fig8CkaSig ℓ Pt)}
    {vpT hsT : Ty (fig8CkaSig ℓ Pt)} {Γ'}
    (esE : Expr O' Γ' (esTy vpT hsT)) (gE : Expr O' Γ' (cGsTy vpT)) (ρ : Env Γ') :
    ((esSetG esE gE).eval ρ).2.1 = (esE.eval ρ).2.1 := rfl

abbrev fig8CkaIfaceShallow (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

abbrev fig8PrngIfaceShallow (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

abbrev fig8CkaVpTy (ℓ : ℕ) (Pt : Type) : Ty (fig8CkaSig ℓ Pt) :=
  fig8VpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)

abbrev fig8PrngVpTy (ℓ : ℕ) (Pt : Type) : Ty (fig8CkaSig ℓ Pt) :=
  fig8VpTblTy ℓ Pt (.base .γ) (.opt (.base .sig))

abbrev fig8CkaHsTy (ℓ : ℕ) (Pt : Type) : Ty (fig8CkaSig ℓ Pt) :=
  @ckaHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev fig8PbaHsTy (ℓ : ℕ) (Pt : Type) : Ty (fig8CkaSig ℓ Pt) :=
  @Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthHsTy
    (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

theorem ite_eq_function_update {α : Type} (f : ℕ → α) (i : ℕ) (v : α) :
    (fun j => if j = i then v else f j) = Function.update f i v := by
  funext j
  by_cases hj : j = i <;> simp [Function.update, hj]

theorem le_qk_lt_two_pow_60 {x q k : ℕ} (hx : x ≤ q - k)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) : x < 2 ^ 60 :=
  lt_of_le_of_lt hx (by omega)

theorem le_m1_lt_two_pow_60 {x m q : ℕ} (hx : x ≤ m + 1) (hm : m < q)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) : x < 2 ^ 60 :=
  lt_of_le_of_lt hx (by omega)

theorem le_qk_jumps_lt_two_pow_60 {x q k : ℕ} (hx : x ≤ (q - k) * (maxForwardJumps + 1))
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) : x < 2 ^ 60 := by
  refine lt_of_le_of_lt hx ?_
  have hqk : q - k ≤ q := Nat.sub_le q k
  have hle : (q - k) * (maxForwardJumps + 1) ≤ q * 25001 := by
    unfold maxForwardJumps; nlinarith
  have hq_lt : q < 2 ^ 32 := by omega
  have h25k : 25001 < 2 ^ 28 := by decide
  have hmul : q * 25001 < 2 ^ 32 * 2 ^ 28 := Nat.mul_lt_mul'' hq_lt h25k
  omega

theorem eval_caseSum_gb {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} {Γ' : List (Ty S')} {a b c : Ty S'}
    (e : Expr O' Γ' (.sum a b)) (l : Comp O' I' (a :: Γ') c) (r : Comp O' I' (b :: Γ') c)
    (ρ : Env Γ') :
    (Comp.caseSum e l r).eval ρ =
      match e.eval ρ with
      | .inl x => l.eval (.cons x ρ)
      | .inr y => r.eval (.cons y ρ) := rfl

/-! ## 5. Group C: `redFSPriv`, `redFSPrivCoin`, and `redFSAuth` `DslRedWFit` Proofs -/

section GroupCFS

/-! ### 5.1 Query-Counted `AllWFPathsQ`, Zero-Query Combinators, and `sharedWF_fs` Helpers -/

/-- Pathwise postcondition predicate with challenger-query budget `c`: every path whose challenger
queries `(.inr t)` receive answers in `WF_W t` makes at most `c` challenger queries and terminates
in `Post`. -/
@[expose] def AllWFPathsQ {ιW α : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (c : ℕ) (Post : α → Prop)
    (oa : OracleComp (unifSpec + W) α) : Prop :=
  OracleComp.construct (C := fun _ => ℕ → Prop)
    (fun a _ => Post a)
    (fun q _ rec k =>
      match q with
      | .inl u => ∀ v : Fin (u + 1), rec v k
      | .inr t =>
        match k with
        | 0 => False
        | k' + 1 => ∀ y : W.Range t, WF_W t y → rec y k')
    oa c

theorem AllWFPathsQ.to_allWFPaths {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {c : ℕ} {Post : α → Prop}
    {oa : OracleComp (unifSpec + W) α} (h : AllWFPathsQ WF_W c Post oa) :
    AllWFPaths WF_W Post oa := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
      simp only [AllWFPathsQ, AllWFPaths, construct_pure] at h ⊢
      exact h
  | query_bind q _ ih =>
      rcases q with u | t
      · simp only [AllWFPathsQ, AllWFPaths, construct_query_bind] at h ⊢
        exact fun v => ih v (h v)
      · cases c with
        | zero =>
            simp only [AllWFPathsQ, construct_query_bind] at h
        | succ c' =>
            simp only [AllWFPathsQ, AllWFPaths, construct_query_bind] at h ⊢
            exact fun y hy => ih y (h y hy)

theorem AllWFPathsQ.pure {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {c : ℕ} {Post : α → Prop} {a : α} (ha : Post a) :
    AllWFPathsQ WF_W c Post (Pure.pure a : OracleComp (unifSpec + W) α) := by
  simpa [AllWFPathsQ] using ha

theorem AllWFPathsQ.mono {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {c₁ c₂ : ℕ} {P Q : α → Prop}
    (hPQ : ∀ a, P a → Q a) (hc : c₁ ≤ c₂) {oa : OracleComp (unifSpec + W) α}
    (h : AllWFPathsQ WF_W c₁ P oa) :
    AllWFPathsQ WF_W c₂ Q oa := by
  induction oa using OracleComp.inductionOn generalizing c₁ c₂ with
  | pure a =>
      simp only [AllWFPathsQ, construct_pure] at h ⊢
      exact hPQ a h
  | query_bind q _ ih =>
      rcases q with u | t
      · simp only [AllWFPathsQ, construct_query_bind] at h ⊢
        exact fun v => ih v hc (h v)
      · cases c₁ with
        | zero =>
            simp only [AllWFPathsQ, construct_query_bind] at h
        | succ c₁' =>
            cases c₂ with
            | zero => omega
            | succ c₂' =>
                simp only [AllWFPathsQ, construct_query_bind] at h ⊢
                exact fun y hy => ih y (Nat.le_of_succ_le_succ hc) (h y hy)

theorem AllWFPathsQ.bind {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {c₁ c₂ : ℕ} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPathsQ WF_W c₁ P oa)
    (hf : ∀ a, P a → AllWFPathsQ WF_W c₂ Q (f a)) :
    AllWFPathsQ WF_W (c₁ + c₂) Q (oa >>= f) := by
  induction oa using OracleComp.inductionOn generalizing c₁ with
  | pure a =>
      simp only [AllWFPathsQ, construct_pure, pure_bind] at hoa ⊢
      exact (hf a hoa).mono (fun _ hx => hx) (Nat.le_add_left c₂ c₁)
  | query_bind q _ ih =>
      rcases q with u | t
      · simp only [AllWFPathsQ, bind_assoc, construct_query_bind] at hoa ⊢
        exact fun v => ih v (hoa v)
      · cases c₁ with
        | zero =>
            simp only [AllWFPathsQ, construct_query_bind] at hoa
        | succ c₁' =>
            rw [Nat.succ_add]
            simp only [AllWFPathsQ, bind_assoc, construct_query_bind] at hoa ⊢
            exact fun y hy => ih y (hoa y hy)

theorem AllWFPathsQ.map {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {c : ℕ} {P : α → Prop} {Q : β → Prop}
    {f : α → β} {oa : OracleComp (unifSpec + W) α}
    (hoa : AllWFPathsQ WF_W c P oa) (hf : ∀ a, P a → Q (f a)) :
    AllWFPathsQ WF_W c Q (f <$> oa) := by
  rw [map_eq_bind_pure_comp]
  dsimp only [Function.comp_def]
  simpa only [Nat.add_zero] using (hoa.bind (c₂ := 0) fun a ha => AllWFPathsQ.pure (hf a ha))

theorem AllWFPathsQ.liftM_probComp {ιW α : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) {Post : α → Prop}
    (p : ProbComp α) (hp : ∀ a ∈ support p, Post a) :
    AllWFPathsQ WF_W 0 Post (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      simp only [liftM_pure]
      exact AllWFPathsQ.pure (hp a (by simp))
  | query_bind n mx ih =>
      simp only [liftM_bind]
      change AllWFPathsQ WF_W 0 Post
        (liftM (OracleSpec.query (spec := unifSpec + W) (.inl n)) >>= fun u => liftM (mx u))
      rw [AllWFPathsQ, construct_query_bind]
      intro v
      refine ih v (fun a ha => hp a ?_)
      rw [mem_support_bind_iff]
      exact ⟨v, by simp, ha⟩

theorem AllWFPathsQ.query_inr {ιW : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (t : W.Domain) :
    AllWFPathsQ WF_W 1 (WF_W t)
      (liftM ((unifSpec + W).query (.inr t)) : OracleComp (unifSpec + W) (W.Range t)) := by
  rw [← bind_pure (liftM ((unifSpec + W).query (.inr t)))]
  change AllWFPathsQ WF_W 1 (WF_W t)
    (liftM (OracleSpec.query (spec := unifSpec + W) (.inr t)) >>= Pure.pure)
  rw [AllWFPathsQ, construct_query_bind]
  intro y hy
  simpa [construct_pure] using hy

theorem AllWFPathsQ.of_querySubsumes {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {c : ℕ} {Post : α → Prop}
    {oa₁ oa₂ : OracleComp (unifSpec + W) α}
    (hsub : QuerySubsumes oa₁ oa₂) (h₂ : AllWFPathsQ WF_W c Post oa₂) :
    AllWFPathsQ WF_W c Post oa₁ := by
  induction hsub generalizing c with
  | ret _ => exact h₂
  | coin_l n k₁ oa₂ _ ih =>
      rw [AllWFPathsQ, construct_query_bind]
      exact fun u => ih u h₂
  | coin_r oa₁ n k₂ u _ ih =>
      rw [AllWFPathsQ, construct_query_bind] at h₂
      exact ih (h₂ u)
  | game q k₁ k₂ _ ih =>
      cases c with
      | zero =>
          rw [AllWFPathsQ, construct_query_bind] at h₂
          exact h₂.elim
      | succ c' =>
          rw [AllWFPathsQ, construct_query_bind] at h₂ ⊢
          exact fun r hr => ih r (h₂ r hr)

theorem allWFPathsQ_ret {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)} {WF_W : ∀ u, W u → Prop} {c : ℕ}
    {Γ' : List (Ty S')} {τ : Ty S'} {P : τ.denote → Prop} {e : Expr O' Γ' τ} {ρ : Env Γ'}
    (h : P (e.eval ρ)) :
    AllWFPathsQ WF_W c P ((Comp.ret (I := I') e).eval ρ) := by
  rw [eval_ret]; exact AllWFPathsQ.pure h

theorem allWFPathsQ_bind_00 {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPathsQ WF_W 0 P oa)
    (hf : ∀ a, P a → AllWFPathsQ WF_W 0 Q (f a)) :
    AllWFPathsQ WF_W 0 Q (oa >>= f) := by
  simpa using hoa.bind hf

theorem allWFPathsQ_bind_02 {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPathsQ WF_W 0 P oa)
    (hf : ∀ a, P a → AllWFPathsQ WF_W 2 Q (f a)) :
    AllWFPathsQ WF_W 2 Q (oa >>= f) := by
  simpa using hoa.bind hf

theorem allWFPathsQ_bind_20 {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPathsQ WF_W 2 P oa)
    (hf : ∀ a, P a → AllWFPathsQ WF_W 0 Q (f a)) :
    AllWFPathsQ WF_W 2 Q (oa >>= f) := by
  simpa using hoa.bind hf

theorem allWFPathsQ_bind_10 {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPathsQ WF_W 1 P oa)
    (hf : ∀ a, P a → AllWFPathsQ WF_W 0 Q (f a)) :
    AllWFPathsQ WF_W 1 Q (oa >>= f) := by
  simpa using hoa.bind hf

theorem allWFPathsQ_bind_11 {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPathsQ WF_W 1 P oa)
    (hf : ∀ a, P a → AllWFPathsQ WF_W 1 Q (f a)) :
    AllWFPathsQ WF_W 2 Q (oa >>= f) := by
  simpa using hoa.bind hf

theorem allWFPathsQ_ite {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)} {WF_W : ∀ u, W u → Prop} {c : ℕ}
    {Γ' : List (Ty S')} {τ : Ty S'} {P : τ.denote → Prop}
    {cond : Expr O' Γ' .bool} {t f : Comp O' I' Γ' τ} {ρ : Env Γ'}
    (ht : cond.eval ρ = true → AllWFPathsQ WF_W c P (t.eval ρ))
    (hf : cond.eval ρ = false → AllWFPathsQ WF_W c P (f.eval ρ)) :
    AllWFPathsQ WF_W c P ((Comp.ite cond t f).eval ρ) := by
  simp only [Comp.eval]
  cases hc : cond.eval ρ
  · exact hf hc
  · exact ht hc

theorem allWFPathsQ_caseOpt {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)} {WF_W : ∀ u, W u → Prop} {c : ℕ}
    {Γ' : List (Ty S')} {α τ : Ty S'} {P : τ.denote → Prop}
    {scrut : Expr O' Γ' (.opt α)}
    {onNone : Comp O' I' Γ' τ} {onSome : Comp O' I' (α :: Γ') τ} {ρ : Env Γ'}
    (hNone : scrut.eval ρ = none → AllWFPathsQ WF_W c P (onNone.eval ρ))
    (hSome : ∀ v, scrut.eval ρ = some v → AllWFPathsQ WF_W c P (onSome.eval (.cons v ρ))) :
    AllWFPathsQ WF_W c P ((Comp.caseOpt scrut onNone onSome).eval ρ) := by
  simp only [Comp.eval]
  cases h : scrut.eval ρ with
  | none => exact hNone h
  | some v => exact hSome v h

theorem allWFPathsQ_caseSum {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)} {WF_W : ∀ u, W u → Prop} {c : ℕ}
    {Γ' : List (Ty S')} {α β τ : Ty S'} {P : τ.denote → Prop}
    {scrut : Expr O' Γ' (.sum α β)}
    {onInl : Comp O' I' (α :: Γ') τ} {onInr : Comp O' I' (β :: Γ') τ} {ρ : Env Γ'}
    (hInl : ∀ a, scrut.eval ρ = .inl a → AllWFPathsQ WF_W c P (onInl.eval (.cons a ρ)))
    (hInr : ∀ b, scrut.eval ρ = .inr b → AllWFPathsQ WF_W c P (onInr.eval (.cons b ρ))) :
    AllWFPathsQ WF_W c P ((Comp.caseSum scrut onInl onInr).eval ρ) := by
  simp only [Comp.eval]
  cases h : scrut.eval ρ with
  | inl a => exact hInl a h
  | inr b => exact hInr b h

theorem allWFPathsQ_handlerImpl_inr {S' : Sig} {O' : Ops S'}
    {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
    {I' : Iface S' (unifSpec + W)} {Cd : GameCodec S' G} {σ : Ty S'}
    {WF_W : ∀ u, W u → Prop} {c : ℕ} {t : κ} {P : G t × σ.denote → Prop}
    (h : Comp O' I' [σ, Cd.Q] (.prod Cd.R σ)) (s : σ.denote)
    (hoa : AllWFPathsQ WF_W c (fun p => P (Cd.rdec t p.1, p.2))
      (h.eval (.cons s (.cons (Cd.qenc t) .nil)))) :
    AllWFPathsQ WF_W c P (((handlerImpl (C := Cd) h) (.inr t)).run s) := by
  dsimp only [handlerImpl]
  rw [StateT.run_mk]
  simpa only [Nat.add_zero] using (hoa.bind (c₂ := 0) fun _ hp => AllWFPathsQ.pure hp)

theorem AllWFPathsQ.support_of_zero {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {oa : OracleComp (unifSpec + W) α}
    (h : AllWFPathsQ WF_W 0 (fun _ => True) oa) :
    AllWFPathsQ WF_W 0 (fun y => y ∈ support oa) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact AllWFPathsQ.pure (by simp)
  | query_bind q _ ih =>
      rcases q with u | t
      · simp only [AllWFPathsQ, construct_query_bind] at h ⊢
        exact fun v => (ih v (h v)).mono
          (fun y hy => (mem_support_bind_iff _ _ _).mpr ⟨v, by simp, hy⟩) le_rfl
      · simp only [AllWFPathsQ, construct_query_bind] at h

/-- Unified pathwise postcondition predicate: query-budgeted `AllWFPathsQ` when `useQ = true`
(Group C), and unbudgeted `AllWFPaths` when `useQ = false` (Group B). -/
@[expose] def AllWFPathsG {ιW α : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (useQ : Bool) (c : ℕ) (Post : α → Prop)
    (oa : OracleComp (unifSpec + W) α) : Prop :=
  if useQ then AllWFPathsQ WF_W c Post oa else AllWFPaths WF_W Post oa

theorem AllWFPathsG.toQ {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {c : ℕ} {P : α → Prop}
    {oa : OracleComp (unifSpec + W) α}
    (h : AllWFPathsG WF_W true c P oa) : AllWFPathsQ WF_W c P oa := h

theorem AllWFPathsG.toPlain {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {c : ℕ} {P : α → Prop}
    {oa : OracleComp (unifSpec + W) α}
    (h : AllWFPathsG WF_W false c P oa) : AllWFPaths WF_W P oa := h

theorem allWFPathsG_ret {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)} {WF_W : ∀ u, W u → Prop} {useQ : Bool} {c : ℕ}
    {Γ' : List (Ty S')} {τ : Ty S'} {P : τ.denote → Prop} {e : Expr O' Γ' τ} {ρ : Env Γ'}
    (h : P (e.eval ρ)) :
    AllWFPathsG WF_W useQ c P ((Comp.ret (I := I') e).eval ρ) := by
  cases useQ; exact allWFPaths_ret h; exact allWFPathsQ_ret h

theorem allWFPathsG_ite {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)} {WF_W : ∀ u, W u → Prop} {useQ : Bool} {c : ℕ}
    {Γ' : List (Ty S')} {τ : Ty S'} {P : τ.denote → Prop}
    {cond : Expr O' Γ' .bool} {t f : Comp O' I' Γ' τ} {ρ : Env Γ'}
    (ht : cond.eval ρ = true → AllWFPathsG WF_W useQ c P (t.eval ρ))
    (hf : cond.eval ρ = false → AllWFPathsG WF_W useQ c P (f.eval ρ)) :
    AllWFPathsG WF_W useQ c P ((Comp.ite cond t f).eval ρ) := by
  cases useQ; exact allWFPaths_ite ht hf; exact allWFPathsQ_ite ht hf

theorem allWFPathsG_caseOpt {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)} {WF_W : ∀ u, W u → Prop} {useQ : Bool} {c : ℕ}
    {Γ' : List (Ty S')} {α τ : Ty S'} {P : τ.denote → Prop}
    {scrut : Expr O' Γ' (.opt α)}
    {onNone : Comp O' I' Γ' τ} {onSome : Comp O' I' (α :: Γ') τ} {ρ : Env Γ'}
    (hNone : scrut.eval ρ = none → AllWFPathsG WF_W useQ c P (onNone.eval ρ))
    (hSome : ∀ v, scrut.eval ρ = some v → AllWFPathsG WF_W useQ c P (onSome.eval (.cons v ρ))) :
    AllWFPathsG WF_W useQ c P ((Comp.caseOpt scrut onNone onSome).eval ρ) := by
  cases useQ; exact allWFPaths_caseOpt hNone hSome; exact allWFPathsQ_caseOpt hNone hSome

theorem allWFPathsG_bind_00 {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {useQ : Bool} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPathsG WF_W useQ 0 P oa)
    (hf : ∀ a, P a → AllWFPathsG WF_W useQ 0 Q (f a)) :
    AllWFPathsG WF_W useQ 0 Q (oa >>= f) := by
  cases useQ; exact hoa.bind hf; exact allWFPathsQ_bind_00 hoa hf

theorem allWFPathsG_bind_02 {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {useQ : Bool} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPathsG WF_W useQ 0 P oa)
    (hf : ∀ a, P a → AllWFPathsG WF_W useQ 2 Q (f a)) :
    AllWFPathsG WF_W useQ 2 Q (oa >>= f) := by
  cases useQ; exact hoa.bind hf; exact allWFPathsQ_bind_02 hoa hf

theorem allWFPathsG_bind_20 {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {useQ : Bool} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPathsG WF_W useQ 2 P oa)
    (hf : ∀ a, P a → AllWFPathsG WF_W useQ 0 Q (f a)) :
    AllWFPathsG WF_W useQ 2 Q (oa >>= f) := by
  cases useQ; exact hoa.bind hf; exact allWFPathsQ_bind_20 hoa hf

theorem liftP_eq_liftM_of_fwdU {S' : Sig} {ιW : Type} {W : OracleSpec ιW}
    (I' : Iface S' (unifSpec + W))
    (hIU : ∀ n, I'.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (Fin (n + 1))))
    {α : Type} (p : ProbComp α) :
    I'.liftP p = (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n mx ih =>
      dsimp only [ReductionDsl.Iface.liftP] at ih ⊢
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, liftM_bind]
      rw [hIU n]
      exact bind_congr ih

theorem allWFPathsQ_iterM_true {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    (step : α → OracleComp (unifSpec + W) α)
    (hstep : ∀ a, AllWFPathsQ WF_W 0 (fun _ => True) (step a)) :
    ∀ (m : ℕ) (a : α), AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.iterM step m a)
  | 0, _ => AllWFPathsQ.pure trivial
  | m + 1, a => by
      dsimp only [ReductionDsl.iterM]
      simpa using (hstep a).bind fun a' _ => allWFPathsQ_iterM_true step hstep m a'

theorem allWFPathsQ_findML_true {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    (p : α → OracleComp (unifSpec + W) Bool)
    (hp : ∀ a, AllWFPathsQ WF_W 0 (fun _ => True) (p a)) :
    ∀ xs : List α, AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.findML p xs)
  | [] => AllWFPathsQ.pure trivial
  | x :: xs => by
      dsimp only [ReductionDsl.findML]
      simpa using (hp x).bind fun b _ => by
        cases b
        · exact allWFPathsQ_findML_true p hp xs
        · exact AllWFPathsQ.pure trivial

theorem allWFPathsQ_anyML_true {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    (p : α → OracleComp (unifSpec + W) Bool)
    (hp : ∀ a, AllWFPathsQ WF_W 0 (fun _ => True) (p a)) :
    ∀ xs : List α, AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.anyML p xs)
  | [] => AllWFPathsQ.pure trivial
  | x :: xs => by
      dsimp only [ReductionDsl.anyML]
      simpa using (hp x).bind fun b _ => by
        cases b
        · exact allWFPathsQ_anyML_true p hp xs
        · exact AllWFPathsQ.pure trivial

theorem allWFPathsQ_mapML_true {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    (f : α → OracleComp (unifSpec + W) β)
    (hf : ∀ a, AllWFPathsQ WF_W 0 (fun _ => True) (f a)) :
    ∀ xs : List α, AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.mapML f xs)
  | [] => AllWFPathsQ.pure trivial
  | x :: xs => by
      dsimp only [ReductionDsl.mapML]
      simpa using (hf x).bind fun _ _ =>
        (allWFPathsQ_mapML_true f hf xs).bind fun _ _ => AllWFPathsQ.pure (c := 0) trivial

theorem allWFPathsQ_consumeFirstML_true {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    (p : α → OracleComp (unifSpec + W) Bool) (mk : α → α)
    (hp : ∀ a, AllWFPathsQ WF_W 0 (fun _ => True) (p a)) :
    ∀ xs : List α, AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.consumeFirstML p mk xs)
  | [] => AllWFPathsQ.pure trivial
  | x :: xs => by
      dsimp only [ReductionDsl.consumeFirstML]
      simpa using (hp x).bind fun b _ => by
        cases b
        · simpa using (allWFPathsQ_consumeFirstML_true p mk hp xs).bind fun _ _ =>
            AllWFPathsQ.pure (c := 0) trivial
        · exact AllWFPathsQ.pure trivial

theorem allWFPathsQ_foldML_true {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    (f : α → β → OracleComp (unifSpec + W) β)
    (hf : ∀ a b, AllWFPathsQ WF_W 0 (fun _ => True) (f a b)) :
    ∀ (b : β) (xs : List α), AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.foldML f b xs)
  | _, [] => AllWFPathsQ.pure trivial
  | b, x :: xs => by
      dsimp only [ReductionDsl.foldML]
      simpa using (hf x b).bind fun b' _ => allWFPathsQ_foldML_true f hf b' xs

/-- Every DSL `Comp` with zero game queries (`c.queries (fun _ => 1) (fun _ => 0) = 0`) satisfies
`AllWFPathsQ WF_W 0 (fun _ => True)` unconditionally. -/
theorem allWFPathsQ_noQuery_true {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)}
    (hIU : ∀ n, I'.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (Fin (n + 1))))
    (WF_W : ∀ t : W.Domain, W.Range t → Prop)
    {Γ' : List (Ty S')} {τ : Ty S'} (c : Comp O' I' Γ' τ)
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) (ρ : Env Γ') :
    AllWFPathsQ WF_W 0 (fun _ => True) (c.eval ρ) := by
  induction c with
  | ret _ => exact AllWFPathsQ.pure trivial
  | bind c₁ c₂ ih₁ ih₂ =>
      dsimp only [Comp.queries] at hq
      dsimp only [Comp.eval]
      simpa using (ih₁ (by omega) ρ).bind fun x _ => ih₂ (by omega) (.cons x ρ)
  | ite b c₁ c₂ ih₁ ih₂ =>
      dsimp only [Comp.queries] at hq
      dsimp only [Comp.eval]
      split_ifs
      · exact ih₁ (by omega) ρ
      · exact ih₂ (by omega) ρ
  | caseOpt e c₁ c₂ ih₁ ih₂ =>
      dsimp only [Comp.queries] at hq
      dsimp only [Comp.eval]
      cases e.eval ρ with
      | none => exact ih₁ (by omega) ρ
      | some v => exact ih₂ (by omega) (.cons v ρ)
  | caseSum e c₁ c₂ ih₁ ih₂ =>
      dsimp only [Comp.queries] at hq
      dsimp only [Comp.eval]
      cases e.eval ρ with
      | inl a => exact ih₁ (by omega) (.cons a ρ)
      | inr b => exact ih₂ (by omega) (.cons b ρ)
  | sample s e =>
      dsimp only [Comp.eval]
      rw [liftP_eq_liftM_of_fwdU I' hIU]
      exact AllWFPathsQ.liftM_probComp WF_W _ (fun _ _ => trivial)
  | query _ _ =>
      dsimp only [Comp.queries] at hq
      omega
  | iter m e body ih =>
      dsimp only [Comp.queries] at hq
      cases m with
      | zero => exact AllWFPathsQ.pure trivial
      | succ m' =>
          have hb : body.queries (fun _ => 1) (fun _ => 0) = 0 :=
            (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero m')
          exact allWFPathsQ_iterM_true _ (fun a => ih hb (.cons a ρ)) (m' + 1) (e.eval ρ)
  | findM K l p ih =>
      dsimp only [Comp.queries] at hq
      cases K with
      | zero =>
          dsimp only [Comp.eval, List.take, ReductionDsl.findML]
          exact AllWFPathsQ.pure trivial
      | succ K' =>
          have hp0 : p.queries (fun _ => 1) (fun _ => 0) = 0 :=
            (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero K')
          exact allWFPathsQ_findML_true _ (fun a => ih hp0 (.cons a ρ)) _
  | anyM K l p ih =>
      dsimp only [Comp.queries] at hq
      cases K with
      | zero =>
          dsimp only [Comp.eval, List.take, ReductionDsl.anyML]
          exact AllWFPathsQ.pure trivial
      | succ K' =>
          have hp0 : p.queries (fun _ => 1) (fun _ => 0) = 0 :=
            (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero K')
          exact allWFPathsQ_anyML_true _ (fun a => ih hp0 (.cons a ρ)) _
  | mapM K l f ih =>
      dsimp only [Comp.queries] at hq
      cases K with
      | zero =>
          dsimp only [Comp.eval, List.take, ReductionDsl.mapML]
          exact AllWFPathsQ.pure trivial
      | succ K' =>
          have hf0 : f.queries (fun _ => 1) (fun _ => 0) = 0 :=
            (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero K')
          exact allWFPathsQ_mapML_true _ (fun a => ih hf0 (.cons a ρ)) _
  | consumeFirstM K l p mk ih =>
      dsimp only [Comp.queries] at hq
      cases K with
      | zero =>
          dsimp only [Comp.eval, List.take, ReductionDsl.consumeFirstML]
          exact AllWFPathsQ.pure trivial
      | succ K' =>
          have hp0 : p.queries (fun _ => 1) (fun _ => 0) = 0 :=
            (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero K')
          exact allWFPathsQ_consumeFirstML_true _ _ (fun a => ih hp0 (.cons a ρ)) _
  | foldM K l z f ih =>
      dsimp only [Comp.queries] at hq
      cases K with
      | zero =>
          dsimp only [Comp.eval, List.take, ReductionDsl.foldML]
          exact AllWFPathsQ.pure trivial
      | succ K' =>
          have hf0 : f.queries (fun _ => 1) (fun _ => 0) = 0 :=
            (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero K')
          exact allWFPathsQ_foldML_true _ (fun a b => ih hf0 (.cons a (.cons b ρ))) (z.eval ρ) _

theorem foldr_update_none_or_apply {α : Type}
    (f : ℕ → Option α) :
    ∀ (xs : List ℕ) (ep : ℕ),
      (xs.foldr (fun idx acc => Function.update acc idx (f idx)) (fun _ => none)) ep = none ∨
        (xs.foldr (fun idx acc => Function.update acc idx (f idx)) (fun _ => none)) ep = f ep
  | [], _ => Or.inl rfl
  | idx :: rest, ep => by
      dsimp only [List.foldr]
      by_cases h : ep = idx
      · subst h; rw [Function.update_self]; exact Or.inr rfl
      · rw [Function.update_of_ne h]; exact foldr_update_none_or_apply f rest ep

theorem sum_map_le_sum_map {α : Type} {f g : α → ℕ} :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => le_rfl
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons]
      have hx := h x List.mem_cons_self
      have hxs := sum_map_le_sum_map xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

/-- Extract `ss.lastIndex < 2 ^ 58` from `sharedWF_fs` on `.cs`. -/
theorem sharedWF_fs_cs_some {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {ss : RatchetSenderState (BitVec 256)}
    (h : sharedWF_fs Pt ℓ w n q (.inl (.inl (.inl (.inr ())))) (some ss)) :
    ss.lastIndex < 2 ^ 58 := by
  have hnl := h.2.2 .cs () rfl
  dsimp only [fsaeadHeaderIface, fsHdrAnsBack, Option.map, ReductionDsl.fsSendStV,
    NatLeavesLt] at hnl
  exact hnl.2

/-- Extract `< 2 ^ 58` bounds and `rs.skippedKeys.length ≤ 260112 * (q + 2)` from `sharedWF_fs` on `.cr`. -/
theorem sharedWF_fs_cr_some {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {ss : RatchetSenderState (BitVec 256)}
    {rs : RatchetReceiverState (BitVec 256) (BitVec 256)}
    (h : sharedWF_fs Pt ℓ w n q (.inl (.inl (.inr ()))) (some (ss, rs))) :
    ss.lastIndex < 2 ^ 58 ∧
      rs.lastIndex < 2 ^ 58 ∧
      (∀ kv ∈ rs.skippedKeys, kv.1 < 2 ^ 58) ∧
      rs.skippedKeys.length ≤ 260112 * (q + 2) := by
  have hnl := h.2.2 .cr () rfl
  dsimp only [fsaeadHeaderIface, fsHdrAnsBack, Option.map, ReductionDsl.fsSendStV,
    ReductionDsl.fsRecvStV, NatLeavesLt] at hnl
  have hlen := h.2.1
  dsimp only [fsHdrOfQ, fsAnsCap, OracleRangeCodec.codec] at hlen
  change (BitCodec.encode (some (ss, rs))).length ≤ 2 ^ 25 * (fsQ q + 1) at hlen
  rw [encode_option_some_len, encode_prod_len (p := (ss, rs))] at hlen
  have hrs0 : BitCodec.encode rs = BitCodec.encode (rs.chainKey, rs.lastIndex, rs.skippedKeys) := rfl
  rw [hrs0, encode_prod_len, encode_prod_len] at hlen
  dsimp only at hlen
  have hlow := encode_skippedKeys_len_lower rs.skippedKeys
  have hfsQ : fsQ q + 1 ≤ 2 * (q + 2) := by
    unfold fsQ
    have : min (2 * q) (q + 2) ≤ q + 2 := Nat.min_le_right _ _
    omega
  have hcap : 2 ^ 25 * (fsQ q + 1) ≤ 67108864 * (q + 2) := by
    have h1 := Nat.mul_le_mul_left (2 ^ 25) hfsQ
    have h2 : (2 ^ 25 : ℕ) * 2 = 67108864 := by decide
    nlinarith
  refine ⟨hnl.1.2, hnl.2.2.1, fun kv hkv => (hnl.2.2.2 kv hkv).1, ?_⟩
  nlinarith

theorem fsRange_eqRec_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {t₁ t₂ : (FsG Pt ℓ).Domain} (h : t₁ = t₂) (y : (FsG Pt ℓ).Range t₁) :
    HEq (Eq.rec (motive := fun q _ => (FsG Pt ℓ).Range q) y h) y := by
  cases h; exact HEq.rfl

/-- Extract `ct.1 < 2 ^ 58` and `|encode (some ct)| ≤ 48 * ℓ + 2 ^ 25` from `sharedWF_fs` on `.tr`. -/
theorem sharedWF_fs_tr_some {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {hdr : Header Pt} {pm : LibsignalMsgPublicPart × Plain ℓ}
    {ct : ℕ × LibsignalCiphertextWithSalt32}
    (h : sharedWF_fs Pt ℓ w n q (.inl (.inl (.inl (.inl (.inl (hdr, pm)))))) (some ct)) :
    ct.1 < 2 ^ 58 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  have hxEq : (.inl (.inl (.inl (.inl (.inl (hdr, pm))))) : (FsG Pt ℓ).Domain) =
      fsHdrToQ ℓ Pt .tr (hdr, (lpubV pm.1, pm.2)) := by
    dsimp only [fsHdrToQ]; rw [lpubOfV_lpubV]
  have hnl := h.2.2 .tr (hdr, (lpubV pm.1, pm.2)) hxEq
  have hcast : fsHdrAnsBack ℓ Pt .tr (hdr, (lpubV pm.1, pm.2)) (hxEq ▸ some ct) =
      Option.map lctV (some ct) :=
    congrArg (Option.map lctV) (eq_of_heq (fsRange_eqRec_eq hxEq (some ct)))
  rw [hcast] at hnl
  dsimp only [fsaeadHeaderIface, Option.map, lctV, NatLeavesLt] at hnl
  have hlen := h.2.1
  dsimp only [fsHdrOfQ, fsAnsCap, OracleRangeCodec.codec] at hlen
  exact ⟨hnl.1, hlen⟩

/-- Extract `ct.1 < 2 ^ 58` and `|encode (some ct)| ≤ 48 * ℓ + 2 ^ 25` from `sharedWF_fs` on `.ch`. -/
theorem sharedWF_fs_ch_some {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {hdr : Header Pt}
    {pms : (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ)}
    {ct : ℕ × LibsignalCiphertextWithSalt32}
    (h : sharedWF_fs Pt ℓ w n q (.inl (.inl (.inl (.inl (.inr (hdr, pms)))))) (some ct)) :
    ct.1 < 2 ^ 58 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  have hxEq : (.inl (.inl (.inl (.inl (.inr (hdr, pms))))) : (FsG Pt ℓ).Domain) =
      fsHdrToQ ℓ Pt .ch (hdr, ((lpubV pms.1.1, pms.1.2), (lpubV pms.2.1, pms.2.2))) := by
    dsimp only [fsHdrToQ]; rw [lpubOfV_lpubV, lpubOfV_lpubV]
  have hnl := h.2.2 .ch (hdr, ((lpubV pms.1.1, pms.1.2), (lpubV pms.2.1, pms.2.2))) hxEq
  have hcast : fsHdrAnsBack ℓ Pt .ch
        (hdr, ((lpubV pms.1.1, pms.1.2), (lpubV pms.2.1, pms.2.2))) (hxEq ▸ some ct) =
      Option.map lctV (some ct) :=
    congrArg (Option.map lctV) (eq_of_heq (fsRange_eqRec_eq hxEq (some ct)))
  rw [hcast] at hnl
  dsimp only [fsaeadHeaderIface, Option.map, lctV, NatLeavesLt] at hnl
  have hlen := h.2.1
  dsimp only [fsHdrOfQ, fsAnsCap, OracleRangeCodec.codec] at hlen
  exact ⟨hnl.1, hlen⟩

/-- Extract `msgIdx < 2 ^ 58` and `|encode pm| ≤ 2 * n + 48 * ℓ + 2 ^ 25` from `sharedWF_fs` on `.dl`. -/
theorem sharedWF_fs_dl_accepted {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {hdr : Header Pt} {c : ℕ × LibsignalCiphertextWithSalt32}
    {msgIdx : ℕ} {mo' : Option (LibsignalMsgPublicPart × Plain ℓ)}
    (h : sharedWF_fs Pt ℓ w n q (.inl (.inr (hdr, c))) (some (ReceiveResult.accepted msgIdx mo'))) :
    msgIdx < 2 ^ 58 ∧
      (∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) := by
  have hxEq : (.inl (.inr (hdr, c)) : (FsG Pt ℓ).Domain) = fsHdrToQ ℓ Pt .dl (hdr, lctV c) := by
    dsimp only [fsHdrToQ]; rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lctOfV_lctV]
  have hnl := h.2.2 .dl (hdr, lctV c) hxEq
  have hcast : fsHdrAnsBack ℓ Pt .dl (hdr, lctV c) (hxEq ▸ some (ReceiveResult.accepted msgIdx mo')) =
      Option.map (fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT ReductionDsl.PlainT)
        fun (pub, m) => (lpubV (ℓ := ℓ) (Pt := Pt) pub, m))
        (some (ReceiveResult.accepted msgIdx mo')) := by
    dsimp only [fsHdrAnsBack, fsaeadHeaderIface]
    exact congrArg
      (Option.map (fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT ReductionDsl.PlainT)
        fun (pub, m) => (lpubV (ℓ := ℓ) (Pt := Pt) pub, m)))
      (eq_of_heq (fsRange_eqRec_eq hxEq (some (ReceiveResult.accepted msgIdx mo'))))
  rw [hcast] at hnl
  dsimp only [fsaeadHeaderIface, Option.map, fsRrEnc, NatLeavesLt] at hnl
  have hlen := h.2.1
  dsimp only [fsHdrOfQ, fsAnsCap, OracleRangeCodec.codec] at hlen
  refine ⟨hnl.1, fun pm hpm => ?_⟩
  subst hpm
  change (BitCodec.encode (some (ReceiveResult.accepted msgIdx (some pm)))).length ≤ _ at hlen
  rw [encode_option_some_len] at hlen
  have hrr : BitCodec.encode (ReceiveResult.accepted msgIdx (some pm)) =
      BitCodec.encode (some (msgIdx, some pm)) := rfl
  rw [hrr, encode_option_some_len, encode_prod_len, encode_option_some_len] at hlen
  dsimp only at hlen
  omega

/-- Extract `msgIdx < 2 ^ 58` and `|encode pm| ≤ 2 * n + 48 * ℓ + 2 ^ 25` from `sharedWF_fs` on `.ij`. -/
theorem sharedWF_fs_ij_accepted {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {hdr : Header Pt} {c : ℕ × LibsignalCiphertextWithSalt32}
    {msgIdx : ℕ} {mo' : Option (LibsignalMsgPublicPart × Plain ℓ)}
    (h : sharedWF_fs Pt ℓ w n q (.inr (hdr, c)) (some (ReceiveResult.accepted msgIdx mo'))) :
    msgIdx < 2 ^ 58 ∧
      (∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) := by
  have hxEq : (.inr (hdr, c) : (FsG Pt ℓ).Domain) = fsHdrToQ ℓ Pt .ij (hdr, lctV c) := by
    dsimp only [fsHdrToQ]; rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.lctOfV_lctV]
  have hnl := h.2.2 .ij (hdr, lctV c) hxEq
  have hcast : fsHdrAnsBack ℓ Pt .ij (hdr, lctV c) (hxEq ▸ some (ReceiveResult.accepted msgIdx mo')) =
      Option.map (fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT ReductionDsl.PlainT)
        fun (pub, m) => (lpubV (ℓ := ℓ) (Pt := Pt) pub, m))
        (some (ReceiveResult.accepted msgIdx mo')) := by
    dsimp only [fsHdrAnsBack, fsaeadHeaderIface]
    exact congrArg
      (Option.map (fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT ReductionDsl.PlainT)
        fun (pub, m) => (lpubV (ℓ := ℓ) (Pt := Pt) pub, m)))
      (eq_of_heq (fsRange_eqRec_eq hxEq (some (ReceiveResult.accepted msgIdx mo'))))
  rw [hcast] at hnl
  dsimp only [fsaeadHeaderIface, Option.map, fsRrEnc, NatLeavesLt] at hnl
  have hlen := h.2.1
  dsimp only [fsHdrOfQ, fsAnsCap, OracleRangeCodec.codec] at hlen
  refine ⟨hnl.1, fun pm hpm => ?_⟩
  subst hpm
  change (BitCodec.encode (some (ReceiveResult.accepted msgIdx (some pm)))).length ≤ _ at hlen
  rw [encode_option_some_len] at hlen
  have hrr : BitCodec.encode (ReceiveResult.accepted msgIdx (some pm)) =
      BitCodec.encode (some (msgIdx, some pm)) := rfl
  rw [hrr, encode_option_some_len, encode_prod_len, encode_option_some_len] at hlen
  dsimp only at hlen
  omega

/-- Prepending `hdr : Header Pt` (`hdr.1 < 2 ^ 60`) to an `FsG` `.tr`/`.ch` ciphertext within
`48 * ℓ + 2 ^ 25` bits fits inside `fig8AnsCap ℓ q n .tr` (and `.ch`). -/
theorem encode_hdr_fsCt_le_fig8AnsCap {Pt : Type} [BitCodec Pt] {ℓ q n : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {hdr : Header Pt} {ct : ℕ × LibsignalCiphertextWithSalt32}
    (hhdr : hdr.1 < 2 ^ 60)
    (hct : (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25) :
    (BitCodec.encode (some (hdr, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
      (BitCodec.encode (some (hdr, ct))).length ≤ fig8AnsCap ℓ q n .ch := by
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtFixed
  have hhdr_len : (BitCodec.encode hdr).length ≤ 637 := by
    rcases hdr with ⟨ep, T?⟩
    dsimp only at hhdr
    have hep := encode_nat_len_le_124_of_lt_two_pow_60 hhdr
    rw [encode_prod_len]; dsimp only
    rcases T? with _ | pt
    · rw [encode_option_none_len]; omega
    · rw [encode_option_some_len, hkPt pt]; omega
  rw [encode_option_some_len] at hct
  have htot : (BitCodec.encode (some (hdr, ct))).length ≤ 48 * ℓ + 2 ^ 25 + 637 := by
    rw [encode_option_some_len, encode_prod_len]
    dsimp only at hhdr_len hct ⊢
    omega
  dsimp only [fig8AnsCap]
  exact ⟨by omega, by omega⟩

/-- Wrapping any `pm` of bit-length `≤ 2 * n + 48 * ℓ + 2 ^ 25` into `RecvResult.accepted t' i' m?`
(`t', i' < 2 ^ 60`) fits inside `fig8AnsCap ℓ q n .dl` (and `.ij`). -/
theorem encode_accepted_fsMsg_le_fig8AnsCap {ℓ q n t' i' : ℕ}
    {m? : Option (LibsignalMsgPublicPart × Plain ℓ)}
    (ht' : t' < 2 ^ 60) (hi' : i' < 2 ^ 60)
    (hm : ∀ pm, m? = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    (BitCodec.encode (some (RecvResult.accepted t' i' m?))).length ≤ fig8AnsCap ℓ q n .dl ∧
      (BitCodec.encode (some (RecvResult.accepted t' i' m?))).length ≤ fig8AnsCap ℓ q n .ij := by
  have ht_len := encode_nat_len_le_124_of_lt_two_pow_60 ht'
  have hi_len := encode_nat_len_le_124_of_lt_two_pow_60 hi'
  have hm_len : (BitCodec.encode m?).length ≤ 1 + (2 * n + 48 * ℓ + 2 ^ 25) := by
    rcases hm_opt : m? with _ | pm
    · rw [encode_option_none_len]; omega
    · rw [encode_option_some_len]; have := hm pm hm_opt; omega
  have htot : (BitCodec.encode (some (RecvResult.accepted t' i' m?))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25 + 251 := by
    rw [encode_option_some_len]
    have hrr : BitCodec.encode (RecvResult.accepted t' i' m?) =
        BitCodec.encode (some (t', i', m?)) := rfl
    rw [hrr, encode_option_some_len, encode_prod_len, encode_prod_len]
    dsimp only at hm_len ⊢
    omega
  dsimp only [fig8AnsCap]
  exact ⟨by omega, by omega⟩

theorem skipKeys_index_bound {G : ℕ → PRGScheme (BitVec 256) (BitVec 256 × BitVec 256)} :
    ∀ (cnt : ℕ) (ck : BitVec 256) (idx : ℕ) (acc : List (ℕ × BitVec 256)) {B : ℕ},
      idx + cnt < B → (∀ kv ∈ acc, kv.1 < B) →
      ∀ kv ∈ (skipKeys G cnt ck idx acc).2, kv.1 < B
  | 0, _, _, acc, _, _, hacc, kv, hkv => hacc kv hkv
  | cnt + 1, ck, idx, acc, B, hB, hacc, kv, hkv => by
      dsimp only [skipKeys] at hkv
      refine skipKeys_index_bound cnt _ (idx + 1) _ (by omega) (fun kv' hkv' => ?_) kv hkv
      rcases List.mem_cons.mp hkv' with rfl | hmem
      · dsimp only; omega
      · exact hacc kv' hmem

/-- Step preservation for `(fsAtomicB C ℓ encT idOf B0).receive` on an externally revealed receiver
state `v` whose indices start below `B` (rather than `0`). -/
theorem fsAtomicB_receive_ext_wfit {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B0 B : ℕ)
    {v v' : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {hdr : Header Pt} {cIdx : ℕ} {wsc : LibsignalCiphertextWithSalt32}
    {rawIdx : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (hlast : v.lastIndex < B)
    (hsk : ∀ kv ∈ v.skippedKeys, kv.1 < B)
    (hrec : (fsAtomicB C ℓ encT idOf B0).receive v hdr (cIdx, wsc) = some (v', rawIdx, pm)) :
    v'.lastIndex < B + (maxForwardJumps + 1) ∧
      (∀ kv ∈ v'.skippedKeys, kv.1 < B + (maxForwardJumps + 1)) ∧
      v'.skippedKeys.length ≤ v.skippedKeys.length + maxForwardJumps ∧
      (BitCodec.encode pm).length ≤ 9 * wsc.1.1.length + 8 * ℓ + 291 := by
  have htake_sub : ∀ kv ∈ v.skippedKeys.take B0, kv.1 < B :=
    fun kv hkv => hsk kv (List.mem_of_mem_take hkv)
  have htake_len : (v.skippedKeys.take B0).length ≤ v.skippedKeys.length :=
    List.length_take_le' _ _
  have hmsg : (BitCodec.encode pm).length ≤ 9 * wsc.1.1.length + 8 * ℓ + 291 := by
    have hpub : lPubOf protoSignalCodec wsc = some pm.1 := by
      dsimp only [fsAtomicB, fsAtomic, fromAEADPRG, CryptoGames.AEADScheme.movePubPartToAD] at hrec
      rcases hlk : (v.skippedKeys.take B0).lookup cIdx with _ | key <;>
        rw [hlk] at hrec <;> dsimp only at hrec
      · split_ifs at hrec
        rcases hlp : lPubOf protoSignalCodec wsc with _ | pub <;>
          rw [hlp] at hrec <;> dsimp only at hrec
        · cases hrec
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hrec
          obtain ⟨_, ⟨_, _, rfl⟩, _, _, rfl⟩ := hrec
          rfl
      · rcases hlp : lPubOf protoSignalCodec wsc with _ | pub <;>
          rw [hlp] at hrec <;> dsimp only at hrec
        · cases hrec
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hrec
          obtain ⟨_, ⟨_, _, rfl⟩, _, _, rfl⟩ := hrec
          rfl
    have h1 := lPubOf_protoSignalCodec_encode_le hpub
    rw [encode_prod_len (p := pm), encode_plain_len]
    omega
  dsimp only [fsAtomicB, fsAtomic, fromAEADPRG] at hrec
  rcases hlk : (v.skippedKeys.take B0).lookup cIdx with _ | key
  · rw [hlk] at hrec
    split_ifs at hrec with hbad
    have hnot := not_or.mp hbad
    rcases hdec : ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)).dec
        ((lChainPRG C.F (cIdx - 1)).gen
          (skipKeys (lChainPRG C.F) (cIdx - v.lastIndex - 1) v.chainKey v.lastIndex
            (v.skippedKeys.take B0)).1).2
        (cIdx, hdr) wsc with _ | m'
    · rw [hdec] at hrec; cases hrec
    · rw [hdec] at hrec
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
      obtain ⟨rfl, -, -⟩ := hrec
      dsimp only
      refine ⟨by omega, ?_, ?_, hmsg⟩
      · intro kv hkv
        exact skipKeys_index_bound (cIdx - v.lastIndex - 1) v.chainKey v.lastIndex
          (v.skippedKeys.take B0) (by omega)
          (fun kv' hkv' => lt_trans (htake_sub kv' hkv') (by omega)) kv hkv
      · rw [Computational.Proofs.ReductionDsl.Fig8Atomic.skipKeys_length]
        omega
  · rw [hlk] at hrec; dsimp only at hrec
    rcases hdec : ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)).dec
        key (cIdx, hdr) wsc with _ | m'
    · rw [hdec] at hrec; cases hrec
    · rw [hdec] at hrec
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
      obtain ⟨rfl, -, -⟩ := hrec
      dsimp only
      refine ⟨by omega, ?_,
        ((List.length_filter_le _ _).trans htake_len).trans (Nat.le_add_right _ _), hmsg⟩
      intro kv hkv
      exact lt_trans (htake_sub kv (List.mem_of_mem_filter hkv)) (by omega)

theorem allWFPathsQ_sample_true {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)}
    (hIU : ∀ n, I'.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (Fin (n + 1))))
    (WF_W : ∀ t : W.Domain, W.Range t → Prop)
    {Γ' : List (Ty S')} (s : I'.smp.Samp) (e : Expr O' Γ' (I'.smp.sDom s)) (ρ : Env Γ') :
    AllWFPathsQ WF_W 0 (fun _ => True) ((Comp.sample (O := O') (I := I') s e).eval ρ) :=
  allWFPathsQ_noQuery_true hIU WF_W (Comp.sample s e) rfl ρ

/-! ### 5.2 Generic Group C Engine (`GenHooksCWFit`) and `redFSPriv` / `redFSPrivCoin` -/

abbrev fig8GenVpTy (ℓ : ℕ) (Pt : Type) (γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)) :
    Ty (fig8CkaSig ℓ Pt) :=
  @vpTblTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    γvT svT ssvT rsvT

/-- Generalized per-party state invariant on `fig8GenVpTy` parameterized by local `SS`/`RS`
extractors (`locSS`, `locRS`) and an optional per-party side condition `VpExtra`. -/
@[expose] def GenVpWFit {ℓ : ℕ} {Pt : Type} {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    (locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256)))
    (locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop)
    (m : ℕ) (vp : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote) : Prop :=
  vp.2.2.2.2.2.2 ≤ m ∧
    (∀ ssv, vp.2.2.1 = some ssv → ∀ ss, locSS ssv = some ss → ss.lastIndex ≤ m) ∧
    (∀ ep > vp.2.2.2.2.2.2, vp.2.2.2.1 ep = none) ∧
    (∀ ep rsv, vp.2.2.2.1 ep = some rsv → ∀ rs, locRS rsv = some rs →
      RSReach maxForwardJumps m rs) ∧
    vrSkippedSum vp.2.2.2.2.2.2 (fun ep => (vp.2.2.2.1 ep).bind locRS) ≤ m * maxForwardJumps ∧
    VpExtra vp

theorem GenVpWFit.mono {ℓ : ℕ} {Pt : Type} {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {m m' : ℕ} (hm : m ≤ m') {vp : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote}
    (h : GenVpWFit locSS locRS VpExtra m vp) :
    GenVpWFit locSS locRS VpExtra m' vp := by
  obtain ⟨htc, hvs, hnone, hvr, hsk, hex⟩ := h
  exact ⟨le_trans htc hm, fun ssv hv ss hss => le_trans (hvs ssv hv ss hss) hm, hnone,
    fun ep rsv hv rs hrs => (hvr ep rsv hv rs hrs).mono hm,
    le_trans hsk (Nat.mul_le_mul_right _ hm), hex⟩

/-- Generalized `cGsTy` invariant for Group C, tracking both `GenVpWFit` and the bit-length bound
`(BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n` on recorded in-transit messages. -/
@[expose] def GenGsWFit {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    (locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256)))
    (locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop)
    (n q k : ℕ)
    (g : (@cGsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)).denote) : Prop :=
  GenVpWFit locSS locRS VpExtra (q - k) g.1.1 ∧
    GenVpWFit locSS locRS VpExtra (q - k) g.1.2 ∧
    g.2.2.2.1.1 ≤ q - k ∧ g.2.2.2.1.2 ≤ q - k ∧
    g.2.2.2.2.1.1 ≤ q - k ∧ g.2.2.2.2.1.2 ≤ q - k ∧
    ∀ r ∈ g.2.2.2.2.2.2.1,
      r.1.2.1 ≤ q - k ∧ r.1.2.2 ≤ q - k ∧ (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n

theorem GenGsWFit.mono {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {n q k k' : ℕ} (hk : k' ≤ k)
    {g : (@cGsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)).denote}
    (h : GenGsWFit locSS locRS VpExtra n q k g) :
    GenGsWFit locSS locRS VpExtra n q k' g := by
  have hm : q - k ≤ q - k' := by omega
  obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htr⟩ := h
  exact ⟨hA.mono hm, hB.mono hm, le_trans hepA hm, le_trans hepB hm,
    le_trans hidxA hm, le_trans hidxB hm,
    fun r hr => ⟨le_trans (htr r hr).1 hm, le_trans (htr r hr).2.1 hm, (htr r hr).2.2⟩⟩

theorem GenGsWFit.of_fields_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {n q k : ℕ}
    {g g' : (@cGsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)).denote}
    (h1 : g'.1 = g.1) (hEp : g'.2.2.2.1 = g.2.2.2.1) (hIdx : g'.2.2.2.2.1 = g.2.2.2.2.1)
    (hTr : ∀ r ∈ g'.2.2.2.2.2.2.1, r ∈ g.2.2.2.2.2.2.1)
    (hg : GenGsWFit locSS locRS VpExtra n q k g) :
    GenGsWFit locSS locRS VpExtra n q k g' := by
  obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htr⟩ := hg
  exact ⟨h1 ▸ hA, h1 ▸ hB, hEp ▸ hepA, hEp ▸ hepB, hIdx ▸ hidxA, hIdx ▸ hidxB,
    fun r hr => htr r (hTr r hr)⟩

theorem genGsWFit_pGet_st {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {n q k : ℕ}
    {g : (@cGsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)).denote}
    (hg : GenGsWFit locSS locRS VpExtra n q k g) (p : Bool) :
    GenVpWFit locSS locRS VpExtra (q - k) (if p then g.1.2 else g.1.1) := by
  cases p
  · exact hg.1
  · exact hg.2.1

section GenPureSteps

theorem gen_cGsSetWin_wfit {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {O' : Ops (fig8CkaSig ℓ Pt)}
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {n q k : ℕ} {Γ'}
    (sE : Expr O' Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (wE : Expr O' Γ' .bool) (ρ : Env Γ')
    (hs : GenGsWFit locSS locRS VpExtra n q k (sE.eval ρ)) :
    GenGsWFit locSS locRS VpExtra n q k ((cGsSetWin sE wE).eval ρ) :=
  GenGsWFit.of_fields_eq rfl rfl rfl (fun _ hr => hr) hs

theorem gen_cGs_ite_setWin_wfit {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {O' : Ops (fig8CkaSig ℓ Pt)}
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {n q k : ℕ} {Γ'}
    (condE : Expr O' Γ' .bool)
    (gE : Expr O' Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))) (ρ : Env Γ')
    (hg : GenGsWFit locSS locRS VpExtra n q k (gE.eval ρ)) :
    GenGsWFit locSS locRS VpExtra n q k ((Expr.ite condE (cGsSetWin gE (.bool true)) gE).eval ρ) := by
  rw [ite_eval]
  cases condE.eval ρ <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact hg
  · exact gen_cGsSetWin_wfit _ _ _ hg

theorem gen_cGsSetStP_wfit {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {O' : Ops (fig8CkaSig ℓ Pt)}
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {n q k : ℕ} {Γ'}
    (sE : Expr O' Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr O' Γ' .bool)
    (stE : Expr O' Γ' (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))
    (ρ : Env Γ')
    (hs : GenGsWFit locSS locRS VpExtra n q k (sE.eval ρ))
    (hst : GenVpWFit locSS locRS VpExtra (q - k) (stE.eval ρ)) :
    GenGsWFit locSS locRS VpExtra n q k ((cGsSetStP sE pE stE).eval ρ) := by
  obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htr⟩ := hs
  unfold cGsSetStP GenGsWFit
  dsimp only [cGsMk, cGsEpoch, cGsIdx, cGsTrans, Expr.eval, Expr.v0, Env.get_cons_zero]
  rw [pSet_eval]
  dsimp only [cGsSt, Expr.eval, Expr.v0, Env.get_cons_zero]
  by_cases hp : pE.eval ρ = true
  · simp only [hp, ↓reduceIte]
    exact ⟨hA, hst, hepA, hepB, hidxA, hidxB, htr⟩
  · have hpf : (pE.eval ρ : Bool) = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hst, hB, hepA, hepB, hidxA, hidxB, htr⟩

theorem gen_cLeakE_fields {ℓ : ℕ} {Pt : Type}
    {O' : Ops (fig8CkaSig ℓ Pt)}
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)} {Γ'}
    (sE : Expr O' Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (lE : Expr O' Γ' .nat) (ρ : Env Γ') :
    ((CryptoGames.SM.Engine.cLeakE sE lE).eval ρ).1 = (sE.eval ρ).1 ∧
      ((CryptoGames.SM.Engine.cLeakE sE lE).eval ρ).2.2.2.1 = (sE.eval ρ).2.2.2.1 ∧
      ((CryptoGames.SM.Engine.cLeakE sE lE).eval ρ).2.2.2.2.1 = (sE.eval ρ).2.2.2.2.1 ∧
      ((CryptoGames.SM.Engine.cLeakE sE lE).eval ρ).2.2.2.2.2.2.1 =
        (sE.eval ρ).2.2.2.2.2.2.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [CryptoGames.SM.Engine.cLeakE, cGsMk, cGsSt, Expr.eval, Expr.v0, Env.get_cons_zero]
  · simp only [CryptoGames.SM.Engine.cLeakE, cGsMk, cGsEpoch, Expr.eval, Expr.v0, Env.get_cons_zero]
  · simp only [CryptoGames.SM.Engine.cLeakE, cGsMk, cGsIdx, Expr.eval, Expr.v0, Env.get_cons_zero]
  · simp only [CryptoGames.SM.Engine.cLeakE, cGsMk, cGsTrans, Expr.eval, Expr.v0, Env.get_cons_zero]

theorem gen_cDeleteE_fields {ℓ : ℕ} {Pt : Type}
    {O' : Ops (fig8CkaSig ℓ Pt)}
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)} (L : ℕ) {Γ'}
    (sE : Expr O' Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (posE : Expr O' Γ' (.prod .bool (.prod .nat .nat))) (ρ : Env Γ') :
    ((cDeleteE L sE posE).eval ρ).1 = (sE.eval ρ).1 ∧
      ((cDeleteE L sE posE).eval ρ).2.2.2.1 = (sE.eval ρ).2.2.2.1 ∧
      ((cDeleteE L sE posE).eval ρ).2.2.2.2.1 = (sE.eval ρ).2.2.2.2.1 ∧
      (∀ r ∈ ((cDeleteE L sE posE).eval ρ).2.2.2.2.2.2.1, r ∈ (sE.eval ρ).2.2.2.2.2.2.1) := by
  refine ⟨?_, ?_, ?_, fun r hr => ?_⟩
  · simp only [cDeleteE, cGsMk, cGsSt, Expr.eval, Expr.v0, Env.get_cons_zero]
  · simp only [cDeleteE, cGsMk, cGsEpoch, Expr.eval, Expr.v0, Env.get_cons_zero]
  · simp only [cDeleteE, cGsMk, cGsIdx, Expr.eval, Expr.v0, Env.get_cons_zero]
  · dsimp only [cDeleteE, cGsMk, cGsTrans, Expr.eval, Expr.v0, Env.get_cons_zero] at hr
    refine List.mem_of_mem_take (foldr_sublist _ (fun a acc x hx => ?_) _ hr)
    dsimp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hx
    exact mem_if_cons_or hx

theorem gen_cAcceptE_wfit {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {O' : Ops (fig8CkaSig ℓ Pt)}
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {L n q k : ℕ} {Γ'}
    (sE : Expr O' Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr O' Γ' .bool)
    (newE : Expr O' Γ' (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))
    (posE : Expr O' Γ' (.prod .bool (.prod .nat .nat)))
    (ρ : Env Γ')
    (hs : GenGsWFit locSS locRS VpExtra n q k (sE.eval ρ))
    (hnew : GenVpWFit locSS locRS VpExtra (q - k) (newE.eval ρ))
    (hpos_ep : (posE.eval ρ).2.1 ≤ q - k) :
    GenGsWFit locSS locRS VpExtra n q k ((cAcceptE L sE pE newE posE).eval ρ) := by
  obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htr⟩ := hs
  dsimp only [cGsTy, Ty.denote] at hepA hepB hpos_ep
  unfold cAcceptE
  rw [letE_eval, pair_eval, pair_eval, pair_eval]
  generalize hdel : (cDeleteE L sE posE).eval ρ = del
  have ⟨hd_st, hd_ep, hd_idx, hd_tr⟩ := hdel ▸ gen_cDeleteE_fields L sE posE ρ
  unfold GenGsWFit
  dsimp only [cGsMk, cGsIdx, cGsTrans, Expr.eval, Expr.v0, Env.get_cons_zero, cGsTy, Ty.denote]
  rw [pSet_eval, pSet_eval]
  dsimp only [cGsSt, cGsEpoch, Expr.eval, Expr.v0, Env.get_cons_zero]
  rw [hd_st, hd_ep, hd_idx]
  by_cases hp : pE.eval ρ = true
  · simp only [hp, ↓reduceIte]
    refine ⟨hA, hnew, hepA, maxN_eval_le _ _ _ ?_ ?_, hidxA, hidxB, fun r hr => htr r (hd_tr r hr)⟩
    · rw [pGet_eval_ite]
      dsimp only [cGsEpoch, Expr.eval, Expr.v0, Env.get_cons_zero]
      simp only [hd_ep, ↓reduceIte]
      exact hepB
    · dsimp only [posEpoch, Expr.eval, Expr.v0, Env.get_cons_zero]
      exact hpos_ep
  · have hpf : (pE.eval ρ : Bool) = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hnew, hB, maxN_eval_le _ _ _ ?_ ?_, hepB, hidxA, hidxB, fun r hr => htr r (hd_tr r hr)⟩
    · rw [pGet_eval_ite]
      dsimp only [cGsEpoch, Expr.eval, Expr.v0, Env.get_cons_zero]
      simp only [hd_ep, Bool.false_eq_true, ↓reduceIte]
      exact hepA
    · dsimp only [posEpoch, Expr.eval, Expr.v0, Env.get_cons_zero]
      exact hpos_ep

theorem gen_cAfterCorrE_wfit {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {O' : Ops (fig8CkaSig ℓ Pt)}
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {L n q k : ℕ} {Γ'}
    (sE : Expr O' Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr O' Γ' .bool) (ρ : Env Γ')
    (hs : GenGsWFit locSS locRS VpExtra n q k (sE.eval ρ)) :
    GenGsWFit locSS locRS VpExtra n q k ((cAfterCorrE L sE pE).eval ρ) := by
  unfold cAfterCorrE
  rw [letE_eval, pair_eval]
  refine GenGsWFit.of_fields_eq ?_ ?_ ?_ (fun _ hr => ?_) hs
  · simp only [cGsMk, cGsSt, Expr.eval, Expr.v0, Env.get_cons_zero]
    exact (gen_cLeakE_fields _ _ _).1
  · simp only [cGsMk, cGsEpoch, Expr.eval, Expr.v0, Env.get_cons_zero]
    exact (gen_cLeakE_fields _ _ _).2.1
  · simp only [cGsMk, cGsIdx, Expr.eval, Expr.v0, Env.get_cons_zero]
    exact (gen_cLeakE_fields _ _ _).2.2.1
  · simp only [cGsMk, cGsTrans, Expr.eval, Expr.v0, Env.get_cons_zero] at hr
    rw [(gen_cLeakE_fields _ _ _).2.2.2] at hr
    exact hr

theorem gen_cEpMgmtE_step {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {O' : Ops (fig8CkaSig ℓ Pt)}
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {Γ'} (Δ qep n q k : ℕ) (hk : k < q)
    (sE : Expr O' Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE uE : Expr O' Γ' .bool) (ρ : Env Γ')
    (hs : GenGsWFit locSS locRS VpExtra n q (k + 1) (sE.eval ρ))
    {s1 : (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)).denote}
    (heq : (cEpMgmtE Δ qep sE pE uE).eval ρ = some s1) :
    s1.1 = (sE.eval ρ).1 ∧
      s1.2.2.2.1.1 ≤ q - k ∧ s1.2.2.2.1.2 ≤ q - k ∧
      (if pE.eval ρ then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) ≤ q - (k + 1) ∧
      (if pE.eval ρ then s1.2.2.2.2.1.1 else s1.2.2.2.2.1.2) ≤ q - k ∧
      s1.2.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.2.1 := by
  obtain ⟨_, _, hepA, hepB, hidxA, hidxB, _⟩ := hs
  dsimp only [cGsTy, Ty.denote] at hepA hepB hidxA hidxB
  unfold cEpMgmtE at heq
  rw [letE_eval, pair_eval, pair_eval, ite_eval] at heq
  split_ifs at heq with h1
  · rw [ite_eval] at heq
    split_ifs at heq with h2
    · cases heq
    · rw [letE_eval, ite_eval, some_eval, Option.some.injEq] at heq
      set ρ₁ := Env.cons (t := .prod (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)) (.prod .bool .bool))
        (sE.eval ρ, pE.eval ρ, uE.eval ρ) ρ
      have hmid_fields : ∀ (m : (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)).denote),
          m.1 = (sE.eval ρ).1 →
          m.2.2.2.1 = (sE.eval ρ).2.2.2.1 →
          m.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.1 →
          m.2.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.2.1 →
          (cGsMk (O' := O') (cGsSt .v0) (cGsB .v0) (cGsWin .v0)
            (pSet (cGsEpoch .v0) (.fst (.snd .v1)) (.add (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
            (pSet (cGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
            (cGsTL .v0) (cGsTrans .v0) (cGsChall .v0) (cGsComp .v0)
            (cGsMaxAcc .v0) (cGsLeaks .v0) (cGsCorrs .v0)).eval (.cons m ρ₁) = s1 →
          s1.1 = (sE.eval ρ).1 ∧
            s1.2.2.2.1.1 ≤ q - k ∧ s1.2.2.2.1.2 ≤ q - k ∧
            (if pE.eval ρ then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) ≤ q - (k + 1) ∧
            (if pE.eval ρ then s1.2.2.2.2.1.1 else s1.2.2.2.2.1.2) ≤ q - k ∧
            s1.2.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.2.1 := by
        intro m hm1 hmEp hmIdx hmTr hm_eq
        subst hm_eq
        dsimp only [ρ₁, cGsMk, cGsSt, cGsEpoch, cGsIdx, cGsTrans, pSet, pGet,
          Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, cGsTy, Ty.denote]
        rw [hm1, hmEp, hmIdx, hmTr]
        by_cases hp : pE.eval ρ = true
        · simp only [hp, ↓reduceIte]
          exact ⟨trivial, by omega, by omega, by omega, by omega, trivial⟩
        · have hpf : (pE.eval ρ : Bool) = false := Bool.eq_false_iff.mpr hp
          simp only [hpf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, by omega, by omega, by omega, by omega, trivial⟩
      split_ifs at heq
      · obtain ⟨hl1, hlEp, hlIdx, hlTr⟩ := gen_cLeakE_fields (O' := O') (.fst .v0)
          (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)) ρ₁
        exact hmid_fields _ hl1 hlEp hlIdx hlTr heq
      · exact hmid_fields _ rfl rfl rfl rfl heq
  · rw [ite_eval] at heq
    split_ifs at heq with h2
    · cases heq
    · simp only [Option.some.injEq, Expr.eval, Expr.v0, Env.get_cons_zero] at heq
      subst heq
      dsimp only [cGsTy, Ty.denote]
      by_cases hp : pE.eval ρ = true
      · simp only [hp, ↓reduceIte]
        exact ⟨trivial, by omega, by omega, by omega, by omega, trivial⟩
      · have hpf : (pE.eval ρ : Bool) = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, by omega, by omega, by omega, by omega, trivial⟩

theorem gen_cRecordE_wfit {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {O' : Ops (fig8CkaSig ℓ Pt)}
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    (L Δ n q k : ℕ) {Γ'}
    (sE : Expr O' Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr O' Γ' .bool)
    (stE : Expr O' Γ' (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))
    (recE : Expr O' Γ' (.prod (.prod .bool (.prod .nat .nat))
      (.prod (.base .msg) (CkaHdrCtT ℓ Pt))))
    (isChE : Expr O' Γ' .bool)
    (ρ : Env Γ')
    (hOther : GenVpWFit locSS locRS VpExtra (q - k)
      (if pE.eval ρ then (sE.eval ρ).1.1 else (sE.eval ρ).1.2))
    (hst : GenVpWFit locSS locRS VpExtra (q - k) (stE.eval ρ))
    (hep : (sE.eval ρ).2.2.2.1.1 ≤ q - k ∧ (sE.eval ρ).2.2.2.1.2 ≤ q - k)
    (hidx_other : (if pE.eval ρ then (sE.eval ρ).2.2.2.2.1.1 else (sE.eval ρ).2.2.2.2.1.2) ≤ q - k)
    (hrec : (recE.eval ρ).1.2.1 ≤ q - k ∧
      (recE.eval ρ).1.2.2 ≤ q - k ∧
      (BitCodec.encode (recE.eval ρ).2.1).length ≤ sessQueryMaxF8 ℓ n)
    (htr : ∀ r ∈ (sE.eval ρ).2.2.2.2.2.2.1,
      r.1.2.1 ≤ q - k ∧ r.1.2.2 ≤ q - k ∧ (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n) :
    GenGsWFit locSS locRS VpExtra n q k ((cRecordE L Δ sE pE stE recE isChE).eval ρ) := by
  have hSt : ((cRecordE L Δ sE pE stE recE isChE).eval ρ).1 =
      if pE.eval ρ then ((sE.eval ρ).1.1, stE.eval ρ) else (stE.eval ρ, (sE.eval ρ).1.2) := by
    dsimp only [cRecordE, cGsMk, Expr.eval, Expr.v0, Env.get_cons_zero]
    rw [pSet_eval]
    rfl
  have hEp : ((cRecordE L Δ sE pE stE recE isChE).eval ρ).2.2.2.1 = (sE.eval ρ).2.2.2.1 := rfl
  have hIdx : ((cRecordE L Δ sE pE stE recE isChE).eval ρ).2.2.2.2.1 =
      if pE.eval ρ then ((sE.eval ρ).2.2.2.2.1.1, (recE.eval ρ).1.2.2)
      else ((recE.eval ρ).1.2.2, (sE.eval ρ).2.2.2.2.1.2) := by
    dsimp only [cRecordE, cGsMk, Expr.eval, Expr.v0, Env.get_cons_zero]
    rw [pSet_eval]
    rfl
  have hTr : ((cRecordE L Δ sE pE stE recE isChE).eval ρ).2.2.2.2.2.2.1 =
      (recE.eval ρ) :: (sE.eval ρ).2.2.2.2.2.2.1 := rfl
  unfold GenGsWFit
  rw [hSt, hEp, hIdx, hTr]
  by_cases hp : pE.eval ρ = true
  · simp only [hp, ↓reduceIte] at hOther hidx_other ⊢
    refine ⟨hOther, hst, hep.1, hep.2, hidx_other, hrec.2.1, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact hrec
    · exact htr r hmem
  · have hpf : (pE.eval ρ : Bool) = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hOther hidx_other ⊢
    refine ⟨hst, hOther, hep.1, hep.2, hrec.2.1, hidx_other, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact hrec
    · exact htr r hmem

end GenPureSteps

section GenEngineSteps

variable
  {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}

local notation "OO_gc" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0

/-- Generic Group-C `HooksC` contract under `AllWFPathsG WF_W useQ`, shared by `hooksFSC` (`redFSPriv`,
`redFSPrivCoin`) and `hooksFSMultiBucketAuthC` (`redFSAuth`). -/
structure GenHooksCWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    (useQ : Bool)
    (WF_W : ∀ t : W.Domain, W.Range t → Prop)
    (w n q : ℕ)
    (locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256)))
    (locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop)
    (HsInv : ℕ → hsT.denote → Prop)
    (hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT) : Prop where
  hs_mono : ∀ {m m'}, m ≤ m' → ∀ {h}, HsInv m h → HsInv m' h
  vpExtra_setVS : ∀ {vp : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote}
    {σ' : svT.denote} {ssv : ssvT.denote} {γ' : γvT.denote} {tMsg : Option Pt} {tc' : ℕ},
    VpExtra vp →
    VpExtra (vp.1, σ', some ssv, vp.2.2.2.1, γ', tMsg, tc')
  vpExtra_setVR_same : ∀ {vp : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote}
    {t0 : ℕ} {rsv rsv' : rsvT.denote},
    VpExtra vp → vp.2.2.2.1 t0 = some rsv → (locRS rsv' = none → locRS rsv = none) →
    VpExtra (vp.1, vp.2.1, vp.2.2.1, Function.update vp.2.2.2.1 t0 (some rsv'),
      vp.2.2.2.2.1, vp.2.2.2.2.2.1, vp.2.2.2.2.2.2)
  startSend_wf : ∀ {m : ℕ} {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (γE : Expr OO_gc Γ' γvT)
    (σE : Expr OO_gc Γ' svT)
    (rE : Expr OO_gc Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ'),
    HsInv m (hE.eval ρ) →
    AllWFPathsG WF_W useQ 0
      (fun res => HsInv m res.2 ∧
        ∀ x, res.1 = some x → ∀ ss, locSS x.2.2.2 = some ss → ss.lastIndex = 0)
      ((hk.startSend hE ctxE pE tE γE σE rE).eval ρ)
  startRecv_wf : ∀ {m : ℕ} {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (γE : Expr OO_gc Γ' γvT)
    (σE : Expr OO_gc Γ' svT)
    (tnE : Expr OO_gc Γ' (.base .t))
    (ρ : Env Γ')
    (vp : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote),
    HsInv m (hE.eval ρ) →
    VpExtra vp →
    tE.eval ρ = vp.2.2.2.2.2.2 + 1 →
    AllWFPathsG WF_W useQ 0
      (fun res => HsInv m res.2 ∧
        ∀ x, res.1 = some (some x) →
          (∀ rs, locRS x.2.2 = some rs →
            RSReach maxForwardJumps 0 rs ∧ rs.skippedKeys.length = 0) ∧
          VpExtra (vp.1, x.2.1, vp.2.2.1, Function.update vp.2.2.2.1 (tE.eval ρ) (some x.2.2),
            x.1, vp.2.2.2.2.2.1, tE.eval ρ))
      ((hk.startRecv hE ctxE pE tE γE σE tnE).eval ρ)
  fsSend_wf : ∀ {m : ℕ} (_hm : m < q) {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (ssvE : Expr OO_gc Γ' ssvT)
    (hdrE : Expr OO_gc Γ' (CkaHdrT ℓ Pt))
    (mE : Expr OO_gc Γ' (.base .msg))
    (pairE : Expr OO_gc Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ'),
    HsInv m (hE.eval ρ) →
    (∀ ss, locSS (ssvE.eval ρ) = some ss → ss.lastIndex ≤ m) →
    (hdrE.eval ρ).1 < 2 ^ 60 →
    AllWFPathsG WF_W useQ 2
      (fun res => HsInv (m + 1) res.2 ∧
        ∀ ssv' ct, res.1 = some (ssv', ct) →
          (∀ ss', locSS ssv' = some ss' → ss'.lastIndex ≤ m + 1) ∧
          ct.1 < 2 ^ 60 ∧
          (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
          (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .ch)
      ((hk.fsSend hE ctxE pE tE ssvE hdrE mE pairE).eval ρ)
  fsRecv_wf : ∀ {m : ℕ} (_hm : m < q) {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (rsvE : Expr OO_gc Γ' rsvT)
    (hdrE : Expr OO_gc Γ' (CkaHdrT ℓ Pt))
    (eE : Expr OO_gc Γ' (.base .ct))
    (recE : Expr OO_gc Γ' (.opt (.prod (.prod .bool (.prod .nat .nat))
      (.prod (.base .msg) (CkaHdrCtT ℓ Pt)))))
    (ρ : Env Γ'),
    HsInv m (hE.eval ρ) →
    (∀ rs, locRS (rsvE.eval ρ) = some rs → RSReach maxForwardJumps m rs) →
    (hdrE.eval ρ).1 < 2 ^ 60 →
    (eE.eval ρ).1 < 2 ^ 60 →
    9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n →
    (∀ r, recE.eval ρ = some r → (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n) →
    AllWFPathsG WF_W useQ 2
      (fun res => HsInv (m + 1) res.2 ∧
        ∀ rsv' msgIdx pm, res.1 = some (some (rsv', msgIdx, pm)) →
          (∀ rs', locRS rsv' = some rs' → RSReach maxForwardJumps (m + 1) rs') ∧
          (locRS rsv' = none → locRS (rsvE.eval ρ) = none) ∧
          (match locRS rsv' with | none => 0 | some rs' => rs'.skippedKeys.length) ≤
            (match locRS (rsvE.eval ρ) with | none => 0 | some rs => rs.skippedKeys.length) +
              maxForwardJumps ∧
          msgIdx < 2 ^ 60 ∧
          (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
      ((hk.fsRecv hE ctxE pE tE rsvE hdrE eE recE).eval ρ)
  commit_wf : ∀ {m : ℕ} {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr OO_gc Γ' .bool)
    (oldE newE : Expr OO_gc Γ' (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))
    (ρ : Env Γ'),
    HsInv m (hE.eval ρ) →
    GenVpWFit locSS locRS VpExtra m (newE.eval ρ) →
    AllWFPathsG WF_W useQ 0
      (fun res => HsInv m res.2 ∧
        ∀ vp', res.1 = some vp' → GenVpWFit locSS locRS VpExtra m vp')
      ((hk.commit hE ctxE pE oldE newE).eval ρ)
  reveal_wf : ∀ {m : ℕ} (_hm : m < q) {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr OO_gc Γ' .bool)
    (vpE : Expr OO_gc Γ' (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))
    (ρ : Env Γ') (P : Party),
    HsInv m (hE.eval ρ) →
    GenVpWFit locSS locRS VpExtra m (vpE.eval ρ) →
    AllWFPathsG WF_W useQ 2
      (fun res => HsInv (m + 1) res.2 ∧
        ∀ ps, res.1 = some ps →
          sharedWF_f8 Pt ℓ w n q (.inr P) (some (ckaPsDec ps)))
      ((hk.reveal hE ctxE pE vpE).eval ρ)

theorem vrSkippedSum_bind_update_le {tc t0 : ℕ} {α : Type}
    {vr : ℕ → Option α}
    {locRS : α → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {rsv rsv' : α}
    (hv : vr t0 = some rsv)
    (hgrow : (match locRS rsv' with | none => 0 | some rs' => rs'.skippedKeys.length) ≤
      (match locRS rsv with | none => 0 | some rs => rs.skippedKeys.length) + maxForwardJumps) :
    vrSkippedSum tc (fun ep => (Function.update vr t0 (some rsv') ep).bind locRS) ≤
      vrSkippedSum tc (fun ep => (vr ep).bind locRS) + maxForwardJumps := by
  unfold vrSkippedSum
  suffices ∀ (xs : List ℕ), xs.Nodup →
      (xs.map fun ep =>
        match (Function.update vr t0 (some rsv') ep).bind locRS with
        | none => 0
        | some rs => rs.skippedKeys.length).sum ≤
      (xs.map fun ep =>
        match (vr ep).bind locRS with
        | none => 0
        | some rs => rs.skippedKeys.length).sum + maxForwardJumps by
    exact this (List.range (tc + 1)) List.nodup_range
  intro xs hnd
  induction xs with
  | nil => simp
  | cons ep rest ih =>
      obtain ⟨hnotmem, hnd_rest⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases he : ep = t0
      · subst he
        rw [Function.update_self, hv]
        have hrest_eq :
            (rest.map fun e =>
              match (Function.update vr ep (some rsv') e).bind locRS with
              | none => 0
              | some rs => rs.skippedKeys.length) =
            (rest.map fun e =>
              match (vr e).bind locRS with
              | none => 0
              | some rs => rs.skippedKeys.length) := by
          refine List.map_congr_left fun e he_mem => ?_
          have hne : e ≠ ep := fun h => hnotmem (h ▸ he_mem)
          rw [Function.update_of_ne hne]
        rw [hrest_eq]
        dsimp only [Option.bind] at hgrow ⊢
        omega
      · rw [Function.update_of_ne he]
        have ih' := ih hnd_rest
        omega

theorem gen_vSendStep1C_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {w n q : ℕ}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {HsInv : ℕ → hsT.denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    {m : ℕ} {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr OO_gc Γ' .bool)
    (sE : Expr OO_gc Γ' (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))
    (rE : Expr OO_gc Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ')
    (hh : HsInv m (hE.eval ρ))
    (hs : GenVpWFit locSS locRS VpExtra m (sE.eval ρ)) :
    AllWFPathsG WF_W useQ 0
      (fun step => HsInv m step.2 ∧
        ∀ s1, step.1 = some s1 →
          GenVpWFit locSS locRS VpExtra (m + 1) s1 ∧
          ∀ ssv, s1.2.2.1 = some ssv → ∀ ss, locSS ssv = some ss → ss.lastIndex ≤ m)
      ((vSendStep1C hk hE ctxE pE sE rE).eval ρ) := by
  have ⟨htc, hvs, hnone, hvr, hsk, hex⟩ := hs
  dsimp only [fig8GenVpTy, vpTblTy, vpTy, Ty.denote] at htc hvs hnone hvr hsk
  unfold vSendStep1C
  rw [eval_bind_ret]
  refine allWFPathsG_ite (fun _ => ?_) (fun _ => ?_)
  · rw [eval_bind]
    refine allWFPathsG_bind_00 (hHk.startSend_wf (m := m) _ _ _ _ _ _ _ _
      (by ewf hh))
      fun ⟨ssOpt, h1⟩ ⟨hh1, hss⟩ => ?_
    refine allWFPathsG_caseOpt
      (fun _ => allWFPathsG_ret
        ⟨by ewf hh1,
         fun _ h => (opt_none_ne_some h).elim⟩)
      (fun ⟨γ', tMsg, σ', ssv0⟩ hss_eq => ?_)
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hss_eq
    have hss0 := hss (γ', tMsg, σ', ssv0) hss_eq
    refine allWFPathsG_ret ⟨by ewf hh1,
      fun s1 hs1 => ?_⟩
    dsimp only [vpMk, vpId, vpRoot, vpVR, vpTcurNat, vpTcur,
      Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hs1
    injection hs1 with hs1
    subst hs1
    have hex' := hHk.vpExtra_setVS (ssv := ssv0) (γ' := γ') (tMsg := some tMsg) (σ' := σ')
      (tc' := (sE.eval ρ).2.2.2.2.2.2 + 1) hex
    dsimp only [GenVpWFit, fig8GenVpTy, vpTblTy, vpTy, Ty.denote] at htc ⊢
    refine ⟨⟨by omega, ?_, ?_, ?_, ?_, hex'⟩, ?_⟩
    · intro ssv' hssv' ss' hss'; injection hssv' with hssv'; subst hssv'
      have := hss0 ss' hss'; omega
    · intro ep hep; exact hnone ep (by omega)
    · intro ep rsv hrsv rs hrs; exact (hvr ep rsv hrsv rs hrs).mono (Nat.le_succ m)
    · have hnone1 : ((sE.eval ρ).2.2.2.1 ((sE.eval ρ).2.2.2.2.2.2 + 1)).bind locRS = none := by
        rw [hnone _ (by omega)]; rfl
      rw [vrSkippedSum_succ_of_none hnone1]
      exact le_trans hsk (Nat.mul_le_mul_right _ (Nat.le_succ m))
    · intro ssv' hssv' ss' hss'; injection hssv' with hssv'; subst hssv'
      have := hss0 ss' hss'; omega
  · refine allWFPathsG_ret
      ⟨by ewf hh,
       fun s1 hs1 => ?_⟩
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hs1
    injection hs1 with hs1
    subst hs1
    exact ⟨GenVpWFit.mono (Nat.le_succ m) hs, hvs⟩

theorem gen_vSendC_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {w n q : ℕ}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {HsInv : ℕ → hsT.denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {m : ℕ} (hm : m < q) {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr OO_gc Γ' .bool)
    (sE : Expr OO_gc Γ' (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))
    (mE : Expr OO_gc Γ' (.base .msg))
    (pairE : Expr OO_gc Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO_gc Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ')
    (hh : HsInv m (hE.eval ρ))
    (hs : GenVpWFit locSS locRS VpExtra m (sE.eval ρ)) :
    AllWFPathsG WF_W useQ 2
      (fun res => HsInv (m + 1) res.2 ∧
        ∀ st' hdr ct, res.1 = some (st', hdr, ct) →
          GenVpWFit locSS locRS VpExtra (m + 1) st' ∧
          hdr.1 ≤ m + 1 ∧
          ct.1 < 2 ^ 60 ∧
          (BitCodec.encode (some (hdr, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
          (BitCodec.encode (some (hdr, ct))).length ≤ fig8AnsCap ℓ q n .ch)
      ((vSendC hk hE ctxE pE sE mE pairE rE).eval ρ) := by
  unfold vSendC
  rw [eval_bind_ret, eval_bind]
  refine allWFPathsG_bind_02 (gen_vSendStep1C_wfit (m := m) hHk _ _ _ _ _ _
    (by ewf hh)
    (by ewf hs))
    fun ⟨stepOpt, h1⟩ ⟨hh1, hstep⟩ => ?_
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret ⟨hHk.hs_mono (Nat.le_succ m) hh1, fun _ _ _ h => (opt_none_ne_some h).elim⟩)
    (fun s1 hs1_eq => ?_)
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hs1_eq
  obtain ⟨hs1, hvs1⟩ := hstep s1 hs1_eq
  have htc_le : s1.2.2.2.2.2.2 ≤ m + 1 := hs1.1
  have htc60 : s1.2.2.2.2.2.2 < 2 ^ 60 := le_m1_lt_two_pow_60 htc_le hm hq32
  refine allWFPathsG_caseOpt (fun _ => ?_) (fun ssv hv => ?_)
  · refine allWFPathsG_ret ⟨hHk.hs_mono (Nat.le_succ m) hh1, fun st' hdr ct hEq => ?_⟩
    dsimp only [vpTcurNat, vpTcur, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
      Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, Ty.denote] at hEq
    injection hEq with hEq
    rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
    rcases Prod.mk.inj hEq2 with ⟨rfl, hct⟩
    have hdflt_eq : (default : ℕ × LibsignalCiphertextWithSalt32) = (0, default) := rfl
    have hdflt2 : (default : LibsignalCiphertextWithSalt32).1.1.length = 0 := rfl
    rw [← hct, hdflt_eq]
    have hshort := encode_hdr_ct_short_le (ℓ := ℓ)
      (hdr := (s1.2.2.2.2.2.2, s1.2.2.2.2.2.1))
      (idx := 0) (ct := (default : LibsignalCiphertextWithSalt32))
      hPtFixed htc60 (by decide) (by rw [hdflt2]; omega)
    exact ⟨hs1, htc_le, by decide,
      hshort.trans short_ct_le_fig8AnsCap_tr,
      hshort.trans short_ct_le_fig8AnsCap_ch⟩
  · dsimp only [vpVS, Expr.eval, Expr.v0, Env.get_cons_zero] at hv
    rw [eval_bind]
    refine allWFPathsG_bind_20 (hHk.fsSend_wf hm _ _ _ _ _ _ _ _ _
      (by ewf hh1)
      (by ewf hvs1 ssv hv)
      (by dsimp only [vpTcurNat, vpTcur, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, Ty.denote]; exact htc60))
      fun ⟨sendOpt, h2⟩ ⟨hh2, hsend⟩ => ?_
    refine allWFPathsG_caseOpt
      (fun _ => allWFPathsG_ret
        ⟨by ewf hh2,
         fun _ _ _ h => (opt_none_ne_some h).elim⟩)
      (fun ⟨ssv', ct⟩ hS => ?_)
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
    obtain ⟨hssv', hct60, hcap_tr, hcap_ch⟩ := hsend ssv' ct hS
    refine allWFPathsG_ret
      ⟨by ewf hh2,
       fun st' hdr ct' hEq => ?_⟩
    dsimp only [vpSetVS, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur, vpTcurNat,
      Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ] at hEq hcap_tr hcap_ch
    injection hEq with hEq
    rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
    rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
    obtain ⟨htc1, _, hnone1, hvr1, hsk1, hex1⟩ := hs1
    refine ⟨⟨htc1, ?_, hnone1, hvr1, hsk1, hHk.vpExtra_setVS hex1⟩, htc_le, hct60, hcap_tr, hcap_ch⟩
    intro ssv'' hssv'' ss' hss'
    injection hssv'' with hssv''
    subst hssv''
    exact hssv' ss' hss'

theorem vrSkippedSum_bind_function_update_succ {α : Type}
    (vr : ℕ → Option α)
    (locRS : α → Option (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (tc : ℕ) (rsv0 : α)
    (hrsv0 : ∀ rs, locRS rsv0 = some rs → rs.skippedKeys.length = 0) :
    vrSkippedSum (tc + 1) (fun ep => (Function.update vr (tc + 1) (some rsv0) ep).bind locRS) =
      vrSkippedSum tc (fun ep => (vr ep).bind locRS) := by
  unfold vrSkippedSum
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  dsimp only
  rw [Function.update_self]
  calc
    _ = (List.map (fun ep => match (vr ep).bind locRS with | none => 0 | some rs => rs.skippedKeys.length)
          (List.range (tc + 1))).sum +
        (match (some rsv0).bind locRS with | none => 0 | some rs => rs.skippedKeys.length) := by
      congr 2
      refine List.map_congr_left fun ep hep => ?_
      have hlt := List.mem_range.mp hep
      rw [Function.update_of_ne (by omega)]
    _ = _ := by
      refine Nat.add_eq_left.mpr ?_
      dsimp only [Option.bind]
      rcases hloc : locRS rsv0 with _ | rs
      · rfl
      · exact hrsv0 rs hloc

theorem gen_vRecvStep1C_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {w n q : ℕ}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {HsInv : ℕ → hsT.denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    {m : ℕ} {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr OO_gc Γ' .bool)
    (sE : Expr OO_gc Γ' (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))
    (cE : Expr OO_gc Γ' (CkaHdrCtT ℓ Pt))
    (ρ : Env Γ')
    (hh : HsInv m (hE.eval ρ))
    (hs : GenVpWFit locSS locRS VpExtra m (sE.eval ρ))
    (ht0_le : (cE.eval ρ).1.1 ≤ (sE.eval ρ).2.2.2.2.2.2 + 1) :
    AllWFPathsG WF_W useQ 0
      (fun step => HsInv m step.2 ∧
        ∀ s1, step.1 = some (some s1) →
          (cE.eval ρ).1.1 ≤ s1.2.2.2.2.2.2 ∧
          s1.2.2.2.2.2.2 ≤ m + 1 ∧
          (∀ ssv, s1.2.2.1 = some ssv → ∀ ss, locSS ssv = some ss → ss.lastIndex ≤ m) ∧
          (∀ ep > s1.2.2.2.2.2.2, s1.2.2.2.1 ep = none) ∧
          (∀ ep rsv, s1.2.2.2.1 ep = some rsv → ∀ rs, locRS rsv = some rs →
            RSReach maxForwardJumps m rs) ∧
          vrSkippedSum s1.2.2.2.2.2.2 (fun ep => (s1.2.2.2.1 ep).bind locRS) ≤
            m * maxForwardJumps ∧
          VpExtra s1)
      ((vRecvStep1C hk hE ctxE pE sE cE).eval ρ) := by
  obtain ⟨htc, hvs, hnone, hvr, hsk, hex⟩ := hs
  set tc : ℕ := (sE.eval ρ).2.2.2.2.2.2
  set t0 : ℕ := (cE.eval ρ).1.1
  change tc ≤ m at htc
  change t0 ≤ tc + 1 at ht0_le
  unfold vRecvStep1C
  rw [eval_bind_ret]
  refine allWFPathsG_ite (fun hteq_b => ?_) (fun htne_b => ?_)
  · dsimp only [vpTcurNat, vpTcur, Expr.eval, Expr.v0, Env.get_cons_zero, Ty.denote] at hteq_b
    have hteq : t0 = tc + 1 := of_decide_eq_true hteq_b
    refine allWFPathsG_caseOpt
      (fun _ => allWFPathsG_ret
        ⟨by ewf hh,
         fun _ h => (opt_some_none_ne_some_some h).elim⟩)
      (fun Tn _ => ?_)
    rw [eval_bind]
    refine allWFPathsG_bind_00 (hHk.startRecv_wf (m := m) _ _ _ _ _ _ _ _ (sE.eval ρ)
      (by ewf hh)
      hex
      (by ewf hteq))
      fun ⟨srOpt, h1⟩ ⟨hh1, hsr⟩ => ?_
    refine allWFPathsG_caseOpt
      (fun _ => allWFPathsG_ret
        ⟨by ewf hh1,
         fun _ h => (opt_none_ne_some h).elim⟩)
      (fun inner hinner => ?_)
    refine allWFPathsG_caseOpt
      (fun _ => allWFPathsG_ret
        ⟨by ewf hh1,
         fun _ h => (opt_some_none_ne_some_some h).elim⟩)
      (fun ⟨γ', σ', rsv0⟩ hrs_eq => ?_)
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hinner hrs_eq
    obtain ⟨hrsv0, hex0⟩ := hsr (γ', σ', rsv0) (hinner.trans (congrArg some hrs_eq))
    refine allWFPathsG_ret
      ⟨by ewf hh1,
       fun s1 hs1 => ?_⟩
    dsimp only [vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat,
      Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
      Env.get_cons_zero, Env.get_cons_succ, Ty.denote] at hs1 hex0
    erw [ite_eq_function_update] at hs1
    injection hs1 with hs1
    injection hs1 with hs1
    rcases hs1.symm with rfl
    have ht0_def : (cE.eval ρ).1.1 = t0 := rfl
    dsimp only [Ty.denote] at hnone ⊢
    rw [ht0_def]
    refine ⟨by omega, by omega, hvs, ?_, ?_, ?_, hex0⟩
    · intro (ep : ℕ) (hep : ep > t0)
      have hne : ep ≠ t0 := by omega
      rw [Function.update_of_ne hne]
      exact hnone ep (by omega)
    · intro ep rsv hrsv rs hrs
      by_cases he : ep = t0
      · subst he
        rw [Function.update_self, Option.some.injEq] at hrsv
        subst hrsv
        exact (hrsv0 rs hrs).1.mono (Nat.zero_le m)
      · rw [Function.update_of_ne he] at hrsv
        exact hvr ep rsv hrsv rs hrs
    · rw [hteq, vrSkippedSum_bind_function_update_succ _ locRS tc rsv0 (fun rs hrs => (hrsv0 rs hrs).2)]
      exact hsk
  · dsimp only [vpTcurNat, vpTcur, Expr.eval, Expr.v0, Env.get_cons_zero, Ty.denote] at htne_b
    have htne : t0 ≠ tc + 1 := of_decide_eq_false htne_b
    refine allWFPathsG_ret
      ⟨by ewf hh,
       fun s1 hs1 => ?_⟩
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero, Ty.denote] at hs1
    injection hs1 with hs1
    injection hs1 with hs1
    rcases hs1.symm with rfl
    have htc_def : (sE.eval ρ).2.2.2.2.2.2 = tc := rfl
    dsimp only [Ty.denote] at hnone ⊢
    rw [htc_def]
    exact ⟨by omega, by omega, hvs, hnone, hvr, hsk, hex⟩

theorem gen_vRecvC_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {w n q : ℕ}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {HsInv : ℕ → hsT.denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    {m : ℕ} (hm : m < q) {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr OO_gc Γ' .bool)
    (sE : Expr OO_gc Γ' (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))
    (cE : Expr OO_gc Γ' (CkaHdrCtT ℓ Pt))
    (recE : Expr OO_gc Γ' (.opt (.prod (.prod .bool (.prod .nat .nat))
      (.prod (.base .msg) (CkaHdrCtT ℓ Pt)))))
    (ρ : Env Γ')
    (hh : HsInv m (hE.eval ρ))
    (hs : GenVpWFit locSS locRS VpExtra m (sE.eval ρ))
    (hc1_60 : (cE.eval ρ).1.1 < 2 ^ 60)
    (hc2_60 : (cE.eval ρ).2.1 < 2 ^ 60)
    (hser_in : 9 * (cE.eval ρ).2.2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec_len : ∀ r, recE.eval ρ = some r → (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n) :
    AllWFPathsG WF_W useQ 2
      (fun res => HsInv (m + 1) res.2 ∧
        ∀ st' t' i' m', res.1 = some (some (st', t', i', m')) →
          GenVpWFit locSS locRS VpExtra (m + 1) st' ∧
          t' ≤ m + 1 ∧
          i' < 2 ^ 60 ∧
          (BitCodec.encode m').length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
      ((vRecvC hk hE ctxE pE sE cE recE).eval ρ) := by
  unfold vRecvC
  rw [eval_bind_ret]
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret
      ⟨hHk.hs_mono (Nat.le_succ m) (by ewf hh),
       fun _ _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
    (fun hcond => ?_)
  have ht0_le :
      ((Expr.fst (.snd (.snd (.snd (.snd (Expr.var (O := OO_gc) .zero)))))).eval
        (.cons ((Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE))))).eval ρ) ρ)).1.1 ≤
      ((Expr.fst (.snd (.snd (.snd (Expr.var (O := OO_gc) .zero))))).eval
        (.cons ((Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE))))).eval ρ) ρ)).2.2.2.2.2.2 + 1 := by
    have hlt := (orE_eval_eq_false hcond).2
    dsimp only [vpTcurNat, vpTcur, Expr.eval, Expr.v0, Env.get_cons_zero, Ty.denote] at hlt ⊢
    have := of_decide_eq_false hlt
    omega
  rw [eval_bind]
  refine allWFPathsG_bind_02 (gen_vRecvStep1C_wfit (m := m) hHk _ _ _ _ _ _
    (by ewf hh)
    (by ewf hs) ht0_le)
    fun ⟨stepOpt, h1⟩ ⟨hh1, hstep⟩ => ?_
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret ⟨hHk.hs_mono (Nat.le_succ m) hh1, fun _ _ _ _ h => (opt_none_ne_some h).elim⟩)
    (fun stepInner hInner => ?_)
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret ⟨hHk.hs_mono (Nat.le_succ m) hh1, fun _ _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
    (fun s1 hs1_eq => ?_)
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hInner hs1_eq
  obtain ⟨ht0_s1, hs1_tc, hs1_vs, hs1_none, hs1_vr, hs1_sk, hs1_ex⟩ :=
    hstep s1 (hInner.trans (congrArg some hs1_eq))
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at ht0_s1
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret ⟨hHk.hs_mono (Nat.le_succ m) hh1, fun _ _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
    (fun rsv hv => ?_)
  dsimp only [vpVR, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Env.get_cons_zero, Env.get_cons_succ] at hv
  rw [eval_bind]
  refine allWFPathsG_bind_20 (hHk.fsRecv_wf hm _ _ _ _ _ _ _ _ _
    (by ewf hh1)
    (by ewf hs1_vr (cE.eval ρ).1.1 rsv hv)
    (by ewf hc1_60)
    (by ewf hc2_60)
    (by ewf hser_in)
    (by ewf hrec_len))
    fun ⟨recvOpt, h2⟩ ⟨hh2, hrecv⟩ => ?_
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret
      ⟨by ewf hh2,
       fun _ _ _ _ h => (opt_none_ne_some h).elim⟩)
    (fun resInner hResInner => ?_)
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret
      ⟨by ewf hh2,
       fun _ _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
    (fun ⟨rsv', idxOut, mOut⟩ hSome => ?_)
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hResInner hSome
  obtain ⟨hrsv', hloc_none, hsk_grow, hidx60, hm_len⟩ :=
    hrecv rsv' idxOut mOut (hResInner.trans (congrArg some hSome))
  dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hloc_none hsk_grow
  refine allWFPathsG_ret
    ⟨by ewf hh2,
     fun st' t' i' m' hEq => ?_⟩
  dsimp only [vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat,
    Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    Env.get_cons_zero, Env.get_cons_succ, Ty.denote] at hEq
  erw [ite_eq_function_update] at hEq
  injection hEq with hEq
  injection hEq with hEq
  rcases Prod.mk.inj hEq with ⟨hst', hEq2⟩
  rcases Prod.mk.inj hEq2 with ⟨ht', hEq3⟩
  rcases Prod.mk.inj hEq3 with ⟨rfl, rfl⟩
  have ht'_eq : t' = (cE.eval ρ).1.1 := ht'.symm
  subst ht'_eq
  rw [← hst']
  dsimp only [GenVpWFit, fig8GenVpTy, vpTblTy, vpTy, ckaHdrCtTy, ckaHdrTy, Ty.denote] at ht0_s1 hs1_tc hs1_vs hs1_none hs1_vr hs1_sk hs1_ex ⊢
  refine ⟨⟨hs1_tc, fun ssv hssv ss hss => le_trans (hs1_vs ssv hssv ss hss) (Nat.le_succ m),
    ?_, ?_, ?_, hHk.vpExtra_setVR_same hs1_ex hv hloc_none⟩, by omega, hidx60, hm_len⟩
  · intro ep hep
    have hne : ep ≠ (cE.eval ρ).1.1 := by omega
    rw [Function.update_of_ne hne]
    exact hs1_none ep hep
  · intro ep rsv_e hrsv_e rs hrs
    by_cases he : ep = (cE.eval ρ).1.1
    · subst he
      rw [Function.update_self, Option.some.injEq] at hrsv_e
      subst hrsv_e
      exact hrsv' rs hrs
    · rw [Function.update_of_ne he] at hrsv_e
      exact (hs1_vr ep rsv_e hrsv_e rs hrs).mono (Nat.le_succ m)
  · have hupd := vrSkippedSum_bind_update_le (tc := s1.2.2.2.2.2.2) hv hsk_grow
    have hmul : (m + 1) * maxForwardJumps = m * maxForwardJumps + maxForwardJumps :=
      Nat.succ_mul m maxForwardJumps
    omega

theorem gen_commitEC_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {w n q : ℕ}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {HsInv : ℕ → hsT.denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    {L k : ℕ} {Γ'}
    (esE : Expr OO_gc Γ' (esTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) hsT))
    (sE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)))
    (pE : Expr OO_gc Γ' .bool)
    (oldE newE : Expr OO_gc Γ' (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))
    (posE : Expr OO_gc Γ' (.prod .bool (.prod .nat .nat)))
    (ρ : Env Γ')
    (hh : HsInv (q - k) (esE.eval ρ).2.1)
    (hes : GenGsWFit locSS locRS VpExtra n q k (esE.eval ρ).1)
    (hs : GenGsWFit locSS locRS VpExtra n q k (sE.eval ρ))
    (hnew : GenVpWFit locSS locRS VpExtra (q - k) (newE.eval ρ))
    (hpos_ep : (posE.eval ρ).2.1 ≤ q - k) :
    AllWFPathsG WF_W useQ 0
      (fun res =>
        HsInv (q - k) res.2.2.1 ∧
        GenGsWFit locSS locRS VpExtra n q k res.2.1 ∧
        ∀ s_acc, res.1 = some s_acc → GenGsWFit locSS locRS VpExtra n q k s_acc)
      ((commitEC hk L esE sE pE oldE newE posE).eval ρ) := by
  unfold commitEC
  rw [eval_bind_ret, eval_bind]
  refine allWFPathsG_bind_00 (hHk.commit_wf _ _ _ _ _ _ hh hnew) fun ⟨cmOpt, h'⟩ ⟨hh', hcm⟩ => ?_
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret
      ⟨by dsimp only [esSetAbort, esSetH, esMk, esH, Expr.eval, Expr.v0, Expr.v1,
            Env.get_cons_zero, Env.get_cons_succ]; exact hh',
       by dsimp only [esSetAbort, esSetH, esMk, esG, Expr.eval, Expr.v0, Expr.v1,
            Env.get_cons_zero, Env.get_cons_succ]; exact hes,
       fun _ h => (opt_none_ne_some h).elim⟩)
    (fun new' hnew_eq => ?_)
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hnew_eq
  have hnew' : GenVpWFit locSS locRS VpExtra (q - k) new' := hcm new' hnew_eq
  have hs1 : GenGsWFit locSS locRS VpExtra n q k ((cAcceptE L sE pE newE posE).eval ρ) :=
    gen_cAcceptE_wfit sE pE newE posE ρ hs hnew hpos_ep
  refine allWFPathsG_ret ⟨?_, ?_, ?_⟩
  · dsimp only [esSetH, esMk, esH, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
      Env.get_cons_zero, Env.get_cons_succ]
    exact hh'
  · dsimp only [esSetH, esMk, esG, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
      Env.get_cons_zero, Env.get_cons_succ]
    exact hes
  · intro s_acc hs_acc
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hs_acc
    injection hs_acc with hs_acc
    rw [← hs_acc]
    exact gen_cGsSetStP_wfit _ _ _ _
      (by ewf hs1)
      (by ewf hnew')

theorem gen_deliverEC_wfit [BitCodec Pt] [Zero Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {HsInv : ℕ → hsT.denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L : ℕ) (cfg : ConfigEC OO_gc)
    {k : ℕ} (hk_lt : k < q) {P : Party} {c : Fig8C Pt}
    (hqIn : fig8QIn Pt ℓ w n (.inl (.inl (.inr (P, c)))))
    {Γ'}
    (esE : Expr OO_gc Γ' (esTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_gc Γ' (.prod .bool (CkaHdrCtT ℓ Pt)))
    (ρ : Env Γ')
    (harg : argE.eval ρ = (CryptoGames.SM.partyEnc P, c))
    (hh : HsInv (q - (k + 1)) (esE.eval ρ).2.1)
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (esE.eval ρ).1) :
    AllWFPathsG WF_W useQ 2
      (fun res =>
        sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inr (P, c)))) (res.1.map CryptoGames.SM.smRrDec) ∧
        HsInv (q - k) res.2.2.1 ∧
        GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((deliverEC hk L maxForwardJumps cfg esE argE).eval ρ) := by
  have hInv0 : GenGsWFit locSS locRS VpExtra n q k (esE.eval ρ).1 := hInv.mono (Nat.le_succ k)
  have hh0 : HsInv (q - k) (esE.eval ρ).2.1 := hHk.hs_mono (by omega) hh
  obtain ⟨hc1_60, hc2_60, hser_in⟩ := fig8QIn_dl_bounds hqIn
  unfold deliverEC
  rw [eval_bind_ret]
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh0,
      by ewf hInv0⟩)
    (fun _ => ?_)
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh0,
      by ewf hInv0⟩)
    (fun r1 hfind => ?_)
  have hr1_mem : r1 ∈ (esE.eval ρ).1.2.2.2.2.2.2.1 := by
    dsimp only [cInTransitE, cGsTrans, esG, Expr.eval, Expr.v0, Env.get_cons_zero] at hfind
    exact List.mem_of_mem_take (List.mem_of_find?_eq_some hfind)
  have hr1_ep : r1.1.2.1 ≤ q - k := by
    have h1 := (hInv.2.2.2.2.2.2 r1 hr1_mem).1
    dsimp only [Ty.denote] at h1 ⊢
    omega
  have hr1_len : (BitCodec.encode r1.2.1).length ≤ sessQueryMaxF8 ℓ n :=
    (hInv.2.2.2.2.2.2 r1 hr1_mem).2.2
  rw [eval_bind]
  have hvp_p : GenVpWFit locSS locRS VpExtra (q - (k + 1))
      ((pGet (O' := OO_gc) (cGsSt (esG (.fst (.var (.succ .zero))))) (.fst (.snd (.var (.succ .zero))))).eval
        (.cons r1 (.cons ((Expr.pair esE argE).eval ρ) ρ))) := by
    rw [pGet_eval_ite]
    simp only [cGsSt, esG, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, harg]
    exact genGsWFit_pGet_st hInv (CryptoGames.SM.partyEnc P)
  have hm_lt : q - (k + 1) < q := by omega
  refine allWFPathsG_bind_20 (gen_vRecvC_wfit (m := q - (k + 1)) hHk hm_lt _ _ _ _ _ _ _
    (by ewf hh)
    hvp_p
    (by dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; rw [harg]; exact hc1_60)
    (by dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; rw [harg]; exact hc2_60)
    (by dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; rw [harg]; exact hser_in)
    (fun r hr => by
      dsimp only [Expr.eval, Env.get_cons_zero] at hr
      injection hr with hr; subst hr; exact hr1_len))
    fun ⟨vrOpt, h'⟩ ⟨hh', hvr⟩ => ?_
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  rw [hm1] at hh'
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh',
      by ewf hInv0⟩)
    (fun vrInner hInner => ?_)
  refine allWFPathsG_caseOpt (fun _ => ?_) (fun ⟨st', t', i', m'⟩ hSome => ?_)
  · refine allWFPathsG_ret ⟨sharedWF_f8_dl_rejected (qep := qep) hPtFixed hWin hℓ hW P c,
      by ewf hh',
      ?_⟩
    rw [pair_eval]; dsimp only; rw [esMk_eval_fst]
    exact gen_cGs_ite_setWin_wfit _ _ _
      (by ewf hInv0)
  · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hInner hSome
    obtain ⟨hst', ht', hi60, hm'⟩ := hvr st' t' i' m' (hInner.trans (congrArg some hSome))
    rw [hm1] at hst' ht'
    rw [eval_bind]
    refine allWFPathsG_bind_00 (gen_commitEC_wfit (k := k) hHk _ _ _ _ _ _ _
      (by ewf hh')
      (by ewf hInv0)
      (by ewf hInv0)
      (by ewf hst')
      (by ewf hr1_ep))
      fun ⟨accOpt, es_acc⟩ ⟨hh_acc, hes_acc, hacc⟩ => ?_
    refine allWFPathsG_caseOpt
      (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
        by ewf hh_acc,
        by ewf hes_acc⟩)
      (fun s_acc hs_acc_eq => ?_)
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hs_acc_eq
    have hs_acc := hacc s_acc hs_acc_eq
    have ht60 : t' < 2 ^ 60 := le_qk_lt_two_pow_60 ht' hq32
    refine allWFPathsG_ret ⟨?_,
      by rw [pair_eval]; dsimp only; rw [esSetG_eval_snd_fst]
         dsimp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; exact hh_acc,
      ?_⟩
    · dsimp only [Option.map, CryptoGames.SM.smRrDec, Expr.eval, Expr.v2,
        Env.get_cons_zero, Env.get_cons_succ]
      refine sharedWF_f8_dl_accepted (qep := qep) hPtFixed hWin hℓ hW ht60 hi60 ?_
      refine (encode_accepted_fsMsg_le_fig8AnsCap ht60 hi60 ?_).1
      intro pm hpm
      split at hpm
      · exact (opt_none_ne_some hpm).elim
      · injection hpm with hpm
        subst hpm
        exact hm'
    · rw [pair_eval]; dsimp only; rw [esSetG_eval_fst]
      exact gen_cGs_ite_setWin_wfit _ _ _
        (by ewf hs_acc)

theorem gen_injectEC_wfit [BitCodec Pt] [Zero Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {HsInv : ℕ → hsT.denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L Δ qep_c : ℕ) (cfg : ConfigEC OO_gc)
    {k : ℕ} (hk_lt : k < q) {P : Party} {c : Fig8C Pt}
    (hqIn : fig8QIn Pt ℓ w n (.inl (.inr (P, c))))
    {Γ'}
    (esE : Expr OO_gc Γ' (esTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_gc Γ' (.prod .bool (CkaHdrCtT ℓ Pt)))
    (ρ : Env Γ')
    (harg : argE.eval ρ = (CryptoGames.SM.partyEnc P, c))
    (hh : HsInv (q - (k + 1)) (esE.eval ρ).2.1)
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (esE.eval ρ).1) :
    AllWFPathsG WF_W useQ 2
      (fun res =>
        sharedWF_f8 Pt ℓ w n q (.inl (.inr (P, c))) (res.1.map CryptoGames.SM.smRrDec) ∧
        HsInv (q - k) res.2.2.1 ∧
        GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((injectEC hk L Δ qep_c cfg esE argE).eval ρ) := by
  have hInv0 : GenGsWFit locSS locRS VpExtra n q k (esE.eval ρ).1 := hInv.mono (Nat.le_succ k)
  have hh0 : HsInv (q - k) (esE.eval ρ).2.1 := hHk.hs_mono (by omega) hh
  obtain ⟨hc1_60, hc2_60, hser_in⟩ := fig8QIn_ij_bounds hqIn
  unfold injectEC
  rw [eval_bind_ret]
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh0,
      by ewf hInv0⟩)
    (fun _ => ?_)
  rw [eval_bind]
  have hvp_p : GenVpWFit locSS locRS VpExtra (q - (k + 1))
      ((pGet (O' := OO_gc) (cGsSt (esG (.fst (.var .zero)))) (.fst (.snd (.var .zero)))).eval
        (.cons ((Expr.pair esE argE).eval ρ) ρ)) := by
    rw [pGet_eval_ite]
    simp only [cGsSt, esG, Expr.eval, Env.get_cons_zero, harg]
    exact genGsWFit_pGet_st hInv (CryptoGames.SM.partyEnc P)
  have hm_lt : q - (k + 1) < q := by omega
  refine allWFPathsG_bind_20 (gen_vRecvC_wfit (m := q - (k + 1)) hHk hm_lt _ _ _ _ _ _ _
    (by ewf hh)
    hvp_p
    (by dsimp only [Expr.eval, Env.get_cons_zero]; rw [harg]; exact hc1_60)
    (by dsimp only [Expr.eval, Env.get_cons_zero]; rw [harg]; exact hc2_60)
    (by dsimp only [Expr.eval, Env.get_cons_zero]; rw [harg]; exact hser_in)
    (fun _ hr => by dsimp only [Expr.eval] at hr; exact (opt_none_ne_some hr).elim))
    fun ⟨vrOpt, h'⟩ ⟨hh', hvr⟩ => ?_
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  rw [hm1] at hh'
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh',
      by ewf hInv0⟩)
    (fun vrInner hInner => ?_)
  refine allWFPathsG_caseOpt (fun _ => ?_) (fun ⟨st', t', i', m'⟩ hSome => ?_)
  · refine allWFPathsG_ret ⟨sharedWF_f8_ij_rejected (qep := qep) hPtFixed hWin hℓ hW P c,
      by ewf hh',
      by ewf hInv0⟩
  · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hInner hSome
    obtain ⟨hst', ht', hi60, hm'⟩ := hvr st' t' i' m' (hInner.trans (congrArg some hSome))
    rw [hm1] at hst' ht'
    refine allWFPathsG_ite (fun _ => ?_) (fun _ => ?_)
    · exact allWFPathsG_ret ⟨sharedWF_f8_ij_rejected (qep := qep) hPtFixed hWin hℓ hW P c,
        by ewf hh',
        by ewf hInv0⟩
    · refine allWFPathsG_ite (fun _ => ?_) (fun _ => ?_)
      · rw [eval_bind]
        refine allWFPathsG_bind_00 (gen_commitEC_wfit (k := k) hHk _ _ _ _ _ _ _
          (by ewf hh')
          (by ewf hInv0)
          (by ewf hInv0)
          (by ewf hst')
          (by ewf ht'))
          fun ⟨accOpt, es_acc⟩ ⟨hh_acc, hes_acc, hacc⟩ => ?_
        refine allWFPathsG_caseOpt
          (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
            by ewf hh_acc,
            by ewf hes_acc⟩)
          (fun s_acc hs_acc_eq => ?_)
        dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hs_acc_eq
        have hs_acc := hacc s_acc hs_acc_eq
        have ht60 : t' < 2 ^ 60 := le_qk_lt_two_pow_60 ht' hq32
        refine allWFPathsG_ret ⟨?_,
          by rw [pair_eval]; dsimp only; rw [esSetG_eval_snd_fst]
             dsimp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; exact hh_acc,
          by rw [pair_eval]; dsimp only; rw [esSetG_eval_fst]
             dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero]; exact hs_acc⟩
        dsimp only [Option.map, CryptoGames.SM.smRrDec, Expr.eval, Expr.v2,
          Env.get_cons_zero, Env.get_cons_succ]
        refine sharedWF_f8_ij_accepted (qep := qep) hPtFixed hWin hℓ hW ht60 hi60 ?_
        refine (encode_accepted_fsMsg_le_fig8AnsCap ht60 hi60 ?_).2
        intro pm hpm
        injection hpm with hpm
        subst hpm
        exact hm'
      · refine allWFPathsG_ret ⟨sharedWF_f8_ij_rejected (qep := qep) hPtFixed hWin hℓ hW P c,
          by rw [pair_eval]; dsimp only; rw [esSetG_eval_snd_fst]
             dsimp only [esSetH, esMk, Expr.eval, Expr.v2, Env.get_cons_zero, Env.get_cons_succ]; exact hh',
          ?_⟩
        rw [pair_eval]; dsimp only; rw [esSetG_eval_fst]
        exact gen_cGs_ite_setWin_wfit _ _ _
          (by ewf hInv0)

theorem gen_transmitEC_wfit [BitCodec Pt] [Zero Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {HsInv : ℕ → hsT.denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L Δ qep_c : ℕ) (π : Policy) {k : ℕ} (hk_lt : k < q)
    {P : Party} {pm : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    (hqIn : fig8QIn Pt ℓ w n (.inl (.inl (.inl (.inl (P, pm, r))))))
    {Γ'}
    (esE : Expr OO_gc Γ' (esTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_gc Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (ρ : Env Γ')
    (harg : argE.eval ρ = (CryptoGames.SM.partyEnc P, pm, r))
    (hh : HsInv (q - (k + 1)) (esE.eval ρ).2.1)
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (esE.eval ρ).1) :
    AllWFPathsG WF_W useQ 2
      (fun res =>
        sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inl (P, pm, r))))) res.1 ∧
        HsInv (q - k) res.2.2.1 ∧
        GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((transmitEC hk L Δ qep_c π esE argE).eval ρ) := by
  have hInv0 : GenGsWFit locSS locRS VpExtra n q k (esE.eval ρ).1 := hInv.mono (Nat.le_succ k)
  have hh0 : HsInv (q - k) (esE.eval ρ).2.1 := hHk.hs_mono (by omega) hh
  have hpm_len := fig8QIn_tr_msg_len hqIn
  have hp_arg : (argE.eval ρ).1 = CryptoGames.SM.partyEnc P := congrArg Prod.fst harg
  have hm_arg : (argE.eval ρ).2.1 = pm := congrArg (fun x => x.2.1) harg
  unfold transmitEC
  rw [eval_bind_ret]
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh0,
      by ewf hInv0⟩)
    (fun _ => ?_)
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh0,
      by ewf hInv0⟩)
    (fun s1 hep => ?_)
  obtain ⟨hs1_st, hs1_epA, hs1_epB, hs1_idxP, hs1_idxO, hs1_tr⟩ :=
    gen_cEpMgmtE_step Δ qep_c n q k hk_lt (esG (O' := OO_gc) (.fst (.var .zero))) (.fst (.snd (.var .zero)))
      (isSomeE (.snd (.snd (.snd (.var .zero)))))
      (.cons ((Expr.pair esE argE).eval ρ) ρ)
      (by ewf hInv) hep
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by dsimp only [esSetAbort, esMk, esH, Expr.eval, Expr.v0, Expr.v1,
           Env.get_cons_zero, Env.get_cons_succ]; exact hh0,
      by dsimp only [esSetAbort, esMk, esG, Expr.eval, Expr.v0, Expr.v1,
           Env.get_cons_zero, Env.get_cons_succ]; exact hInv0⟩)
    (fun _ => ?_)
  rw [eval_bind]
  have hvp_s1 : GenVpWFit locSS locRS VpExtra (q - (k + 1))
      ((pGet (O' := OO_gc) (cGsSt (.var .zero)) (.fst (.snd (.var (.succ .zero))))).eval
        (.cons s1 (.cons ((Expr.pair esE argE).eval ρ) ρ))) := by
    rw [pGet_eval_ite]
    dsimp only [cGsSt, esG, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hs1_st
    simp only [cGsSt, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hs1_st, hp_arg]
    exact genGsWFit_pGet_st hInv (CryptoGames.SM.partyEnc P)
  have hm_lt : q - (k + 1) < q := by omega
  refine allWFPathsG_bind_20 (gen_vSendC_wfit hPtFixed hHk hq32 hm_lt _ _ _ _ _ _ _ _
    (by ewf hh)
    hvp_s1) fun ⟨vsOpt, h'⟩ ⟨hh', hvs⟩ => ?_
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  rw [hm1] at hh'
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh',
      by ewf hInv0⟩)
    (fun ⟨st', hdr, ct⟩ hvs_eq => ?_)
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hvs_eq
  obtain ⟨hst', hhdr, hct60, hcap_tr, _⟩ := hvs st' hdr ct hvs_eq
  rw [hm1] at hst' hhdr
  have hhdr60 : hdr.1 < 2 ^ 60 := le_qk_lt_two_pow_60 hhdr hq32
  refine allWFPathsG_ret ⟨?_,
    by ewf hh',
    ?_⟩
  · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero]
    exact sharedWF_f8_tr_some (qep := qep) hPtFixed hWin hℓ hW hhdr60 hct60 hcap_tr
  · rw [pair_eval]; dsimp only
    rw [esMk, pair_eval]; dsimp only
    refine gen_cRecordE_wfit L Δ n q k _ _ _ _ _ _ ?_
      (by ewf hst')
      ⟨hs1_epA, hs1_epB⟩ ?_ ?_ ?_
    · simp only [esG, Expr.eval, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hp_arg] at hs1_st ⊢
      rw [hs1_st]
      cases hp : CryptoGames.SM.partyEnc P <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact hInv0.2.1
      · exact hInv0.1
    · simp only [Expr.eval, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hp_arg] at hs1_idxO ⊢
      exact hs1_idxO
    · simp only [pGet_eval_ite, cGsEpoch, cGsIdx, Expr.eval, Expr.v2, Expr.v3,
        Env.get_cons_zero, Env.get_cons_succ, cGsTy, Ty.denote, hp_arg, hm_arg] at hs1_epA hs1_epB hs1_idxP ⊢
      cases hp : CryptoGames.SM.partyEnc P <;>
        simp only [hp, ↓reduceIte, Bool.false_eq_true] at hs1_idxP ⊢ <;>
        exact ⟨by omega, by omega, hpm_len⟩
    · intro r0 hr0
      dsimp only [esG, Expr.eval, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hs1_tr hr0
      rw [hs1_tr] at hr0
      exact hInv0.2.2.2.2.2.2 r0 hr0

theorem gen_challEC_wfit [BitCodec Pt] [Zero Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {HsInv : ℕ → hsT.denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L Δ qep_c : ℕ) (cfg : ConfigEC OO_gc)
    (hcfg_msg : ∀ {Γ₁} (eE : Expr OO_gc Γ₁ .nat) (bE : Expr OO_gc Γ₁ .bool)
      (xE yE : Expr OO_gc Γ₁ (.base .msg)) (ρ₁ : Env Γ₁),
      (cfg.challMsgE eE bE xE yE).eval ρ₁ = xE.eval ρ₁ ∨
        (cfg.challMsgE eE bE xE yE).eval ρ₁ = yE.eval ρ₁)
    (π : Policy) {k : ℕ} (hk_lt : k < q)
    {P : Party} {m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    (hqIn : fig8QIn Pt ℓ w n (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))
    {Γ'}
    (esE : Expr OO_gc Γ' (esTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_gc Γ'
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (ρ : Env Γ')
    (harg : argE.eval ρ = (CryptoGames.SM.partyEnc P, m₀, m₁, r))
    (hh : HsInv (q - (k + 1)) (esE.eval ρ).2.1)
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (esE.eval ρ).1) :
    AllWFPathsG WF_W useQ 2
      (fun res =>
        sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))) res.1 ∧
        HsInv (q - k) res.2.2.1 ∧
        GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((challEC hk L Δ qep_c cfg π esE argE).eval ρ) := by
  have hInv0 : GenGsWFit locSS locRS VpExtra n q k (esE.eval ρ).1 := hInv.mono (Nat.le_succ k)
  have hh0 : HsInv (q - k) (esE.eval ρ).2.1 := hHk.hs_mono (by omega) hh
  obtain ⟨hm0_len, hm1_len, _⟩ := fig8QIn_ch_msg_len hqIn
  have hp_arg : (argE.eval ρ).1 = CryptoGames.SM.partyEnc P := congrArg Prod.fst harg
  have hm0_arg : (argE.eval ρ).2.1 = m₀ := congrArg (fun x => x.2.1) harg
  have hm1_arg : (argE.eval ρ).2.2.1 = m₁ := congrArg (fun x => x.2.2.1) harg
  unfold challEC
  rw [eval_bind_ret]
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh0,
      by ewf hInv0⟩)
    (fun _ => ?_)
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh0,
      by ewf hInv0⟩)
    (fun s1 hep => ?_)
  obtain ⟨hs1_st, hs1_epA, hs1_epB, hs1_idxP, hs1_idxO, hs1_tr⟩ :=
    gen_cEpMgmtE_step Δ qep_c n q k hk_lt (esG (O' := OO_gc) (.fst (.var .zero))) (.fst (.snd (.var .zero)))
      (isSomeE (.snd (.snd (.snd (.snd (.var .zero))))))
      (.cons ((Expr.pair esE argE).eval ρ) ρ)
      (by ewf hInv) hep
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh0,
      by ewf hInv0⟩)
    (fun _ => ?_)
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by dsimp only [esSetAbort, esMk, esH, Expr.eval, Expr.v0, Expr.v1,
           Env.get_cons_zero, Env.get_cons_succ]; exact hh0,
      by dsimp only [esSetAbort, esMk, esG, Expr.eval, Expr.v0, Expr.v1,
           Env.get_cons_zero, Env.get_cons_succ]; exact hInv0⟩)
    (fun _ => ?_)
  rw [eval_bind]
  have hvp_s1 : GenVpWFit locSS locRS VpExtra (q - (k + 1))
      ((pGet (O' := OO_gc) (cGsSt (.var .zero)) (.fst (.snd (.var (.succ .zero))))).eval
        (.cons s1 (.cons ((Expr.pair esE argE).eval ρ) ρ))) := by
    rw [pGet_eval_ite]
    dsimp only [cGsSt, esG, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hs1_st
    simp only [cGsSt, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hs1_st, hp_arg]
    exact genGsWFit_pGet_st hInv (CryptoGames.SM.partyEnc P)
  have hm_lt : q - (k + 1) < q := by omega
  refine allWFPathsG_bind_20 (gen_vSendC_wfit hPtFixed hHk hq32 hm_lt _ _ _ _ _ _ _ _
    (by ewf hh)
    hvp_s1) fun ⟨vsOpt, h'⟩ ⟨hh', hvs⟩ => ?_
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  rw [hm1] at hh'
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh',
      by ewf hInv0⟩)
    (fun ⟨st', hdr, ct⟩ hvs_eq => ?_)
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hvs_eq
  obtain ⟨hst', hhdr, hct60, _, hcap_ch⟩ := hvs st' hdr ct hvs_eq
  rw [hm1] at hst' hhdr
  have hhdr60 : hdr.1 < 2 ^ 60 := le_qk_lt_two_pow_60 hhdr hq32
  refine allWFPathsG_ret ⟨?_,
    by ewf hh',
    ?_⟩
  · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero]
    exact sharedWF_f8_ch_some (qep := qep) hPtFixed hWin hℓ hW hhdr60 hct60 hcap_ch
  · rw [pair_eval]; dsimp only
    rw [esMk, pair_eval]; dsimp only
    refine gen_cRecordE_wfit L Δ n q k _ _ _ _ _ _ ?_
      (by ewf hst')
      ⟨hs1_epA, hs1_epB⟩ ?_ ?_ ?_
    · simp only [esG, Expr.eval, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hp_arg] at hs1_st ⊢
      rw [hs1_st]
      cases hp : CryptoGames.SM.partyEnc P <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact hInv0.2.1
      · exact hInv0.1
    · simp only [Expr.eval, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hp_arg] at hs1_idxO ⊢
      exact hs1_idxO
    · refine ⟨?_, ?_, ?_⟩
      · simp only [pGet_eval_ite, cGsEpoch, Expr.eval, Expr.v2, Expr.v3,
          Env.get_cons_zero, Env.get_cons_succ, cGsTy, Ty.denote, hp_arg] at hs1_epA hs1_epB ⊢
        cases hp : CryptoGames.SM.partyEnc P <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      · simp only [pGet_eval_ite, cGsIdx, Expr.eval, Expr.v2, Expr.v3,
          Env.get_cons_zero, Env.get_cons_succ, cGsTy, Ty.denote, hp_arg] at hs1_idxP ⊢
        cases hp : CryptoGames.SM.partyEnc P <;>
          simp only [hp, ↓reduceIte, Bool.false_eq_true] at hs1_idxP ⊢ <;> omega
      · dsimp only [Expr.eval]
        rcases hcfg_msg _ _ _ _ _ with h0 | h1
        · rw [h0]
          dsimp only [Expr.eval, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
          rw [hm0_arg]; exact hm0_len
        · rw [h1]
          dsimp only [Expr.eval, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
          rw [hm1_arg]; exact hm1_len
    · intro r0 hr0
      dsimp only [esG, Expr.eval, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hs1_tr hr0
      rw [hs1_tr] at hr0
      exact hInv0.2.2.2.2.2.2 r0 hr0

theorem gen_corrEC_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n q : ℕ}
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {HsInv : ℕ → hsT.denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L : ℕ) (π : Policy) {k : ℕ} (hk_lt : k < q) {P : Party}
    {Γ'}
    (esE : Expr OO_gc Γ' (esTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) hsT))
    (pE : Expr OO_gc Γ' .bool)
    (ρ : Env Γ')
    (hp : pE.eval ρ = CryptoGames.SM.partyEnc P)
    (hh : HsInv (q - (k + 1)) (esE.eval ρ).2.1)
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (esE.eval ρ).1) :
    AllWFPathsG WF_W useQ 2
      (fun res =>
        sharedWF_f8 Pt ℓ w n q (.inr P) (res.1.map ckaPsDec) ∧
        HsInv (q - k) res.2.2.1 ∧
        GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((corrEC hk L π esE pE).eval ρ) := by
  have hInv0 : GenGsWFit locSS locRS VpExtra n q k (esE.eval ρ).1 := hInv.mono (Nat.le_succ k)
  have hh0 : HsInv (q - k) (esE.eval ρ).2.1 := hHk.hs_mono (by omega) hh
  unfold corrEC
  rw [eval_bind_ret]
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh0,
      by ewf hInv0⟩)
    (fun _ => ?_)
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh0,
      by ewf hInv0⟩)
    (fun _ => ?_)
  rw [eval_bind]
  have hvp_p : GenVpWFit locSS locRS VpExtra (q - (k + 1))
      ((pGet (O' := OO_gc) (cGsSt (esG (.fst (.var .zero)))) (.snd (.var .zero))).eval
        (.cons ((Expr.pair esE pE).eval ρ) ρ)) := by
    rw [pGet_eval_ite]
    simp only [cGsSt, esG, Expr.eval, Env.get_cons_zero, hp]
    exact genGsWFit_pGet_st hInv (CryptoGames.SM.partyEnc P)
  have hm_lt : q - (k + 1) < q := by omega
  refine allWFPathsG_bind_20 (hHk.reveal_wf hm_lt _ _ _ _ _ P
    (by ewf hh)
    hvp_p) fun ⟨revOpt, h'⟩ ⟨hh', hrev⟩ => ?_
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  rw [hm1] at hh'
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret (c := 0) ⟨sharedWF_f8_dflt ℓ w n q _,
      by ewf hh',
      by dsimp only [esMk, esG, Expr.eval, Expr.v0, Expr.v1,
           Env.get_cons_zero, Env.get_cons_succ]; exact hInv0⟩)
    (fun ps hps => ?_)
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hps
  refine allWFPathsG_ret (c := 0) ⟨by dsimp only [Option.map, Expr.eval, Expr.v0, Env.get_cons_zero]; exact hrev ps hps,
    by ewf hh',
    by
      rw [pair_eval]; dsimp only
      rw [esMk, pair_eval]; dsimp only
      exact gen_cAfterCorrE_wfit _ _ _
        (by ewf hInv0)⟩

theorem gen_implEC_wfit [BitCodec Pt] [Zero Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {HsInv : ℕ → hsT.denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L Δ qep_c : ℕ) (cfg : ConfigEC OO_gc)
    (hcfg_msg : ∀ {Γ₁} (eE : Expr OO_gc Γ₁ .nat) (bE : Expr OO_gc Γ₁ .bool)
      (xE yE : Expr OO_gc Γ₁ (.base .msg)) (ρ₁ : Env Γ₁),
      (cfg.challMsgE eE bE xE yE).eval ρ₁ = xE.eval ρ₁ ∨
        (cfg.challMsgE eE bE xE yE).eval ρ₁ = yE.eval ρ₁)
    (π : Policy) {k : ℕ} (hk_lt : k < q)
    {t : (Fig8G Pt ℓ).Domain} (hqIn : fig8QIn Pt ℓ w n t)
    {es : (esTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) hsT).denote}
    (hh : HsInv (q - (k + 1)) es.2.1)
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) es.1) :
    AllWFPathsG WF_W useQ 2
      (fun res =>
        sharedWF_f8 Pt ℓ w n q t
          ((CkaSmCd ℓ Pt).rdec t res.1) ∧
        HsInv (q - k) res.2.2.1 ∧
        GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((implEC hk L Δ qep_c maxForwardJumps cfg π (.var .zero) (.var (.succ .zero))).eval
        (.cons es (.cons
          ((CkaSmCd ℓ Pt).qenc t) .nil))) := by
  let Cd := CkaSmCd ℓ Pt
  unfold implEC
  rw [eval_bind_ret]
  have h0 : (Expr.pair (O := OO_gc) (.var .zero) (.var (.succ .zero))).eval
      (.cons es (.cons (Cd.qenc t) .nil)) = (es, Cd.qenc t) := rfl
  rw [h0]; clear h0
  rcases t with (((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · dsimp only [Cd, ckaSMCodec, eval_caseSum_gb, eval_bind]
    refine allWFPathsG_bind_20 (gen_transmitEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk L Δ qep_c π hk_lt hqIn _ _ _
      (by dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero])
      (by ewf hh)
      (by ewf hInv))
      fun ⟨out, es'⟩ ⟨hout, hh', hes'⟩ =>
        allWFPathsG_ret (c := 0) (by dsimp only [Cd, ckaSMCodec, Expr.eval, Expr.v0, Env.get_cons_zero]; exact ⟨hout, hh', hes'⟩)
  · dsimp only [Cd, ckaSMCodec, eval_caseSum_gb, eval_bind]
    refine allWFPathsG_bind_20 (gen_challEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk L Δ qep_c cfg hcfg_msg π hk_lt hqIn _ _ _
      (by dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero])
      (by ewf hh)
      (by ewf hInv))
      fun ⟨out, es'⟩ ⟨hout, hh', hes'⟩ =>
        allWFPathsG_ret (c := 0) (by dsimp only [Cd, ckaSMCodec, Expr.eval, Expr.v0, Env.get_cons_zero]; exact ⟨hout, hh', hes'⟩)
  · dsimp only [Cd, ckaSMCodec, eval_caseSum_gb, eval_bind]
    refine allWFPathsG_bind_20 (gen_deliverEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk L cfg hk_lt hqIn _ _ _
      (by dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero])
      (by ewf hh)
      (by ewf hInv))
      fun ⟨out, es'⟩ ⟨hout, hh', hes'⟩ =>
        allWFPathsG_ret (c := 0) (by dsimp only [Cd, ckaSMCodec, Expr.eval, Expr.v0, Env.get_cons_zero]; exact ⟨hout, hh', hes'⟩)
  · dsimp only [Cd, ckaSMCodec, eval_caseSum_gb, eval_bind]
    refine allWFPathsG_bind_20 (gen_injectEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk L Δ qep_c cfg hk_lt hqIn _ _ _
      (by dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero])
      (by ewf hh)
      (by ewf hInv))
      fun ⟨out, es'⟩ ⟨hout, hh', hes'⟩ =>
        allWFPathsG_ret (c := 0) (by dsimp only [Cd, ckaSMCodec, Expr.eval, Expr.v0, Env.get_cons_zero]; exact ⟨hout, hh', hes'⟩)
  · dsimp only [Cd, ckaSMCodec, eval_caseSum_gb, eval_bind]
    refine allWFPathsG_bind_20 (gen_corrEC_wfit (P := P) hHk L π hk_lt _ _ _
      (by dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero])
      (by ewf hh)
      (by ewf hInv))
      fun ⟨out, es'⟩ ⟨hout, hh', hes'⟩ =>
        allWFPathsG_ret (c := 0) (by dsimp only [Cd, ckaSMCodec, Expr.eval, Expr.v0, Env.get_cons_zero]; exact ⟨hout, hh', hes'⟩)

attribute [local irreducible] vSendC deliverEC injectEC

/-- Shared bucket-auth `transmit` step proof under `AllWFPathsG`, used by `redCKAAuth`,
`redPRNGAuth` (main & forged), and `redFSAuth`. -/
theorem gen_bucketAuth_tr_wfit [BitCodec Pt] [Zero Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT stT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra (fun _ _ => True) hk)
    (qep_c : ℕ) {k : ℕ} (hk_lt : k < q)
    {P : Party} {pm : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    {Γ'} {ρ : Env Γ'}
    (proj : stT.denote → (esTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) hsT).denote)
    {es0E : Expr OO_gc Γ' (esTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) hsT)}
    {pE : Expr OO_gc Γ' .bool}
    {rE : Expr OO_gc Γ' (.opt (.base .ccoins))}
    {condE : Expr OO_gc Γ' .bool}
    {ret0E retNoneE : Expr OO_gc Γ'
      (.prod (ckaSMR (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) stT)}
    {vSendComp : Comp OO_gc I' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) :: Γ')
      (.prod (.opt (.prod (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)
        (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))) hsT)}
    {retFailE : Expr OO_gc
      ((.prod (.opt (.prod (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)
        (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))) hsT) ::
       cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) :: Γ')
      (.prod (ckaSMR (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) stT)}
    {retSuccE : Expr OO_gc
      ((.prod (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)
        (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) ::
       (.prod (.opt (.prod (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)
        (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))) hsT) ::
       cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) :: Γ')
      (.prod (ckaSMR (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) stT)}
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (es0E.eval ρ).1)
    (hret0 : (ret0E.eval ρ).1 = .inl (.inl (.inl (.inl none))) ∧ (proj (ret0E.eval ρ).2).1 = (es0E.eval ρ).1)
    (hretNone : (retNoneE.eval ρ).1 = .inl (.inl (.inl (.inl none))) ∧ (proj (retNoneE.eval ρ).2).1 = (es0E.eval ρ).1)
    (hvSend : ∀ s1, ∃ hE1 pE1 mE1 rE1,
      vSendComp.eval (.cons s1 ρ) =
        (vSendC hk hE1 (.var .zero) pE1 (pGet (cGsSt (.var .zero)) pE1) mE1
          (Expr.none (O := OO_gc)) rE1).eval (.cons s1 ρ))
    (hretFail : ∀ s1 vh,
      (retFailE.eval (.cons vh (.cons s1 ρ))).1 = .inl (.inl (.inl (.inl none))) ∧
      (proj (retFailE.eval (.cons vh (.cons s1 ρ))).2).1 = (es0E.eval ρ).1)
    (hretSucc : ∀ s1 vh st' ct,
      (retSuccE.eval (.cons (st', ct) (.cons vh (.cons s1 ρ)))).1 = .inl (.inl (.inl (.inl (some ct)))) ∧
      ((s1.2.2.2.1.1 ≤ q - k ∧ s1.2.2.2.1.2 ≤ q - k) →
        s1.1 = (es0E.eval ρ).1.1 →
        (if pE.eval ρ then s1.2.2.2.2.1.1 else s1.2.2.2.2.1.2) ≤ q - k →
        (if pE.eval ρ then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) + 1 ≤ q - k →
        s1.2.2.2.2.2.2.1 = (es0E.eval ρ).1.2.2.2.2.2.2.1 →
        GenVpWFit locSS locRS VpExtra (q - k) st' →
        GenGsWFit locSS locRS VpExtra n q k
          (proj (retSuccE.eval (.cons (st', ct) (.cons vh (.cons s1 ρ)))).2).1)) :
    AllWFPathsG WF_W useQ 2
      (fun res =>
        sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inl (P, pm, r)))))
          ((ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
            (BitVec 256) (BitVec 256) (BitVec 256)
            (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).rdec
              (.inl (.inl (.inl (.inl (P, pm, r))))) res.1) ∧
        GenGsWFit locSS locRS VpExtra n q k (proj res.2).1)
      ((Comp.ite condE (Comp.ret ret0E)
        (Comp.caseOpt (cEpMgmtE 3 qep_c (esG es0E) pE (isSomeE rE))
          (Comp.ret retNoneE)
          (Comp.bind vSendComp
            (Comp.caseOpt (.fst (.var .zero))
              (Comp.ret retFailE)
              (Comp.ret retSuccE))))).eval ρ) := by
  have hInv0 : GenGsWFit locSS locRS VpExtra n q k (es0E.eval ρ).1 :=
    GenGsWFit.mono (Nat.le_succ k) hInv
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret (c := 2) (by
      rw [hret0.1, hret0.2]; dsimp only [ckaSMCodec]; exact ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩))
    (fun _ => ?_)
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret (c := 2) (by
      rw [hretNone.1, hretNone.2]; dsimp only [ckaSMCodec]; exact ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩))
    (fun s1 hep => ?_)
  obtain ⟨hs1_st, hs1_epA, hs1_epB, hs1_idxP, hs1_idxO, hs1_tr⟩ :=
    gen_cEpMgmtE_step (O' := OO_gc) (locSS := locSS) (locRS := locRS) (VpExtra := VpExtra)
      3 qep_c n q k hk_lt (esG es0E) pE (isSomeE rE) ρ hInv hep
  have hm_lt : q - (k + 1) < q := by omega
  obtain ⟨hE1, pE1, mE1, rE1, hvSend_eq⟩ := hvSend s1
  rw [eval_bind, hvSend_eq]
  have hvs_all := gen_vSendC_wfit (m := q - (k + 1)) hPtFixed hHk hq32 hm_lt
    hE1 (.var .zero) pE1 (pGet (cGsSt (.var .zero)) pE1) mE1 (Expr.none (O := OO_gc)) rE1
    (.cons s1 ρ) trivial (by
      rw [pGet_eval_ite]
      dsimp only [cGsSt, Expr.eval, Expr.v0, Env.get_cons_zero]
      rw [hs1_st]
      exact genGsWFit_pGet_st hInv _)
  refine allWFPathsG_bind_20 hvs_all fun ⟨vsOpt, h'⟩ ⟨_, hvs⟩ => ?_
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret (c := 0) (by
      rw [(hretFail s1 (vsOpt, h')).1, (hretFail s1 (vsOpt, h')).2]
      dsimp only [ckaSMCodec]
      exact ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩))
    (fun ⟨st', hdr, ct⟩ hvs_eq => ?_)
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hvs_eq
  obtain ⟨hst', hhdr, hct60, hcap_tr, _⟩ := hvs st' hdr ct hvs_eq
  rw [hm1] at hst' hhdr
  have hhdr60 : hdr.1 < 2 ^ 60 := le_qk_lt_two_pow_60 hhdr hq32
  obtain ⟨hsucc1, hsucc2⟩ := hretSucc s1 (vsOpt, h') st' (hdr, ct)
  refine allWFPathsG_ret (c := 0) ⟨?_, hsucc2 ⟨hs1_epA, hs1_epB⟩ hs1_st hs1_idxO (hm1 ▸ Nat.add_le_add_right hs1_idxP 1) hs1_tr hst'⟩
  rw [hsucc1]; dsimp only [ckaSMCodec]
  exact sharedWF_f8_tr_some (qep := qep) hPtFixed hWin hℓ hW hhdr60 hct60 hcap_tr

/-- Helper closing the `cRecordE` goal inside `gen_bucketAuth_tr_wfit`'s `hretSucc`. -/
theorem gen_bucketAuth_tr_record_wfit [BitCodec Pt] [Zero Pt]
    {γvT svT ssvT rsvT : Ty (fig8CkaSig ℓ Pt)}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {w n q k : ℕ} {P : Party} {pm : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    (hqIn : fig8QIn Pt ℓ w n (.inl (.inl (.inl (.inl (P, pm, r))))))
    {g0 s1 : (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)).denote}
    {st' : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote}
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) g0)
    (hs1_ep : s1.2.2.2.1.1 ≤ q - k ∧ s1.2.2.2.1.2 ≤ q - k)
    (hs1_st : s1.1 = g0.1)
    (hs1_idxO : (if CryptoGames.SM.partyEnc P then s1.2.2.2.2.1.1 else s1.2.2.2.2.1.2) ≤ q - k)
    (hs1_idxP : (if CryptoGames.SM.partyEnc P then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) + 1 ≤ q - k)
    (hs1_tr : s1.2.2.2.2.2.2.1 = g0.2.2.2.2.2.2.1)
    (hst' : GenVpWFit locSS locRS VpExtra (q - k) st')
    {Γ'} {ρ : Env Γ'}
    {s1E : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT))}
    {pE : Expr OO_gc Γ' .bool}
    {st'E : Expr OO_gc Γ' (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT)}
    {mE : Expr OO_gc Γ' (.base .msg)}
    {ctE : Expr OO_gc Γ' (CkaHdrCtT ℓ Pt)}
    (hs1E : s1E.eval ρ = s1) (hpE : pE.eval ρ = CryptoGames.SM.partyEnc P)
    (hst'E : st'E.eval ρ = st') (hmE : mE.eval ρ = pm) :
    GenGsWFit locSS locRS VpExtra n q k
      ((cRecordE (q + 1) 3 s1E pE st'E
        (.pair (.pair pE (.pair (pGet (cGsEpoch s1E) pE) (.add (pGet (cGsIdx s1E) pE) (.nat 1))))
          (.pair mE ctE)) (.bool false)).eval ρ) := by
  have hInv0 := GenGsWFit.mono (Nat.le_succ k) hInv
  have hpm_len := fig8QIn_tr_msg_len hqIn
  refine gen_cRecordE_wfit (q + 1) 3 n q k s1E pE st'E _ (.bool false) ρ ?_ (hst'E ▸ hst')
    (hs1E ▸ hs1_ep) (by rw [hs1E, hpE]; exact hs1_idxO) ?_ ?_
  · rw [hs1E, hpE, hs1_st]
    cases CryptoGames.SM.partyEnc P <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact hInv0.2.1
    · exact hInv0.1
  · dsimp only [Expr.eval]
    rw [pGet_eval_ite, pGet_eval_ite, hpE, hmE]
    dsimp only [cGsEpoch, cGsIdx, Expr.eval]
    rw [hs1E]
    cases hp : CryptoGames.SM.partyEnc P <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at hs1_idxP ⊢
    · exact ⟨hs1_ep.1, hs1_idxP, hpm_len⟩
    · exact ⟨hs1_ep.2, hs1_idxP, hpm_len⟩
  · intro r0 hr0
    rw [hs1E, hs1_tr] at hr0
    exact hInv0.2.2.2.2.2.2 r0 hr0

/-- Shared bucket-auth `corrupt` step proof under `AllWFPathsG`, used by `redCKAAuth`,
`redPRNGAuth` (main & forged), and `redFSAuth`. -/
theorem gen_bucketAuth_cr_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n q : ℕ}
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT stT : Ty (fig8CkaSig ℓ Pt)}
    {useQ : Bool} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {locSS : ssvT.denote → Option (RatchetSenderState (BitVec 256))}
    {locRS : rsvT.denote → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    {VpExtra : (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT).denote → Prop}
    {hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra (fun _ _ => True) hk)
    {k : ℕ} (hk_lt : k < q) (P : Party)
    {Γ'} {ρ : Env Γ'}
    (proj : stT.denote → (esTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) hsT).denote)
    {es0E : Expr OO_gc Γ' (esTy (fig8GenVpTy ℓ Pt γvT svT ssvT rsvT) hsT)}
    {pE : Expr OO_gc Γ' .bool}
    {ret0E : Expr OO_gc Γ'
      (.prod (ckaSMR (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) stT)}
    {revComp : Comp OO_gc I' Γ'
      (.prod (.opt (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) hsT)}
    {retFailE : Expr OO_gc
      ((.prod (.opt (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) hsT) :: Γ')
      (.prod (ckaSMR (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) stT)}
    {retSuccE : Expr OO_gc
      ((ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) ::
       (.prod (.opt (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) hsT) :: Γ')
      (.prod (ckaSMR (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) stT)}
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (es0E.eval ρ).1)
    (hret0 : (ret0E.eval ρ).1 = .inr none ∧ (proj (ret0E.eval ρ).2).1 = (es0E.eval ρ).1)
    (hrev : revComp.eval ρ = (hk.reveal (esH es0E) (esG es0E) pE (pGet (cGsSt (esG es0E)) pE)).eval ρ)
    (hretFail : ∀ rh, (retFailE.eval (.cons rh ρ)).1 = .inr none ∧
      (proj (retFailE.eval (.cons rh ρ)).2).1 = (es0E.eval ρ).1)
    (hretSucc : ∀ rh stOut,
      (retSuccE.eval (.cons stOut (.cons rh ρ))).1 = .inr (some stOut) ∧
      ∃ sE' pE', (proj (retSuccE.eval (.cons stOut (.cons rh ρ))).2).1 =
          (cAfterCorrE (O' := OO_gc) (q + 1) sE' pE').eval (.cons stOut (.cons rh ρ)) ∧
        sE'.eval (.cons stOut (.cons rh ρ)) = (esG es0E).eval ρ) :
    AllWFPathsG WF_W useQ 2
      (fun res =>
        sharedWF_f8 Pt ℓ w n q (.inr P)
          ((ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
            (BitVec 256) (BitVec 256) (BitVec 256)
            (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).rdec (.inr P) res.1) ∧
        GenGsWFit locSS locRS VpExtra n q k (proj res.2).1)
      ((Comp.ite (orE (esAbort es0E) (orE (cGsWin (esG es0E)) (.not (cCorrAllowedE (q + 1) (esG es0E) pE))))
        (Comp.ret ret0E)
        (Comp.bind revComp
          (Comp.caseOpt (.fst (.var .zero))
            (Comp.ret retFailE)
            (Comp.ret retSuccE)))).eval ρ) := by
  have hInv0 : GenGsWFit locSS locRS VpExtra n q k (es0E.eval ρ).1 :=
    GenGsWFit.mono (Nat.le_succ k) hInv
  refine allWFPathsG_ite
    (fun _ => allWFPathsG_ret (c := 2) (by
      rw [hret0.1, hret0.2]; dsimp only [ckaSMCodec]; exact ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩))
    (fun _ => ?_)
  rw [eval_bind, hrev]
  have hm_lt : q - (k + 1) < q := by omega
  refine allWFPathsG_bind_20
    (hHk.reveal_wf hm_lt _ _ _ _ _ P trivial (by
      rw [pGet_eval_ite]
      exact genGsWFit_pGet_st hInv _))
    fun ⟨revOpt, h'⟩ ⟨_, hrev_ok⟩ => ?_
  refine allWFPathsG_caseOpt
    (fun _ => allWFPathsG_ret (c := 0) (by
      rw [(hretFail (revOpt, h')).1, (hretFail (revOpt, h')).2]
      dsimp only [ckaSMCodec]
      exact ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩))
    (fun stOut hstOut => ?_)
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hstOut
  refine allWFPathsG_ret (c := 0) ⟨?_, ?_⟩
  · rw [(hretSucc (revOpt, h') stOut).1]; dsimp only [ckaSMCodec]
    exact hrev_ok stOut hstOut
  · obtain ⟨sE', pE', heq, hsEq⟩ := (hretSucc (revOpt, h') stOut).2
    rw [heq]
    exact gen_cAfterCorrE_wfit _ _ _ (hsEq.symm ▸ hInv0)

/-! #### Instantiation for `hooksFSC` (`redFSPriv` and `redFSPrivCoin`) -/

abbrev fig8FsHdrIfaceShallow (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

abbrev fig8FsHsTy (ℓ : ℕ) (Pt : Type) : Ty (fig8CkaSig ℓ Pt) :=
  @fsHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev fig8FsVpTy (ℓ : ℕ) (Pt : Type) : Ty (fig8CkaSig ℓ Pt) :=
  fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs))

/-- Per-party side invariant for `redFSPriv` / `redFSPrivCoin` at challenge epoch `i`:
only epoch `i` can ever hold an external (`some none`) receiver slot. -/
def VpExtraFS (i : ℕ) (vp : (fig8FsVpTy ℓ Pt).denote) : Prop :=
  ∀ ep, ep ≠ i → vp.2.2.2.1 ep ≠ some none

/-- Hook-state invariant for `hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0` after `m` elapsed queries:
1. Only epoch `i` can have `ext = true` in `fsHsCache`.
2. If `fsHsExt = some (ss_e, rs_e)`, its sender/receiver indices stay below `2 ^ 58 + m * 25001`
   and `rs_e.skippedKeys.length ≤ 260112 * (q + 2) + m * maxForwardJumps`. -/
def FsHsWFit (q i m : ℕ) (h : (fig8FsHsTy ℓ Pt).denote) : Prop :=
  (∀ ep entry, h.1 ep = some entry → entry.2.2.2 = true → ep = i) ∧
    (∀ ss_e rs_e, h.2.2.2.2.2.2 = some (ss_e, rs_e) →
      ss_e.lastIndex < 2 ^ 58 + m ∧
      rs_e.lastIndex < 2 ^ 58 + m * (maxForwardJumps + 1) ∧
      (∀ kv ∈ rs_e.skippedKeys, kv.1 < 2 ^ 58 + m * (maxForwardJumps + 1)) ∧
      rs_e.skippedKeys.length ≤ 260112 * (q + 2) + m * maxForwardJumps)

omit [DecidableEq Pt] in
theorem FsHsWFit.mono {q i m m' : ℕ} (hm : m ≤ m') {h : (fig8FsHsTy ℓ Pt).denote}
    (hh : FsHsWFit (ℓ := ℓ) (Pt := Pt) q i m h) :
    FsHsWFit (ℓ := ℓ) (Pt := Pt) q i m' h := by
  obtain ⟨hca, hext⟩ := hh
  refine ⟨hca, fun ss_e rs_e hex => ?_⟩
  obtain ⟨hss, hrs, hsk, hlen⟩ := hext ss_e rs_e hex
  have h1 : m * (maxForwardJumps + 1) ≤ m' * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ hm
  have h2 : m * maxForwardJumps ≤ m' * maxForwardJumps := Nat.mul_le_mul_right _ hm
  exact ⟨by omega, by omega, fun kv hkv => lt_of_lt_of_le (hsk kv hkv) (by omega), by omega⟩

theorem lookupFC_preserves_cache_ext [SampleableType Pt]
    (WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop)
    (L : ℕ) {Γ'} (hE : Expr OO_gc Γ' (fig8FsHsTy ℓ Pt))
    (ikE : Expr OO_gc Γ' (.base .i)) (ρ : Env Γ') :
    AllWFPathsQ WF_W 0
      (fun res => res.2.1 = (hE.eval ρ).1 ∧ res.2.2.2.2.2.2.2 = (hE.eval ρ).2.2.2.2.2.2)
      ((lookupFC L hE ikE : Comp OO_gc (fig8FsHdrIfaceShallow ℓ Pt) Γ' _).eval ρ) := by
  unfold lookupFC
  rw [eval_bind_ret]
  refine allWFPathsQ_caseOpt (fun _ => ?_) (fun _ _ => ?_)
  · rw [eval_bind]
    exact allWFPathsQ_bind_00 (allWFPathsQ_sample_true (fun _ => rfl) WF_W _ _ _) fun _ _ =>
      allWFPathsQ_ret (c := 0) (by
        dsimp only [fsHsSetTable, fsHsMk, fsHsCache, fsHsExt, Expr.eval, Expr.v0, Expr.v1,
          Env.get_cons_zero, Env.get_cons_succ]
        exact ⟨rfl, rfl⟩)
  · exact allWFPathsQ_ret ⟨rfl, rfl⟩

theorem rootFSC_priv_wf [SampleableType Pt]
    (WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop)
    (L i : ℕ) {Γ'} (hE : Expr OO_gc Γ' (fig8FsHsTy ℓ Pt))
    (tE : Expr OO_gc Γ' .nat) (ikE : Expr OO_gc Γ' (.base .i))
    (σE : Expr OO_gc Γ' (.base .sig)) (ρ : Env Γ') :
    AllWFPathsQ WF_W 0
      (fun res => res.2.1 = (hE.eval ρ).1 ∧ res.2.2.2.2.2.2.2 = (hE.eval ρ).2.2.2.2.2.2 ∧
        (∀ ik, res.1.2.2 = some ik → tE.eval ρ = i))
      ((rootFSC L ⟨false, none, i⟩ hE tE ikE σE :
        Comp OO_gc (fig8FsHdrIfaceShallow ℓ Pt) Γ' _).eval ρ) := by
  unfold rootFSC
  rw [eval_bind_ret]
  refine allWFPathsQ_ite
    (fun _ => allWFPathsQ_ret ⟨rfl, rfl, fun _ h => (opt_none_ne_some h).elim⟩)
    (fun _ => ?_)
  refine allWFPathsQ_ite (fun hteq_b => ?_) (fun _ => ?_)
  · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero, Ty.denote] at hteq_b
    have hteq : tE.eval ρ = i := of_decide_eq_true hteq_b
    refine allWFPathsQ_ite (fun hc => by simp [Expr.eval] at hc) (fun _ => ?_)
    rw [eval_bind]
    exact allWFPathsQ_bind_00 (lookupFC_preserves_cache_ext WF_W L _ _ _) fun ⟨_, h1⟩ ⟨hca, hext⟩ =>
      allWFPathsQ_ret (c := 0) ⟨by ewf hca,
        by ewf hext,
        fun _ _ => hteq⟩
  · refine allWFPathsQ_ite (fun hc => by simp [Expr.eval] at hc) (fun _ => ?_)
    exact allWFPathsQ_ret ⟨rfl, rfl, fun _ h => (opt_none_ne_some h).elim⟩

theorem extOfE_preserves_cache_ext
    (L j : ℕ) {Γ'} (hE : Expr OO_gc Γ' (fig8FsHsTy ℓ Pt))
    (sidE : Expr OO_gc Γ' (.opt (.base .i))) (ρ : Env Γ') :
    ((extOfE L j hE sidE).eval ρ).2.1 = (hE.eval ρ).1 ∧
      ((extOfE L j hE sidE).eval ρ).2.2.2.2.2.2.2 = (hE.eval ρ).2.2.2.2.2.2 ∧
      (((extOfE L j hE sidE).eval ρ).1 = true → ∃ ik, sidE.eval ρ = some ik) := by
  unfold extOfE
  rw [letE_eval, pair_eval]
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero]
  cases hsid : sidE.eval ρ with
  | none => exact ⟨rfl, rfl, fun h => by cases h⟩
  | some ik =>
      dsimp only [CryptoGames.SM.Construction.isExtE]
      rw [letE_eval, pair_eval, ite_eval]
      split_ifs <;>
        exact ⟨rfl, rfl, fun _ => ⟨ik, rfl⟩⟩

theorem fsQuery_eval_inr [SampleableType Pt]
    (WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop)
    {Γ'} (g : FSHdrTag)
    (argE : Expr OO_gc Γ' ((fig8FsHdrIfaceShallow ℓ Pt).dom g)) (ρ : Env Γ') :
    let x := argE.eval ρ
    let q_fs : (FsG Pt ℓ).Domain :=
      match g, x with
      | .tr, a => .inl (.inl (.inl (.inl (.inl a))))
      | .ch, a => .inl (.inl (.inl (.inl (.inr a))))
      | .cs, a => .inl (.inl (.inl (.inr a)))
      | .cr, a => .inl (.inl (.inr a))
      | .dl, a => .inl (.inr a)
      | .ij, a => .inr a
    AllWFPathsQ WF_W 1
      (fun out => ∃ y : (FsG Pt ℓ).Range q_fs, WF_W q_fs y ∧
        out = (fig8FsHdrIfaceShallow ℓ Pt).dec g x
          (by cases g <;> exact y))
      ((Comp.query (O := OO_gc) (I := fig8FsHdrIfaceShallow ℓ Pt) g argE).eval ρ) := by
  intro x q_fs
  dsimp only [Comp.eval]
  cases g <;>
    exact (AllWFPathsQ.query_inr WF_W _).map fun y hy => ⟨y, hy, rfl⟩

omit [DecidableEq Pt] in
theorem fsAtomicB_send_step (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B0 : ℕ)
    (ss : RatchetSenderState (BitVec 256)) (hdr : Header Pt)
    (pm : LibsignalMsgPublicPart × Plain ℓ) :
    ((fsAtomicB C ℓ encT idOf B0).send ss hdr pm).1.lastIndex = ss.lastIndex + 1 ∧
      ((fsAtomicB C ℓ encT idOf B0).send ss hdr pm).2.1 = ss.lastIndex + 1 ∧
      ((fsAtomicB C ℓ encT idOf B0).send ss hdr pm).2.2.1.1.length ≤ 2 * ℓ + 768 := by
  dsimp only [fsAtomicB, fsAtomic, fromAEADPRG, CryptoGames.AEADScheme.movePubPartToAD]
  exact ⟨rfl, rfl, aeadAtomicEnc_ser_len_le C ℓ encT idOf _ _ _⟩

omit [DecidableEq Pt] in
theorem fsAtomicB_initSender_lastIndex (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B0 : ℕ) (kVal : BitVec 256) :
    ((fsAtomicB C ℓ encT idOf B0).initSender kVal).lastIndex = 0 := rfl

omit [DecidableEq Pt] in
theorem fsAtomicB_initReceiver_skippedKeys (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B0 : ℕ) (kVal : BitVec 256) :
    ((fsAtomicB C ℓ encT idOf B0).initReceiver kVal).skippedKeys.length = 0 := rfl

omit [DecidableEq Pt] in
theorem fsAtomicB_initReceiver_rsReach (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B0 : ℕ) (kVal : BitVec 256) :
    RSReach maxForwardJumps 0 ((fsAtomicB C ℓ encT idOf B0).initReceiver kVal) :=
  RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps kVal

/-! #### Group B: Local-FS `HooksC` Bridge to `GenHooksCWFit` and 5 CKA/PRNG Reductions -/

omit [DecidableEq Pt] in
theorem gen_reveal_cr_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {γvT svT : Ty (fig8CkaSig ℓ Pt)} {m : ℕ} (hm_q : m ≤ q)
    {vp : (fig8VpTblTy ℓ Pt γvT svT).denote}
    (hvp : GenVpWFit some some (fun _ => True) m vp) (P : Party)
    {ps : (CkaPsT ℓ Pt).denote}
    (hvs_eq : (ckaPsDec ps).vS = vp.2.2.1)
    (hvr_eq : (ckaPsDec ps).vR = vp.2.2.2.1)
    (htc_eq : (ckaPsDec ps).tcur = vp.2.2.2.2.2.2) :
    sharedWF_f8 Pt ℓ w n q (.inr P) (some (ckaPsDec ps)) := by
  obtain ⟨htc, hvs, hnone, hvr, hsk, _⟩ := hvp
  have htc_ps : (ckaPsDec ps).tcur ≤ m := htc_eq ▸ htc
  have h2_60 : (2 ^ 32 : ℕ) < 2 ^ 60 := by decide
  have hm25k_lt : m * (maxForwardJumps + 1) < 2 ^ 60 := by
    have hle : m * (maxForwardJumps + 1) ≤ q * 25001 := by
      unfold maxForwardJumps; nlinarith
    have hq_lt : q < 2 ^ 32 := by omega
    have h25k : 25001 < 2 ^ 28 := by decide
    have hmul : q * 25001 < 2 ^ 32 * 2 ^ 28 := Nat.mul_lt_mul'' hq_lt h25k
    omega
  refine sharedWF_f8_cr_of_skSum (qep := qep) hPtFixed hWin hℓ hW
    (by omega) (by omega)
    (fun ss hss => by rw [hvs_eq] at hss; have := hvs ss hss ss rfl; omega)
    (fun ep hep => by
      have hep' : ep > vp.2.2.2.2.2.2 := htc_eq ▸ hep
      rw [hvr_eq]; exact hnone ep hep')
    (fun ep rs hrs => ?_)
    (by
      have hbind : (fun ep => (vp.2.2.2.1 ep).bind some) = vp.2.2.2.1 := by
        funext ep; cases vp.2.2.2.1 ep <;> rfl
      rw [hbind] at hsk
      have hsk_ps : vrSkippedSum (ckaPsDec ps).tcur (ckaPsDec ps).vR ≤ m * maxForwardJumps := by
        rw [htc_eq, hvr_eq]; exact hsk
      unfold maxForwardJumps at hsk_ps; nlinarith)
  rw [hvr_eq] at hrs
  obtain ⟨hlast, hkv_le⟩ := hvr ep rs hrs rs rfl
  exact ⟨by omega, fun kv hkv => by have := hkv_le kv hkv; omega⟩

theorem genGsWFit_init_mkParties [BitCodec Pt]
    {γvT svT : Ty (fig8CkaSig ℓ Pt)} (n q : ℕ)
    {Γ' : List (Ty (fig8CkaSig ℓ Pt))}
    (γAE γBE : Expr OO_gc Γ' γvT)
    (σE : Expr OO_gc Γ' svT)
    (kE : Expr OO_gc Γ' (.base .k))
    (bE : Expr OO_gc Γ' .bool)
    (ρ : Env Γ') :
    let parties := mkPartiesE γAE γBE σE
      (Expr.op (O := OO_gc) CKAOp.fsInitSender kE)
      (Expr.op (O := OO_gc) CKAOp.fsInitReceiver kE)
    GenGsWFit some some (fun _ => True) n q q
      ((cGsInitE (vpT := fig8VpTblTy ℓ Pt γvT svT) (.fst parties) (.snd parties) bE).eval ρ) := by
  intro parties
  dsimp only [GenGsWFit, GenVpWFit, cGsInitE, cGsMk, parties, mkPartiesE, vpMk,
    fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Expr.eval, Expr.v0,
    Env.get_cons_zero, Env.get_cons_succ, Ty.denote]
  rw [Nat.sub_self]
  refine ⟨⟨le_rfl, fun _ h => (opt_none_ne_some h).elim, ?_, ?_, ?_, trivial⟩,
    ⟨le_rfl, fun ss hss ss' hss' => ?_, fun _ _ => rfl, fun _ _ h => (opt_none_ne_some h).elim, ?_, trivial⟩,
    le_rfl, le_rfl, le_rfl, le_rfl, fun _ hr => by cases hr⟩
  · intro ep hep
    have hne : ep ≠ 0 := by omega
    simp [hne]
  · intro ep rs hrs rs' hrs'
    by_cases he0 : ep = 0
    · simp only [he0, ↓reduceIte, Option.some.injEq] at hrs hrs'
      subst hrs; subst hrs'
      exact fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 _
    · simp only [he0, ↓reduceIte] at hrs; exact (opt_none_ne_some hrs).elim
  · simp [vrSkippedSum, fsAtomicB_initReceiver_skippedKeys]
  · injection hss with hss; injection hss' with hss'; subst hss; subst hss'
    simp [fsAtomicB_initSender_lastIndex]
  · simp [vrSkippedSum]

theorem genGsWFit_init_abortedParties [BitCodec Pt] (n q : ℕ)
    {Γ' : List (Ty (fig8CkaSig ℓ Pt))}
    (γAE γBE : Expr OO_gc Γ' (.base .γ))
    (bE : Expr OO_gc Γ' .bool)
    (ρ : Env Γ') :
    let parties := abortedPartiesE γAE γBE
    GenGsWFit (γvT := .base .γ) (svT := .opt (.base .sig)) some some (fun _ => True) n q q
      ((cGsInitE (vpT := fig8VpTblTy ℓ Pt (.base .γ) (.opt (.base .sig)))
        (.fst parties) (.snd parties) bE).eval ρ) := by
  intro parties
  dsimp only [GenGsWFit, GenVpWFit, cGsInitE, cGsMk, parties, abortedPartiesE, vpMk,
    Expr.eval, Expr.v0, Env.get_cons_zero, Env.get_cons_succ, Ty.denote]
  rw [Nat.sub_self]
  refine ⟨⟨le_rfl, fun _ h => (opt_none_ne_some h).elim, fun _ _ => rfl,
      fun _ _ h => (opt_none_ne_some h).elim, ?_, trivial⟩,
    ⟨le_rfl, fun _ h => (opt_none_ne_some h).elim, fun _ _ => rfl,
      fun _ _ h => (opt_none_ne_some h).elim, ?_, trivial⟩,
    le_rfl, le_rfl, le_rfl, le_rfl, fun _ hr => by cases hr⟩ <;>
    simp [vrSkippedSum]

structure LocalHooksCWFit
    {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT hsT : Ty (fig8CkaSig ℓ Pt)}
    (hk : HooksC OO_gc I' γvT svT (.base .ss) (.base .rs) hsT) : Prop where
  startSend_wf : ∀ {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8VpTblTy ℓ Pt γvT svT)))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (γE : Expr OO_gc Γ' γvT)
    (σE : Expr OO_gc Γ' svT)
    (rE : Expr OO_gc Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ'),
    AllWFPaths (fun _ _ => True)
      (fun res => ∀ x, res.1 = some x → x.2.2.2.lastIndex = 0)
      ((hk.startSend hE ctxE pE tE γE σE rE).eval ρ)
  startRecv_wf : ∀ {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8VpTblTy ℓ Pt γvT svT)))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (γE : Expr OO_gc Γ' γvT)
    (σE : Expr OO_gc Γ' svT)
    (tnE : Expr OO_gc Γ' (.base .t))
    (ρ : Env Γ'),
    AllWFPaths (fun _ _ => True)
      (fun res => ∀ x, res.1 = some (some x) →
        RSReach maxForwardJumps 0 x.2.2 ∧ x.2.2.skippedKeys.length = 0)
      ((hk.startRecv hE ctxE pE tE γE σE tnE).eval ρ)
  fsSend_eq : ∀ {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8VpTblTy ℓ Pt γvT svT)))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (ssE : Expr OO_gc Γ' (.base .ss))
    (hdrE : Expr OO_gc Γ' (CkaHdrT ℓ Pt))
    (mE : Expr OO_gc Γ' (.base .msg))
    (pairE : Expr OO_gc Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ'),
    (hk.fsSend hE ctxE pE tE ssE hdrE mE pairE).eval ρ =
      pure (some ((fsAtomicB C ℓ encT idOf B0).send (ssE.eval ρ) (hdrE.eval ρ) (mE.eval ρ)),
        hE.eval ρ)
  fsRecv_eq : ∀ {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8VpTblTy ℓ Pt γvT svT)))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (rsE : Expr OO_gc Γ' (.base .rs))
    (hdrE : Expr OO_gc Γ' (CkaHdrT ℓ Pt))
    (eE : Expr OO_gc Γ' (.base .ct))
    (recE : Expr OO_gc Γ' (.opt (.prod (.prod .bool (.prod .nat .nat))
      (.prod (.base .msg) (CkaHdrCtT ℓ Pt)))))
    (ρ : Env Γ'),
    (hk.fsRecv hE ctxE pE tE rsE hdrE eE recE).eval ρ =
      pure (some (((fsAtomicB C ℓ encT idOf B0).receive (rsE.eval ρ) (hdrE.eval ρ) (eE.eval ρ)).map
        fun (rs', idx, m) => (rs', min idx B0, m)), hE.eval ρ)
  commit_wf : ∀ {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8VpTblTy ℓ Pt γvT svT)))
    (pE : Expr OO_gc Γ' .bool)
    (oldE newE : Expr OO_gc Γ' (fig8VpTblTy ℓ Pt γvT svT))
    (ρ : Env Γ'),
    AllWFPaths (fun _ _ => True)
      (fun res => ∀ vp', res.1 = some vp' →
        vp'.2.2.1 = (newE.eval ρ).2.2.1 ∧
        vp'.2.2.2.1 = (newE.eval ρ).2.2.2.1 ∧
        vp'.2.2.2.2.2.2 = (newE.eval ρ).2.2.2.2.2.2)
      ((hk.commit hE ctxE pE oldE newE).eval ρ)
  reveal_wf : ∀ {Γ'}
    (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8VpTblTy ℓ Pt γvT svT)))
    (pE : Expr OO_gc Γ' .bool)
    (vpE : Expr OO_gc Γ' (fig8VpTblTy ℓ Pt γvT svT))
    (ρ : Env Γ'),
    AllWFPaths (fun _ _ => True)
      (fun res => ∀ ps, res.1 = some ps →
        (ckaPsDec ps).vS = (vpE.eval ρ).2.2.1 ∧
        (ckaPsDec ps).vR = (vpE.eval ρ).2.2.2.1 ∧
        (ckaPsDec ps).tcur = (vpE.eval ρ).2.2.2.2.2.2)
      ((hk.reveal hE ctxE pE vpE).eval ρ)

/-- Bridge any `LocalHooksCWFit` (Group B CKA/PRNG hook bundle) into `GenHooksCWFit false`. -/
theorem LocalHooksCWFit.toGenHooksCWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (fig8CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT hsT : Ty (fig8CkaSig ℓ Pt)}
    {hk : HooksC OO_gc I' γvT svT (.base .ss) (.base .rs) hsT}
    (hHk : LocalHooksCWFit hk) :
    GenHooksCWFit false (fun _ _ => True) w n q some some (fun _ => True) (fun _ _ => True) hk where
  hs_mono _ _ _ := trivial
  vpExtra_setVS _ := trivial
  vpExtra_setVR_same _ _ _ := trivial
  startSend_wf _ _ _ _ _ _ _ ρ _ :=
    (hHk.startSend_wf _ _ _ _ _ _ _ ρ).mono fun _ h =>
      ⟨trivial, fun x hx ss hss => Option.some.inj hss ▸ h x hx⟩
  startRecv_wf _ _ _ _ _ _ _ ρ _ _ _ _ :=
    (hHk.startRecv_wf _ _ _ _ _ _ _ ρ).mono fun _ h =>
      ⟨trivial, fun x hx => ⟨fun rs hrs => Option.some.inj hrs ▸ h x hx, trivial⟩⟩
  fsSend_wf := fun {m} hm {_} _ _ _ _ ssE hdrE mE _ ρ _ hss hhdr60 => by
    dsimp only [AllWFPathsG, Bool.false_eq_true, ↓reduceIte]
    rw [hHk.fsSend_eq]
    simp only [AllWFPaths, construct_pure]
    refine ⟨trivial, fun ss' ct h => ?_⟩
    have h := Option.some.inj h
    have ⟨hlast, hct1, hser⟩ := fsAtomicB_send_step C ℓ encT idOf B0 (ssE.eval ρ) (hdrE.eval ρ) (mE.eval ρ)
    have hss_le := hss (ssE.eval ρ) rfl
    have hss_eq : ((fsAtomicB C ℓ encT idOf B0).send (ssE.eval ρ) (hdrE.eval ρ) (mE.eval ρ)).1 = ss' :=
      congrArg Prod.fst h
    have hct_eq : ((fsAtomicB C ℓ encT idOf B0).send (ssE.eval ρ) (hdrE.eval ρ) (mE.eval ρ)).2 = ct :=
      congrArg Prod.snd h
    have hct1' : ((fsAtomicB C ℓ encT idOf B0).send (ssE.eval ρ) (hdrE.eval ρ) (mE.eval ρ)).2.1 < 2 ^ 60 :=
      le_m1_lt_two_pow_60 (by omega) hm hq32
    have hct60 : ct.1 < 2 ^ 60 := hct_eq ▸ hct1'
    have hlen : (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ 18 * ℓ + 2 ^ 18 :=
      hct_eq ▸ encode_hdr_ct_short_le hPtFixed hhdr60 hct1' hser
    exact ⟨fun s1 hs1 => by rw [← Option.some.inj hs1, ← hss_eq, hlast]; omega,
      hct60, hlen.trans short_ct_le_fig8AnsCap_tr, hlen.trans short_ct_le_fig8AnsCap_ch⟩
  fsRecv_wf := fun {m} hm {_} _ _ _ _ rsE hdrE eE _ ρ _ hrsv _ _ hser _ => by
    dsimp only [AllWFPathsG, Bool.false_eq_true, ↓reduceIte]
    rw [hHk.fsRecv_eq]
    simp only [AllWFPaths, construct_pure]
    refine ⟨trivial, fun rs' msgIdx pm h => ?_⟩
    have h := Option.some.inj h
    obtain ⟨⟨rs0, rawIdx, pm0⟩, hrec, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hraw, hrs', hsk, hpm⟩ :=
      fsAtomicB_receive_wfit C ℓ encT idOf B0 m (hrsv (rsE.eval ρ) rfl) hrec
    have hidx60 : min rawIdx B0 < 2 ^ 60 := by
      have h1 : rawIdx ≤ (q - (q - (m + 1))) * (maxForwardJumps + 1) := by
        rw [Nat.sub_sub_self (by omega)]; exact hraw
      exact (Nat.min_le_left _ _).trans_lt (le_qk_jumps_lt_two_pow_60 h1 hq32)
    refine ⟨fun rs1 h1 => Option.some.inj h1 ▸ hrs',
      (fun h => by cases h), hsk, hidx60, ?_⟩
    unfold sessQueryMaxF8 at hser
    dsimp only
    omega
  commit_wf := fun {_ _} _ _ _ _ newE ρ _ hnew =>
    (hHk.commit_wf _ _ _ _ newE ρ).mono fun _ h =>
      ⟨trivial, fun vp' hvp' => by
        obtain ⟨hvs, hvr, htc⟩ := h vp' hvp'
        dsimp only [GenVpWFit] at hnew ⊢
        rw [hvs, hvr, htc]
        exact hnew⟩
  reveal_wf := fun {m} hm {_} _ _ _ vpE ρ P _ hvp =>
    (hHk.reveal_wf _ _ _ vpE ρ).mono fun _ h =>
      ⟨trivial, fun ps hps => by
        obtain ⟨hvs, hvr, htc⟩ := h ps hps
        exact gen_reveal_cr_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW (by omega) hvp P hvs hvr htc⟩

local macro "wf_local_leaf" : tactic => `(tactic| (
  intro _ h
  dsimp only [realPartyE, vpSetΓ, vpMk, vpId, vpRoot, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat,
    ckaPsDec, fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    Env.get_cons_zero, Env.get_cons_succ, Ty.denote] at h
  first
  | exact (opt_none_ne_some h).elim
  | exact (opt_some_none_ne_some_some h).elim
  | (injection h with h; subst h; first | rfl | exact fsAtomicB_initSender_lastIndex _ _ _ _ _ _ | exact ⟨rfl, rfl, rfl⟩)
  | (injection h with h; injection h with h; subst h; exact ⟨fsAtomicB_initReceiver_rsReach (Pt := Pt) C ℓ encT idOf B0 _, rfl⟩)))

local syntax "wf_walk" : tactic
local macro_rules
  | `(tactic| wf_walk) => `(tactic| (
    try dsimp only
    (first
     | rw [eval_bind_ret]
     | (rw [eval_bind]; refine (AllWFPaths.true_trivial _).bind fun _ _ => ?_)
     | with_reducible refine allWFPaths_ite (fun _ => ?_) (fun _ => ?_)
     | with_reducible refine allWFPaths_caseOpt (fun _ => ?_) (fun _ _ => ?_)
     | (with_reducible refine allWFPaths_ret ?_; wf_local_leaf)) <;> wf_walk))

theorem initCKAEStateC_wfit [BitCodec Pt] [SampleableType Pt] (n q : ℕ) (mo : Mode) {Γ'}
    (bE : Expr OO_gc Γ' .bool) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun es => GenGsWFit some some (fun _ => True) n q q es.1)
      (((initCKAEStateC mo bE : Comp OO_gc (fig8CkaIfaceShallow ℓ Pt) Γ'
        (esTy (fig8CkaVpTy ℓ Pt) (fig8CkaHsTy ℓ Pt))).eval ρ)) := by
  unfold initCKAEStateC; rw [eval_bind_ret, eval_bind]
  refine (AllWFPaths.true_trivial _).bind fun _ _ => ?_; rw [eval_bind]
  refine (AllWFPaths.true_trivial _).bind fun _ _ => allWFPaths_ret
    (by rw [esMk, pair_eval]; exact genGsWFit_init_mkParties n q _ _ _ _ _ _)

theorem initPRNGEStateC_wfit [BitCodec Pt] [SampleableType Pt] (n q : ℕ) (mo : Mode) {Γ'}
    (bE : Expr OO_gc Γ' .bool) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun es => GenGsWFit some some (fun _ => True) n q q es.1)
      (((initPRNGEStateC mo bE : Comp OO_gc (fig8PrngIfaceShallow ℓ Pt) Γ'
        (esTy (fig8PrngVpTy ℓ Pt) _)).eval ρ)) := by
  unfold initPRNGEStateC; rw [eval_bind_ret, eval_bind]
  refine (AllWFPaths.true_trivial _).bind fun _ _ => ?_; rw [eval_bind]
  refine (AllWFPaths.true_trivial _).bind fun _ _ => allWFPaths_caseOpt
    (fun _ => allWFPaths_ret (by rw [esMk, pair_eval]; exact genGsWFit_init_abortedParties n q _ _ _ _))
    (fun _ _ => allWFPaths_ret (by rw [esMk, pair_eval]; exact genGsWFit_init_mkParties n q _ _ _ _ _ _))

theorem initPRNGBucketAuthEStateC_wfit [BitCodec Pt] [SampleableType Pt]
    (n q L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'} (bE : Expr OO_gc Γ' .bool) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun es => GenGsWFit some some (fun _ => True) n q q es.1)
      (((initPRNGBucketAuthEStateC L tL t bE : Comp OO_gc (fig8PrngIfaceShallow ℓ Pt) Γ'
        (esTy (fig8PrngVpTy ℓ Pt) (fig8PbaHsTy ℓ Pt))).eval ρ)) := by
  unfold initPRNGBucketAuthEStateC; rw [eval_bind_ret, eval_bind]
  refine (AllWFPaths.true_trivial _).bind fun _ _ => ?_; rw [eval_bind]
  refine (AllWFPaths.true_trivial _).bind fun _ _ => allWFPaths_caseOpt
    (fun _ => allWFPaths_ret (by rw [esMk, pair_eval]; exact genGsWFit_init_abortedParties n q _ _ _ _))
    (fun _ _ => allWFPaths_ret (by rw [esMk, pair_eval]; exact genGsWFit_init_mkParties n q _ _ _ _ _ _))

theorem ckaStartSendC_wf [SampleableType Pt] (Δcka : ℕ) (mo : Mode) {Γ'}
    (hE : Expr OO_gc Γ' (fig8CkaHsTy ℓ Pt)) (ctxE : Expr OO_gc Γ' (cGsTy (fig8CkaVpTy ℓ Pt)))
    (pE : Expr OO_gc Γ' .bool) (tE : Expr OO_gc Γ' .nat) (γE : Expr OO_gc Γ' (.opt (.base .γ)))
    (σE : Expr OO_gc Γ' (.base .sig)) (rE : Expr OO_gc Γ' (.opt (.base .ccoins))) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun res => ∀ x, res.1 = some x → x.2.2.2.lastIndex = 0)
      (((ckaStartSendC Δcka mo hE ctxE pE tE γE σE rE :
        Comp OO_gc (fig8CkaIfaceShallow ℓ Pt) Γ' _).eval ρ)) := by
  unfold ckaStartSendC; wf_walk

theorem ckaCommitC_wf [SampleableType Pt] (Δcka : ℕ) (mo : Mode) {Γ'}
    (hE : Expr OO_gc Γ' (fig8CkaHsTy ℓ Pt)) (ctxE : Expr OO_gc Γ' (cGsTy (fig8CkaVpTy ℓ Pt)))
    (pE : Expr OO_gc Γ' .bool) (oldE newE : Expr OO_gc Γ' (fig8CkaVpTy ℓ Pt)) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun res => ∀ vp', res.1 = some vp' →
        vp'.2.2.1 = (newE.eval ρ).2.2.1 ∧ vp'.2.2.2.1 = (newE.eval ρ).2.2.2.1 ∧
        vp'.2.2.2.2.2.2 = (newE.eval ρ).2.2.2.2.2.2)
      (((ckaCommitC Δcka mo hE ctxE pE oldE newE :
        Comp OO_gc (fig8CkaIfaceShallow ℓ Pt) Γ' _).eval ρ)) := by
  unfold ckaCommitC; wf_walk

theorem ckaRevealC_wf [SampleableType Pt] {Γ'}
    (hE : Expr OO_gc Γ' (fig8CkaHsTy ℓ Pt)) (ctxE : Expr OO_gc Γ' (cGsTy (fig8CkaVpTy ℓ Pt)))
    (pE : Expr OO_gc Γ' .bool) (vpE : Expr OO_gc Γ' (fig8CkaVpTy ℓ Pt)) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun res => ∀ ps, res.1 = some ps →
        (ckaPsDec ps).vS = (vpE.eval ρ).2.2.1 ∧ (ckaPsDec ps).vR = (vpE.eval ρ).2.2.2.1 ∧
        (ckaPsDec ps).tcur = (vpE.eval ρ).2.2.2.2.2.2)
      (((ckaRevealC hE ctxE pE vpE : Comp OO_gc (fig8CkaIfaceShallow ℓ Pt) Γ' _).eval ρ)) := by
  unfold ckaRevealC; wf_walk

local syntax "cka_startRecv_branch" : tactic
local macro_rules
  | `(tactic| cka_startRecv_branch) => `(tactic| (
    intro h
    try replace h := eq_some_some_of_ite_true h
    (first
     | split at h
     | exact (opt_none_ne_some h).elim
     | exact (opt_some_none_ne_some_some h).elim
     | (injection h with h; injection h with h; subst h
        exact ⟨fsAtomicB_initReceiver_rsReach (Pt := Pt) C ℓ encT idOf B0 _, rfl⟩)) <;> (revert h; cka_startRecv_branch)))

local macro "cka_startRecv_split" : tactic => `(tactic| (
  refine allWFPaths_ret fun x hx => ?_
  dsimp only [ckaStartRecvAnsE, ckaStartRecvBucketAnsE, ckaStartRecvUAnsE,
    fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hx
  revert hx; cka_startRecv_branch))

theorem hooksCKAC_localWFit [SampleableType Pt] (Δcka : ℕ) (mo : Mode) :
    LocalHooksCWFit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
      (lam := lam) (B0 := B0) (I' := fig8CkaIfaceShallow ℓ Pt)
      (hooksCKAC B0 Δcka mo : HooksC OO_gc (fig8CkaIfaceShallow ℓ Pt) (.opt (.base .γ)) (.base .sig)
        (.base .ss) (.base .rs) (fig8CkaHsTy ℓ Pt)) where
  startSend_wf := ckaStartSendC_wf Δcka mo
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAC, ckaStartRecvC]; cka_startRecv_split
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf := ckaCommitC_wf Δcka mo
  reveal_wf := ckaRevealC_wf

theorem hooksCKABucketC_localWFit [SampleableType Pt] (Δcka : ℕ) (tL : Option ℕ) :
    LocalHooksCWFit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
      (lam := lam) (B0 := B0) (I' := fig8CkaIfaceShallow ℓ Pt)
      (hooksCKABucketC B0 Δcka tL : HooksC OO_gc (fig8CkaIfaceShallow ℓ Pt) (.opt (.base .γ)) (.base .sig)
        (.base .ss) (.base .rs) (fig8CkaHsTy ℓ Pt)) where
  startSend_wf := ckaStartSendC_wf Δcka ⟨true, tL, 0⟩
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksCKABucketC]; cka_startRecv_split
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf := ckaCommitC_wf Δcka ⟨true, tL, 0⟩
  reveal_wf := ckaRevealC_wf

theorem hooksCKAUC_localWFit [SampleableType Pt] (Δcka : ℕ) (mo : Mode) :
    LocalHooksCWFit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
      (lam := lam) (B0 := B0) (I' := fig8CkaIfaceShallow ℓ Pt)
      (hooksCKAUC B0 Δcka mo : HooksC OO_gc (fig8CkaIfaceShallow ℓ Pt) (.opt (.base .γ)) (.base .sig)
        (.base .ss) (.base .rs) _) where
  startSend_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC, ckaStartSendUC]; wf_walk
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; cka_startRecv_split
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; wf_walk
  reveal_wf _ _ _ _ _ := by dsimp only [hooksCKAUC]; wf_walk

theorem hooksPRNGC_localWFit [SampleableType Pt] (mo : Mode) :
    LocalHooksCWFit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
      (lam := lam) (B0 := B0) (I' := fig8PrngIfaceShallow ℓ Pt)
      (hooksPRNGC B0 mo : HooksC OO_gc (fig8PrngIfaceShallow ℓ Pt) (.base .γ) (.opt (.base .sig))
        (.base .ss) (.base .rs) _) where
  startSend_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGC, prngStartSendC]; wf_walk
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGC, prngStartRecvC]; wf_walk
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf _ _ _ _ _ _ := by dsimp only [hooksPRNGC, prngCommitC]; wf_walk
  reveal_wf _ _ _ _ _ := by dsimp only [hooksPRNGC, prngRevealC]; wf_walk

theorem prngBucketAuthStartSendC_wf [SampleableType Pt] (L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO_gc Γ' (fig8PbaHsTy ℓ Pt)) (ctxE : Expr OO_gc Γ' (cGsTy (fig8PrngVpTy ℓ Pt)))
    (pE : Expr OO_gc Γ' .bool) (tE : Expr OO_gc Γ' .nat) (γE : Expr OO_gc Γ' (.base .γ))
    (σvE : Expr OO_gc Γ' (.opt (.base .sig))) (rE : Expr OO_gc Γ' (.opt (.base .ccoins))) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun res => ∀ x, res.1 = some x → x.2.2.2.lastIndex = 0)
      (((prngBucketAuthStartSendC L tL t hE ctxE pE tE γE σvE rE :
        Comp OO_gc (fig8PrngIfaceShallow ℓ Pt) Γ' _).eval ρ)) := by
  unfold prngBucketAuthStartSendC; wf_walk

theorem prngBucketAuthRevealC_wf [SampleableType Pt] (tL : Option ℕ) {Γ'}
    (hE : Expr OO_gc Γ' (fig8PbaHsTy ℓ Pt)) (ctxE : Expr OO_gc Γ' (cGsTy (fig8PrngVpTy ℓ Pt)))
    (pE : Expr OO_gc Γ' .bool) (vpE : Expr OO_gc Γ' (fig8PrngVpTy ℓ Pt)) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun res => ∀ ps, res.1 = some ps →
        (ckaPsDec ps).vS = (vpE.eval ρ).2.2.1 ∧ (ckaPsDec ps).vR = (vpE.eval ρ).2.2.2.1 ∧
        (ckaPsDec ps).tcur = (vpE.eval ρ).2.2.2.2.2.2)
      (((prngBucketAuthRevealC tL hE ctxE pE vpE :
        Comp OO_gc (fig8PrngIfaceShallow ℓ Pt) Γ' _).eval ρ)) := by
  unfold prngBucketAuthRevealC; wf_walk

theorem prngBucketAuthForgedHdrRevealC_wf [SampleableType Pt] (tL : Option ℕ) {Γ'}
    (hE : Expr OO_gc Γ' (fig8PbaHsTy ℓ Pt)) (ctxE : Expr OO_gc Γ' (cGsTy (fig8PrngVpTy ℓ Pt)))
    (pE : Expr OO_gc Γ' .bool) (vpE : Expr OO_gc Γ' (fig8PrngVpTy ℓ Pt)) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun res => ∀ ps, res.1 = some ps →
        (ckaPsDec ps).vS = (vpE.eval ρ).2.2.1 ∧ (ckaPsDec ps).vR = (vpE.eval ρ).2.2.2.1 ∧
        (ckaPsDec ps).tcur = (vpE.eval ρ).2.2.2.2.2.2)
      (((prngBucketAuthForgedHdrRevealC tL hE ctxE pE vpE :
        Comp OO_gc (fig8PrngIfaceShallow ℓ Pt) Γ' _).eval ρ)) := by
  unfold prngBucketAuthForgedHdrRevealC; wf_walk

theorem hooksPRNGBucketAuthForgedHdrC_localWFit [SampleableType Pt]
    (L Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    LocalHooksCWFit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
      (lam := lam) (B0 := B0) (I' := fig8PrngIfaceShallow ℓ Pt)
      (hooksPRNGBucketAuthForgedHdrC L B0 Δcka qep tL t :
        HooksC OO_gc (fig8PrngIfaceShallow ℓ Pt) (.base .γ) (.opt (.base .sig))
          (.base .ss) (.base .rs) (fig8PbaHsTy ℓ Pt)) where
  startSend_wf := prngBucketAuthStartSendC_wf L tL t
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC, prngBucketAuthStartRecvC]; wf_walk
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC, prngBucketAuthCommitC]; wf_walk
  reveal_wf := prngBucketAuthForgedHdrRevealC_wf tL

theorem hooksPRNGBucketAuthMainC_localWFit [SampleableType Pt]
    (L Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    LocalHooksCWFit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
      (lam := lam) (B0 := B0) (I' := fig8PrngIfaceShallow ℓ Pt)
      (hooksPRNGBucketAuthMainC L B0 Δcka qep tL t :
        HooksC OO_gc (fig8PrngIfaceShallow ℓ Pt) (.base .γ) (.opt (.base .sig))
          (.base .ss) (.base .rs) (fig8PbaHsTy ℓ Pt)) where
  startSend_wf := prngBucketAuthStartSendC_wf L tL t
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthMainC, prngBucketAuthMainStartRecvC]; wf_walk
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC, prngBucketAuthCommitC]; wf_walk
  reveal_wf := prngBucketAuthRevealC_wf tL
attribute [local irreducible]
  ckaStartSendC ckaStartRecvBucketAnsE ckaCommitC ckaRevealC
  prngBucketAuthStartSendC prngBucketAuthStartRecvC prngBucketAuthMainStartRecvC
  prngBucketAuthCommitC prngBucketAuthForgedHdrRevealC prngBucketAuthRevealC
  initCKAEStateC initPRNGEStateC initPRNGBucketAuthEStateC

attribute [local irreducible] fsAtomic aeadAtomic

theorem eq_of_ite_some_none {α : Type} {c : Bool} {x y : α}
    (h : (if c = true then some x else none) = some y) : x = y := by
  cases c
  · cases h
  · injection h

theorem ite_none_some_eq_some {α : Type} {P : Prop} {inst : Decidable P} {x y : α}
    (h : @ite (Option α) P inst none (some x) = some y) : ¬ P ∧ x = y := by
  cases inst with
  | isFalse hP => injection h with h; exact ⟨hP, h⟩
  | isTrue _ => cases h

theorem ite_none_some_eq_none {α : Type} {P : Prop} {inst : Decidable P} {x : α}
    (h : @ite (Option α) P inst none (some x) = none) : P := by
  cases inst with
  | isFalse _ => cases h
  | isTrue hP => exact hP

theorem ite_eq_function_update_inst {α : Type} {idx : ℕ} {acc : ℕ → α} {v1 v2 : α}
    {inst : ∀ j, Decidable (j = idx)} (hv : v1 = v2) :
    (fun j => @ite α (j = idx) (inst j) v1 (acc j)) = Function.update acc idx v2 := by
  subst hv
  funext j
  cases inst j with
  | isFalse hne => exact (Function.update_of_ne hne v1 acc).symm
  | isTrue heq => subst heq; exact (Function.update_self j v1 acc).symm

private theorem list_sum_map_le_of_eq_except (i : ℕ)
    (f1 f2 : ℕ → ℕ) (c0 : ℕ)
    (hi : f1 i = f2 i ∨ f1 i = c0)
    (hne : ∀ ep, ep ≠ i → f1 ep = f2 ep) :
    ∀ (xs : List ℕ), xs.Nodup →
      (xs.map f1).sum ≤ (xs.map f2).sum + (if i ∈ xs then c0 else 0)
  | [], _ => by simp
  | ep :: rest, hnd => by
      obtain ⟨hnotmem, hnd_rest⟩ := List.nodup_cons.mp hnd
      have ih := list_sum_map_le_of_eq_except i f1 f2 c0 hi hne rest hnd_rest
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases hei : i = ep
      · subst hei
        simp only [true_or, ↓reduceIte, hnotmem] at ih ⊢
        rcases hi with h1 | h2
        · rw [h1]; omega
        · rw [h2]; omega
      · have hne' : ep ≠ i := fun h => hei h.symm
        simp only [hei, false_or, hne ep hne']
        omega

private theorem list_sum_map_le_of_eq_except_range (tc i : ℕ)
    (f1 f2 : ℕ → ℕ) (c0 : ℕ)
    (hi : f1 i = f2 i ∨ f1 i = c0)
    (hne : ∀ ep, ep ≠ i → f1 ep = f2 ep) :
    (List.map f1 (List.range (tc + 1))).sum ≤
      (List.map f2 (List.range (tc + 1))).sum + c0 := by
  have h := list_sum_map_le_of_eq_except i f1 f2 c0 hi hne (List.range (tc + 1)) List.nodup_range
  split_ifs at h <;> omega

private theorem vrSkippedSum_le_of_eq_except (tc i : ℕ)
    (g1 g2 : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (rsExt : Option (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (hi : g1 i = g2 i ∨ g1 i = rsExt)
    (hne : ∀ ep, ep ≠ i → g1 ep = g2 ep) :
    vrSkippedSum tc g1 ≤ vrSkippedSum tc g2 + vrSkippedSum 0 (fun _ => rsExt) := by
  unfold vrSkippedSum
  have hr1 : List.range (0 + 1) = [0] := rfl
  rw [hr1, List.map_singleton, List.sum_singleton]
  dsimp only
  refine list_sum_map_le_of_eq_except_range tc i _ _ _ ?_ ?_
  · rcases hi with h1 | h2
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; exact Or.inr rfl
  · intro ep hne'
    rw [hne ep hne']

theorem fsHsWFit_fsHsSetCountTrans {q i m : ℕ} {Γ'}
    (hE : Expr OO_gc Γ' (fig8FsHsTy ℓ Pt))
    (cntE : Expr OO_gc Γ' .nat)
    (trE : Expr OO_gc Γ' _)
    (ρ : Env Γ')
    (hh : FsHsWFit q i m (hE.eval ρ)) :
    FsHsWFit q i m ((fsHsSetCountTrans hE cntE trE).eval ρ) := by
  dsimp only [FsHsWFit, fsHsSetCountTrans, fsHsMk, fsHsCache, fsHsExt, Expr.eval]
  exact hh

theorem fsQuery_tr [SampleableType Pt]
    (WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop)
    {Γ'} (argE : Expr OO_gc Γ' ((fig8FsHdrIfaceShallow ℓ Pt).dom .tr)) (ρ : Env Γ') :
    AllWFPathsQ WF_W 1
      (fun out => WF_W (.inl (.inl (.inl (.inl (.inl (argE.eval ρ)))))) out)
      ((Comp.query (O := OO_gc) (I := fig8FsHdrIfaceShallow ℓ Pt) .tr argE).eval ρ) :=
  AllWFPathsQ.query_inr WF_W _

theorem fsQuery_ch [SampleableType Pt]
    (WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop)
    {Γ'} (argE : Expr OO_gc Γ' ((fig8FsHdrIfaceShallow ℓ Pt).dom .ch)) (ρ : Env Γ') :
    AllWFPathsQ WF_W 1
      (fun out => WF_W (.inl (.inl (.inl (.inl (.inr (argE.eval ρ)))))) out)
      ((Comp.query (O := OO_gc) (I := fig8FsHdrIfaceShallow ℓ Pt) .ch argE).eval ρ) :=
  AllWFPathsQ.query_inr WF_W _

theorem fsQuery_dl [SampleableType Pt]
    (WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop)
    {Γ'} (argE : Expr OO_gc Γ' ((fig8FsHdrIfaceShallow ℓ Pt).dom .dl)) (ρ : Env Γ') :
    AllWFPathsQ WF_W 1
      (fun out => ∃ y : Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ)),
        WF_W (.inl (.inr (argE.eval ρ))) y ∧ out = y.map fsHdrRrEnc)
      ((Comp.query (O := OO_gc) (I := fig8FsHdrIfaceShallow ℓ Pt) .dl argE).eval ρ) :=
  (AllWFPathsQ.query_inr WF_W _).map fun y hy => ⟨y, hy, rfl⟩

theorem fsQuery_ij [SampleableType Pt]
    (WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop)
    {Γ'} (argE : Expr OO_gc Γ' ((fig8FsHdrIfaceShallow ℓ Pt).dom .ij)) (ρ : Env Γ') :
    AllWFPathsQ WF_W 1
      (fun out => ∃ y : Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ)),
        WF_W (.inr (argE.eval ρ)) y ∧ out = y.map fsHdrRrEnc)
      ((Comp.query (O := OO_gc) (I := fig8FsHdrIfaceShallow ℓ Pt) .ij argE).eval ρ) :=
  (AllWFPathsQ.query_inr WF_W _).map fun y hy => ⟨y, hy, rfl⟩

private theorem fsStartSendC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n q : ℕ} (i : ℕ) {m : ℕ} {Γ'}
    (hE : Expr OO_gc Γ' (fig8FsHsTy ℓ Pt))
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs)))))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (γE : Expr OO_gc Γ' (.base .γ))
    (σE : Expr OO_gc Γ' (.base .sig))
    (rE : Expr OO_gc Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ')
    (hh : FsHsWFit q i m (hE.eval ρ)) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 0
      (fun res => FsHsWFit q i m res.2 ∧
        ∀ x, res.1 = some x → ∀ ss, id x.2.2.2 = some ss → ss.lastIndex = 0)
      (((hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0 :
        HooksC OO_gc (fig8FsHdrIfaceShallow ℓ Pt) (.base .γ) (.base .sig)
          (.opt (.base .ss)) (.opt (.base .rs)) (fig8FsHsTy ℓ Pt)).startSend
        hE ctxE pE tE γE σE rE).eval ρ) := by
    dsimp only [hooksFSC, fsStartSendC]
    rw [eval_bind_ret, eval_bind]
    refine allWFPathsQ_bind_00
      (allWFPathsQ_caseOpt
        (fun _ => allWFPathsQ_sample_true (fun _ => rfl) (sharedWF_fs Pt ℓ w n q) _ _ _)
        (fun _ _ => allWFPathsQ_ret trivial))
      fun coins _ => ?_
    rw [eval_bind]
    refine allWFPathsQ_bind_00 (rootFSC_priv_wf (sharedWF_fs Pt ℓ w n q) (q + 1) i _ _ _ _ _)
      fun ⟨⟨σ', kVal, sid⟩, h1⟩ ⟨hca1, hext1, hsid_i⟩ => ?_
    dsimp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hca1 hext1 hsid_i
    have hextP := extOfE_preserves_cache_ext (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) (B0 := B0) (q + 1) 0
      (.snd .v0) (.snd (.snd (.fst .v0)))
      (.cons ((σ', kVal, sid), h1) (.cons coins (.cons ((Expr.pair hE (.pair tE (.pair γE (.pair σE rE)))).eval ρ) ρ)))
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hextP
    refine allWFPathsQ_ret ⟨?_, fun x hx => ?_⟩
    · obtain ⟨hh_ca, hh_ext⟩ := hh
      refine ⟨fun ep entry hentry hext_t => ?_, fun ss_e rs_e hex => ?_⟩
      · dsimp only [fsHsSetCache, fsHsMk, fsHsCache, Expr.eval, Expr.v0, Expr.v2,
          Env.get_cons_zero, Env.get_cons_succ] at hentry
        by_cases hep : ep = tE.eval ρ
        · simp only [hep, ↓reduceIte, Option.some.injEq] at hentry
          subst hentry
          obtain ⟨ik, hik⟩ := hextP.2.2 hext_t
          exact hep.trans (hsid_i ik hik)
        · simp only [hep, ↓reduceIte] at hentry
          erw [hextP.1] at hentry
          rw [hca1] at hentry
          exact hh_ca ep entry hentry hext_t
      · dsimp only [fsHsSetCache, fsHsMk, fsHsExt, Expr.eval, Expr.v0, Env.get_cons_zero] at hex
        erw [hextP.2.1] at hex; rw [hext1] at hex
        exact hh_ext ss_e rs_e hex
    · dsimp only [ite_eval, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
        Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, Ty.denote] at hx
      injection hx with hx
      rcases Prod.mk.inj hx with ⟨_, hx2⟩
      rcases Prod.mk.inj hx2 with ⟨_, hx3⟩
      rcases Prod.mk.inj hx3 with ⟨_, hssv⟩
      rw [← hssv]
      intro ss hss
      dsimp only [id] at hss
      obtain ⟨_, rfl⟩ := ite_none_some_eq_some hss
      exact fsAtomicB_initSender_lastIndex C ℓ encT idOf B0 kVal

private theorem fsStartRecvC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n q : ℕ} (i : ℕ) {m : ℕ} {Γ'}
    (hE : Expr OO_gc Γ' (fig8FsHsTy ℓ Pt))
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs)))))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (γE : Expr OO_gc Γ' (.base .γ))
    (σE : Expr OO_gc Γ' (.base .sig))
    (tnE : Expr OO_gc Γ' (.base .t))
    (ρ : Env Γ')
    (vp : (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs))).denote)
    (hh : FsHsWFit q i m (hE.eval ρ))
    (hex : VpExtraFS i vp)
    (_ht_eq : tE.eval ρ = vp.2.2.2.2.2.2 + 1) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 0
      (fun res => FsHsWFit q i m res.2 ∧
        ∀ x, res.1 = some (some x) →
          (∀ rs, id x.2.2 = some rs →
            RSReach maxForwardJumps 0 rs ∧ rs.skippedKeys.length = 0) ∧
          VpExtraFS i (vp.1, x.2.1, vp.2.2.1, Function.update vp.2.2.2.1 (tE.eval ρ) (some x.2.2),
            x.1, vp.2.2.2.2.2.1, tE.eval ρ))
      (((hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0 :
        HooksC OO_gc (fig8FsHdrIfaceShallow ℓ Pt) (.base .γ) (.base .sig)
          (.opt (.base .ss)) (.opt (.base .rs)) (fig8FsHsTy ℓ Pt)).startRecv
        hE ctxE pE tE γE σE tnE).eval ρ) := by
    dsimp only [hooksFSC, fsStartRecvC]
    rw [eval_bind_ret]
    refine allWFPathsQ_caseOpt
      (fun _ => allWFPathsQ_ite
        (fun hc => by simp [Expr.eval] at hc)
        (fun _ => allWFPathsQ_ret
          ⟨by ewf hh,
           fun _ h => (opt_some_none_ne_some_some h).elim⟩))
      (fun ⟨σc, kVal, ext⟩ hhon => ?_)
    have hext_i : (ext : Bool) = true → tE.eval ρ = i := by
      dsimp only [fsHsCache, ite_eval, Expr.eval, Expr.v0, Env.get_cons_zero] at hhon
      rcases hca : (hE.eval ρ).1 (tE.eval ρ) with _ | ⟨tCached, entry⟩
      · rw [hca] at hhon; exact (opt_none_ne_some hhon).elim
      · rw [hca] at hhon
        dsimp only at hhon
        have hentry := eq_of_ite_some_none hhon
        subst hentry
        exact fun he => hh.1 (tE.eval ρ) (tCached, σc, kVal, ext) hca he
    refine allWFPathsQ_ret
      ⟨by ewf hh,
       fun x hx => ?_⟩
    dsimp only [ite_eval, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
      Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, Ty.denote] at hx
    injection hx with hx
    injection hx with hx
    subst hx
    refine ⟨fun rs hrs => ?_, fun ep hne => ?_⟩
    · dsimp only [id] at hrs
      rcases hext_b : (ext : Bool) with _ | _ <;> rw [hext_b] at hrs
      · injection hrs with hrs; subst hrs
        exact ⟨fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 kVal,
          fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 kVal⟩
      · exact (opt_none_ne_some hrs).elim
    · dsimp only [VpExtraFS]
      by_cases hep : ep = tE.eval ρ
      · subst hep
        rw [Function.update_self]
        intro hbad
        injection hbad with hbad
        rcases hext_b : (ext : Bool) with _ | _ <;> rw [hext_b] at hbad
        · exact opt_some_ne_none hbad
        · exact hne (hext_i hext_b)
      · rw [Function.update_of_ne hep]
        exact hex ep hne

private theorem fsFsSendC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (i : ℕ) {m : ℕ} (hm : m < q) {Γ'}
    (hE : Expr OO_gc Γ' (fig8FsHsTy ℓ Pt))
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs)))))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (ssvE : Expr OO_gc Γ' (.opt (.base .ss)))
    (hdrE : Expr OO_gc Γ' (CkaHdrT ℓ Pt))
    (mE : Expr OO_gc Γ' (.base .msg))
    (pairE : Expr OO_gc Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ')
    (hh : FsHsWFit q i m (hE.eval ρ))
    (hssv : ∀ ss, id (ssvE.eval ρ) = some ss → ss.lastIndex ≤ m)
    (hhdr60 : (hdrE.eval ρ).1 < 2 ^ 60) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 2
      (fun res => FsHsWFit q i (m + 1) res.2 ∧
        ∀ ssv' ct, res.1 = some (ssv', ct) →
          (∀ ss', id ssv' = some ss' → ss'.lastIndex ≤ m + 1) ∧
          ct.1 < 2 ^ 60 ∧
          (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
          (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .ch)
      (((hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0 :
        HooksC OO_gc (fig8FsHdrIfaceShallow ℓ Pt) (.base .γ) (.base .sig)
          (.opt (.base .ss)) (.opt (.base .rs)) (fig8FsHsTy ℓ Pt)).fsSend
        hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) := by
    dsimp only [hooksFSC, fsFsSendC]
    rw [eval_bind_ret]
    refine allWFPathsQ_caseOpt (fun hssv_none => ?_) (fun ss hssv_some => ?_)
    · refine allWFPathsQ_caseOpt (fun hext_none => ?_) (fun ⟨ss_e, rs_e⟩ hext_some => ?_)
      · dsimp only [fsHsExt, Expr.eval, Expr.v0, Env.get_cons_zero] at hext_none
        rw [eval_bind]
        refine allWFPathsQ_bind_11
          (P := fun p : Bool × (fig8FsHsTy ℓ Pt).denote => FsHsWFit q i m p.2) ?_
          fun ⟨ok, h1⟩ hh1 => ?_
        · refine allWFPathsQ_ite (fun _ => ?_)
            (fun _ => allWFPathsQ_ret (c := 1)
              (by ewf hh))
          rw [eval_bind]
          refine allWFPathsQ_bind_10 (fsQuery_eval_inr (sharedWF_fs Pt ℓ w n q) .cs _ _)
            fun csOpt _ => ?_
          refine allWFPathsQ_caseOpt
            (fun _ => allWFPathsQ_ret (c := 0)
              (by ewf hh))
            (fun _ _ => allWFPathsQ_ret (c := 0)
              (by
                dsimp only [fsHsSetSCorr, fsHsMk, fsHsCache, fsHsExt,
                  Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
                exact hh))
        refine allWFPathsQ_ite
          (fun _ => allWFPathsQ_ret (c := 1)
            ⟨by ewf hh1.mono (Nat.le_succ m),
             fun _ _ h => (opt_none_ne_some h).elim⟩)
          (fun _ => ?_)
        rw [eval_bind]
        refine allWFPathsQ_bind_10
          (P := fun ctOpt : Option (ℕ × LibsignalCiphertextWithSalt32) =>
            ∀ ct, ctOpt = some ct →
              ct.1 < 2 ^ 60 ∧
              (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
              (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .ch) ?_
          fun ctOpt hctOpt => ?_
        · refine allWFPathsQ_caseOpt (fun _ => ?_) (fun mPair _ => ?_)
          · refine AllWFPathsQ.mono ?_ le_rfl (fsQuery_tr (sharedWF_fs Pt ℓ w n q) _ _)
            intro ctOpt hy ct hct
            subst hct
            obtain ⟨hidx58, hlen⟩ := sharedWF_fs_tr_some hy
            have hcaps := encode_hdr_fsCt_le_fig8AnsCap (q := q) (n := n) hPtFixed hhdr60 hlen
            exact ⟨by omega, hcaps.1, hcaps.2⟩
          · refine AllWFPathsQ.mono ?_ le_rfl (fsQuery_ch (sharedWF_fs Pt ℓ w n q) _ _)
            intro ctOpt hy ct hct
            subst hct
            obtain ⟨hidx58, hlen⟩ := sharedWF_fs_ch_some hy
            have hcaps := encode_hdr_fsCt_le_fig8AnsCap (q := q) (n := n) hPtFixed hhdr60 hlen
            exact ⟨by omega, hcaps.1, hcaps.2⟩
        refine allWFPathsQ_caseOpt
          (fun _ => allWFPathsQ_ret (c := 0)
            ⟨by ewf hh1.mono (Nat.le_succ m),
             fun _ _ h => (opt_none_ne_some h).elim⟩)
          (fun ct hct_eq => ?_)
        dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hct_eq
        obtain ⟨hct60, hcap_tr, hcap_ch⟩ := hctOpt ct hct_eq
        refine allWFPathsQ_ret (c := 0) ⟨?_, fun ssv' ct' hEq => ?_⟩
        · rw [pair_eval]; dsimp only
          exact fsHsWFit_fsHsSetCountTrans _ _ _ _
            (by ewf hh1.mono (Nat.le_succ m))
        · rw [pair_eval] at hEq
          dsimp only [some_eval, pair_eval, Expr.eval, Expr.v0, Env.get_cons_zero] at hEq
          injection hEq with hEq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨fun _ h => (opt_none_ne_some h).elim, hct60, hcap_tr, hcap_ch⟩
      · dsimp only [fsHsExt, Expr.eval, Expr.v0, Env.get_cons_zero] at hext_some
        obtain ⟨hss_e, hrs_e, hsk_e, hlen_e⟩ := hh.2 ss_e rs_e hext_some
        have hSend := fsAtomicB_send_step C ℓ encT idOf B0
          ss_e (hdrE.eval ρ) (mE.eval ρ)
        refine allWFPathsQ_ret ⟨?_, fun ssv' ct' hEq => ?_⟩
        · refine ⟨hh.1, fun ss' rs' hex' => ?_⟩
          dsimp only [fsHsSetExt, fsHsMk, fsHsExt, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
            Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, Ty.denote] at hex'
          injection hex' with hex'
          obtain ⟨hss_eq, hrs_eq⟩ := Prod.mk.inj hex'
          rw [← hss_eq, ← hrs_eq, hSend.1]
          have h1 : m * (maxForwardJumps + 1) ≤ (m + 1) * (maxForwardJumps + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_succ m)
          have h2 : m * maxForwardJumps ≤ (m + 1) * maxForwardJumps :=
            Nat.mul_le_mul_right _ (Nat.le_succ m)
          exact ⟨by omega, by omega, fun kv hkv => lt_of_lt_of_le (hsk_e kv hkv) (by omega), by omega⟩
        · dsimp only [Expr.eval, Expr.v0, Expr.v1, Ty.denote] at hEq
          repeat (first | erw [Env.get_cons_zero] at hEq | erw [Env.get_cons_succ] at hEq)
          dsimp only at hEq
          injection hEq with hEq
          obtain ⟨hssv_eq, hct_eq⟩ := Prod.mk.inj hEq
          rw [← hssv_eq, ← hct_eq]
          have hm60 : 2 ^ 58 + m < 2 ^ 60 := by
            have : (2 ^ 32 : ℕ) < 2 ^ 58 := by decide
            have : (2 ^ 58 : ℕ) + 2 ^ 32 < 2 ^ 60 := by decide
            omega
          have hidx60 : ((fsAtomicB C ℓ encT idOf B0).send
              ss_e (hdrE.eval ρ) (mE.eval ρ)).2.1 < 2 ^ 60 := by
            rw [hSend.2.1]; omega
          rcases hct_pair : ((fsAtomicB C ℓ encT idOf B0).send
              ss_e (hdrE.eval ρ) (mE.eval ρ)).2 with ⟨cIdx, wsc⟩
          rw [hct_pair] at hidx60
          have hwsc : wsc.1.1.length ≤ 2 * ℓ + 768 := by
            have := hSend.2.2; rwa [hct_pair] at this
          have hshort := encode_hdr_ct_short_le hPtFixed hhdr60 hidx60 hwsc
          exact ⟨fun _ h => (opt_none_ne_some h).elim, hidx60,
            hshort.trans short_ct_le_fig8AnsCap_tr,
            hshort.trans short_ct_le_fig8AnsCap_ch⟩
    · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hssv_some
      have hss_le : ss.lastIndex ≤ m := hssv ss hssv_some
      have hSend := fsAtomicB_send_step C ℓ encT idOf B0
        ss (hdrE.eval ρ) (mE.eval ρ)
      refine allWFPathsQ_ret ⟨by ewf hh.mono (Nat.le_succ m),
        fun ssv' ct' hEq => ?_⟩
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Ty.denote] at hEq
      repeat (first | erw [Env.get_cons_zero] at hEq | erw [Env.get_cons_succ] at hEq)
      dsimp only at hEq
      injection hEq with hEq
      obtain ⟨hssv_eq, hct_eq⟩ := Prod.mk.inj hEq
      rw [← hssv_eq, ← hct_eq]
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
      refine ⟨fun ss' hss' => ?_, hidx60,
        hshort.trans short_ct_le_fig8AnsCap_tr,
        hshort.trans short_ct_le_fig8AnsCap_ch⟩
      injection hss' with hss'; rw [← hss', hSend.1]; omega

private theorem fsFsRecvC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n q : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hB0 : B0 ≤ (q + 1) * (maxForwardJumps + 1))
    (i : ℕ) {m : ℕ} (_hm : m < q) {Γ'}
    (hE : Expr OO_gc Γ' (fig8FsHsTy ℓ Pt))
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs)))))
    (pE : Expr OO_gc Γ' .bool)
    (tE : Expr OO_gc Γ' .nat)
    (rsvE : Expr OO_gc Γ' (.opt (.base .rs)))
    (hdrE : Expr OO_gc Γ' (CkaHdrT ℓ Pt))
    (eE : Expr OO_gc Γ' (.base .ct))
    (recE : Expr OO_gc Γ' (.opt (.prod (.prod .bool (.prod .nat .nat))
      (.prod (.base .msg) (CkaHdrCtT ℓ Pt)))))
    (ρ : Env Γ')
    (hh : FsHsWFit q i m (hE.eval ρ))
    (hrsv : ∀ rs, id (rsvE.eval ρ) = some rs → RSReach maxForwardJumps m rs)
    (_hhdr60 : (hdrE.eval ρ).1 < 2 ^ 60)
    (_he60 : (eE.eval ρ).1 < 2 ^ 60)
    (hser_in : 9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec_len : ∀ r, recE.eval ρ = some r → (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 2
      (fun res => FsHsWFit q i (m + 1) res.2 ∧
        ∀ rsv' msgIdx pm, res.1 = some (some (rsv', msgIdx, pm)) →
          (∀ rs', id rsv' = some rs' → RSReach maxForwardJumps (m + 1) rs') ∧
          (id rsv' = none → id (rsvE.eval ρ) = none) ∧
          (match id rsv' with | none => 0 | some rs' => rs'.skippedKeys.length) ≤
            (match id (rsvE.eval ρ) with | none => 0 | some rs => rs.skippedKeys.length) +
              maxForwardJumps ∧
          msgIdx < 2 ^ 60 ∧
          (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
      (((hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0 :
        HooksC OO_gc (fig8FsHdrIfaceShallow ℓ Pt) (.base .γ) (.base .sig)
          (.opt (.base .ss)) (.opt (.base .rs)) (fig8FsHsTy ℓ Pt)).fsRecv
        hE ctxE pE tE rsvE hdrE eE recE).eval ρ) := by
    dsimp only [hooksFSC, fsFsRecvC]
    rw [eval_bind_ret]
    refine allWFPathsQ_caseOpt (fun hrsv_none => ?_) (fun rs hrsv_some => ?_)
    · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hrsv_none
      refine allWFPathsQ_caseOpt (fun hext_none => ?_) (fun ⟨ss_e, rs_e⟩ hext_some => ?_)
      · rw [eval_bind]
        refine allWFPathsQ_bind_20
          (P := fun resOpt : Option (Unit ⊕ (ℕ × Option (LibsignalMsgPublicPart × Plain ℓ))) =>
            ∀ msgIdx mo', resOpt = some (.inr (msgIdx, mo')) →
              msgIdx < 2 ^ 60 ∧
              ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) ?_
          fun resOpt hresOpt => ?_
        · refine AllWFPathsQ.mono (fun _ hx => hx) (by decide : 1 ≤ 2) ?_
          refine allWFPathsQ_caseOpt (fun _ => ?_) (fun _ _ => ?_)
          · refine AllWFPathsQ.mono ?_ le_rfl (fsQuery_ij (sharedWF_fs Pt ℓ w n q) _ _)
            intro resOpt ⟨y, hy, hy_eq⟩ msgIdx mo' hres
            subst hy_eq
            rcases y with _ | (_ | ⟨idx, m?⟩)
            · exact (opt_none_ne_some hres).elim
            · dsimp only [Option.map, fsHdrRrEnc] at hres
              injection hres with hres; cases hres
            · dsimp only [Option.map, fsHdrRrEnc] at hres
              injection hres with hres; injection hres with hres
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hres
              obtain ⟨hidx58, hpm⟩ := sharedWF_fs_ij_accepted hy
              exact ⟨by omega, hpm⟩
          · refine AllWFPathsQ.mono ?_ le_rfl (fsQuery_dl (sharedWF_fs Pt ℓ w n q) _ _)
            intro resOpt ⟨y, hy, hy_eq⟩ msgIdx mo' hres
            subst hy_eq
            rcases y with _ | (_ | ⟨idx, m?⟩)
            · exact (opt_none_ne_some hres).elim
            · dsimp only [Option.map, fsHdrRrEnc] at hres
              injection hres with hres; cases hres
            · dsimp only [Option.map, fsHdrRrEnc] at hres
              injection hres with hres; injection hres with hres
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hres
              obtain ⟨hidx58, hpm⟩ := sharedWF_fs_dl_accepted hy
              exact ⟨by omega, hpm⟩
        refine allWFPathsQ_caseOpt
          (fun _ => allWFPathsQ_ret (c := 0)
            ⟨by ewf hh.mono (Nat.le_succ m),
             fun _ _ _ h => (opt_none_ne_some h).elim⟩)
          (fun resSum hSome => ?_)
        refine allWFPathsQ_caseSum
          (fun _ _ => allWFPathsQ_ret (c := 0)
            ⟨by ewf hh.mono (Nat.le_succ m),
             fun _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
          (fun ⟨msgIdx, mo'⟩ hInr => ?_)
        dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome hInr
        obtain ⟨hidx60, hmo_len⟩ := hresOpt msgIdx mo' (hSome.trans (congrArg some hInr))
        refine allWFPathsQ_ret (c := 0) ⟨?_, fun rsv' idx' pm' hOut => ?_⟩
        · dsimp only [fsHsSetTrans, fsHsMk, fsHsCache, fsHsExt,
            Expr.eval, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
          exact hh.mono (Nat.le_succ m)
        · dsimp only [cRecMsg, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            Env.get_cons_zero, Env.get_cons_succ, id, Ty.denote] at hOut hrsv_none ⊢
          rcases hmo : mo' with _ | msg
          · rw [hmo] at hOut
            rcases hrec0 : recE.eval ρ with _ | r0
            · rw [hrec0] at hOut; exact (opt_none_ne_some hOut).elim
            · rw [hrec0] at hOut
              injection hOut with hOut; injection hOut with hOut
              rcases Prod.mk.inj hOut with ⟨rfl, hOut2⟩
              rcases Prod.mk.inj hOut2 with ⟨rfl, rfl⟩
              have hr0_len := hrec_len r0 hrec0
              unfold sessQueryMaxF8 at hr0_len
              exact ⟨fun _ h => (opt_none_ne_some h).elim, fun _ => hrsv_none, Nat.zero_le _, hidx60, by omega⟩
          · rw [hmo] at hOut
            injection hOut with hOut; injection hOut with hOut
            rcases Prod.mk.inj hOut with ⟨rfl, hOut2⟩
            rcases Prod.mk.inj hOut2 with ⟨rfl, rfl⟩
            exact ⟨fun _ h => (opt_none_ne_some h).elim, fun _ => hrsv_none, Nat.zero_le _, hidx60, hmo_len msg hmo⟩
      · dsimp only [fsHsExt, Expr.eval, Expr.v0, Env.get_cons_zero] at hext_some
        obtain ⟨hss_e, hrs_e, hsk_e, hlen_e⟩ := hh.2 ss_e rs_e hext_some
        refine allWFPathsQ_caseOpt
          (fun _ => allWFPathsQ_ret
            ⟨by ewf hh.mono (Nat.le_succ m),
             fun _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
          (fun ⟨rs', idxMsg⟩ hrec_some => ?_)
        dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps, fsClamp,
          Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, Ty.denote] at hrec_some
        rw [Option.map_eq_some_iff] at hrec_some
        obtain ⟨⟨rs_raw, rawIdx, m_raw⟩, hrec, hpair⟩ := hrec_some
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        rcases he_val : eE.eval ρ with ⟨cIdx, wsc⟩
        rw [he_val] at hrec hser_in
        dsimp only at hser_in
        obtain ⟨hrs'_last, hrs'_sk, hrs'_len, hm_len⟩ :=
          fsAtomicB_receive_ext_wfit C ℓ encT idOf B0
            (2 ^ 58 + m * (maxForwardJumps + 1)) hrs_e hsk_e hrec
        refine allWFPathsQ_ret ⟨?_, fun rsv' idx' pm' hOut => ?_⟩
        · refine ⟨hh.1, fun ss'' rs'' hex' => ?_⟩
          dsimp only [fsHsSetExt, fsHsMk, fsHsExt,
            Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hex'
          injection hex' with hex'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hex'
          have hmul1 : (m + 1) * (maxForwardJumps + 1) =
              m * (maxForwardJumps + 1) + (maxForwardJumps + 1) := Nat.succ_mul _ _
          have hmul2 : (m + 1) * maxForwardJumps = m * maxForwardJumps + maxForwardJumps :=
            Nat.succ_mul _ _
          exact ⟨by omega, by omega, fun kv hkv => by have := hrs'_sk kv hkv; omega, by omega⟩
        · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero, id, Ty.denote] at hOut hrsv_none ⊢
          injection hOut with hOut; injection hOut with hOut
          rcases Prod.mk.inj hOut with ⟨rfl, hOut2⟩
          rcases Prod.mk.inj hOut2 with ⟨rfl, rfl⟩
          have hidx60 : min rawIdx B0 < 2 ^ 60 := by
            have hle : min rawIdx B0 ≤ (q + 1) * 25001 := by
              unfold maxForwardJumps at hB0
              exact le_trans (Nat.min_le_right _ _) hB0
            have hq_lt : q + 1 < 2 ^ 32 := by omega
            have h25k : 25001 < 2 ^ 28 := by decide
            have hmul : (q + 1) * 25001 < 2 ^ 32 * 2 ^ 28 := Nat.mul_lt_mul'' hq_lt h25k
            omega
          unfold sessQueryMaxF8 at hser_in
          exact ⟨fun _ h => (opt_none_ne_some h).elim, fun _ => hrsv_none, Nat.zero_le _, hidx60, by omega⟩
    · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hrsv_some
      have hrs_reach : RSReach maxForwardJumps m rs := hrsv rs hrsv_some
      refine allWFPathsQ_caseOpt
        (fun _ => allWFPathsQ_ret
          ⟨by ewf hh.mono (Nat.le_succ m),
           fun _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
        (fun ⟨rs', idxMsg⟩ hrec_some => ?_)
      dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps, fsClamp,
        Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, Ty.denote] at hrec_some
      rw [Option.map_eq_some_iff] at hrec_some
      obtain ⟨⟨rs_raw, rawIdx, m_raw⟩, hrec, hpair⟩ := hrec_some
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rcases he_val : eE.eval ρ with ⟨cIdx, wsc⟩
      rw [he_val] at hrec hser_in
      dsimp only at hser_in
      obtain ⟨hraw, hrs', hsk_grow, hm_len⟩ :=
        fsAtomicB_receive_wfit C ℓ encT idOf B0 m hrs_reach hrec
      refine allWFPathsQ_ret
        ⟨by ewf hh.mono (Nat.le_succ m),
         fun rsv' idx' pm' hOut => ?_⟩
      dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero, id] at hOut hrsv_some ⊢
      injection hOut with hOut; injection hOut with hOut
      rcases Prod.mk.inj hOut with ⟨rfl, hOut2⟩
      rcases Prod.mk.inj hOut2 with ⟨rfl, rfl⟩
      rw [hrsv_some]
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

private theorem fsRevealC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (i : ℕ) {m : ℕ} (hm : m < q) {Γ'}
    (hE : Expr OO_gc Γ' (fig8FsHsTy ℓ Pt))
    (ctxE : Expr OO_gc Γ' (cGsTy (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs)))))
    (pE : Expr OO_gc Γ' .bool)
    (vpE : Expr OO_gc Γ' (fig8GenVpTy ℓ Pt (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs))))
    (ρ : Env Γ') (P : Party)
    (hh : FsHsWFit q i m (hE.eval ρ))
    (hvp : GenVpWFit id id (VpExtraFS i) m (vpE.eval ρ)) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 2
      (fun res => FsHsWFit q i (m + 1) res.2 ∧
        ∀ ps, res.1 = some ps →
          sharedWF_f8 Pt ℓ w n q (.inr P) (some (ckaPsDec ps)))
      (((hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0 :
        HooksC OO_gc (fig8FsHdrIfaceShallow ℓ Pt) (.base .γ) (.base .sig)
          (.opt (.base .ss)) (.opt (.base .rs)) (fig8FsHsTy ℓ Pt)).reveal
        hE ctxE pE vpE).eval ρ) := by
    obtain ⟨htc_vp, hvs_vp, hnone_vp, hvr_vp, hsk_vp, hex_vp⟩ := hvp
    dsimp only [hooksFSC, fsRevealC]
    rw [eval_bind_ret, eval_bind]
    refine allWFPathsQ_bind_11
      (P := fun p : Option (Option (RatchetSenderState (BitVec 256))) × (fig8FsHsTy ℓ Pt).denote =>
        FsHsWFit q i m p.2 ∧
        ∀ ssReal, p.1 = some ssReal →
          ∀ ss, ssReal = some ss → ss.lastIndex < 2 ^ 60) ?_
      fun ⟨ssOptOpt, h1⟩ ⟨hh1, hssReal⟩ => ?_
    · refine allWFPathsQ_caseOpt
        (fun _ => allWFPathsQ_ret (c := 1)
          ⟨by ewf hh,
           fun _ h _ hss => by injection h with h; subst h; exact (opt_none_ne_some hss).elim⟩)
        (fun ssv hssv_eq => ?_)
      dsimp only [vpVS, Expr.eval, Expr.v0, Env.get_cons_zero] at hssv_eq
      refine allWFPathsQ_caseOpt (fun hssv_none => ?_) (fun ss hssv_some => ?_)
      · refine allWFPathsQ_caseOpt (fun _ => ?_) (fun ⟨ss_e, rs_e⟩ hext_some => ?_)
        · rw [eval_bind]
          refine allWFPathsQ_bind_10 (fsQuery_eval_inr (sharedWF_fs Pt ℓ w n q) .cs _ _)
            fun csOpt ⟨y, hy, hy_eq⟩ => ?_
          subst hy_eq
          refine allWFPathsQ_caseOpt
            (fun _ => allWFPathsQ_ret (c := 0)
              ⟨by ewf hh,
               fun _ h => (opt_none_ne_some h).elim⟩)
            (fun ss hcs_some => ?_)
          dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hcs_some
          subst hcs_some
          have hss58 := sharedWF_fs_cs_some hy
          refine allWFPathsQ_ret (c := 0)
            ⟨by dsimp only [fsHsSetSCorr, fsHsMk, fsHsCache, fsHsExt,
                  Expr.eval, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]; exact hh,
             fun ssReal hReal ss' hss' => by
               dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hReal
               injection hReal with hReal; rw [← hReal] at hss'
               injection hss' with hss'; subst hss'; omega⟩
        · dsimp only [fsHsExt, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hext_some
          have hss_e := (hh.2 ss_e rs_e hext_some).1
          have hm_60 : 2 ^ 58 + m < 2 ^ 60 := by
            have : (2 ^ 32 : ℕ) < 2 ^ 58 := by decide
            have : (2 ^ 58 : ℕ) + 2 ^ 32 < 2 ^ 60 := by decide
            omega
          exact allWFPathsQ_ret (c := 1)
            ⟨by ewf hh,
             fun ssReal hReal ss' hss' => by
               dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hReal
               injection hReal with hReal; rw [← hReal] at hss'
               injection hss' with hss'; subst hss'; omega⟩
      · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hssv_some
        have hss_le := hvs_vp ssv hssv_eq ss hssv_some
        have hm_60 : m < 2 ^ 60 := by
          have : (2 ^ 32 : ℕ) < 2 ^ 60 := by decide
          omega
        exact allWFPathsQ_ret (c := 1)
          ⟨by ewf hh,
           fun ssReal hReal ss' hss' => by
             dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hReal
             injection hReal with hReal; rw [← hReal] at hss'
             injection hss' with hss'; subst hss'; omega⟩
    refine allWFPathsQ_caseOpt
      (fun _ => allWFPathsQ_ret (c := 1)
        ⟨by ewf hh1.mono (Nat.le_succ m),
         fun _ h => (opt_none_ne_some h).elim⟩)
      (fun ssReal hssReal_eq => ?_)
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hssReal_eq
    have hss_bound := hssReal ssReal hssReal_eq
    rw [eval_bind]
    refine allWFPathsQ_bind_10
      (P := fun p : Option (Option (RatchetReceiverState (BitVec 256) (BitVec 256))) × (fig8FsHsTy ℓ Pt).denote =>
        FsHsWFit q i (m + 1) p.2 ∧
        ∀ rsExt, p.1 = some rsExt →
          ∀ rs, rsExt = some rs →
            rs.lastIndex < 2 ^ 60 ∧
            (∀ kv ∈ rs.skippedKeys, kv.1 < 2 ^ 60) ∧
            rs.skippedKeys.length ≤ 260112 * (q + 2) + m * maxForwardJumps) ?_
      fun ⟨rsExtOpt, h2⟩ ⟨hh2, hrsExt⟩ => ?_
    · refine allWFPathsQ_caseOpt
        (fun _ => allWFPathsQ_ret (c := 1)
          ⟨by ewf hh1.mono (Nat.le_succ m),
           fun _ h _ hrs => by injection h with h; subst h; exact (opt_none_ne_some hrs).elim⟩)
        (fun rsv _ => ?_)
      refine allWFPathsQ_caseOpt (fun _ => ?_)
        (fun _ _ => allWFPathsQ_ret (c := 1)
          ⟨by ewf hh1.mono (Nat.le_succ m),
           fun _ h _ hrs => by injection h with h; subst h; exact (opt_none_ne_some hrs).elim⟩)
      refine allWFPathsQ_caseOpt (fun _ => ?_) (fun ⟨ss_e, rs_e⟩ hext_some => ?_)
      · refine allWFPathsQ_ite (fun hc => by simp [Expr.eval] at hc) (fun _ => ?_)
        rw [eval_bind]
        refine allWFPathsQ_bind_10 (fsQuery_eval_inr (sharedWF_fs Pt ℓ w n q) .cr _ _)
          fun crOpt ⟨y, hy, hy_eq⟩ => ?_
        subst hy_eq
        refine allWFPathsQ_caseOpt
          (fun _ => allWFPathsQ_ret (c := 0)
            ⟨by ewf hh1.mono (Nat.le_succ m),
             fun _ h => (opt_none_ne_some h).elim⟩)
          (fun ⟨ss_cr, rs_cr⟩ hcr_some => ?_)
        dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hcr_some
        subst hcr_some
        obtain ⟨hss58, hrs58, hsk58, hlen_cr⟩ := sharedWF_fs_cr_some hy
        refine allWFPathsQ_ret (c := 0) ⟨?_, fun rsExt hExt rs' hrs' => ?_⟩
        · refine ⟨hh1.1, fun ss' rs' hex' => ?_⟩
          dsimp only [fsHsSetExt, fsHsMk, fsHsExt,
            Expr.eval, Expr.v0, Expr.v5, Env.get_cons_zero, Env.get_cons_succ] at hex'
          injection hex' with hex'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hex'
          exact ⟨lt_of_lt_of_le hss58 (Nat.le_add_right _ _),
            lt_of_lt_of_le hrs58 (Nat.le_add_right _ _),
            fun kv hkv => lt_of_lt_of_le (hsk58 kv hkv) (Nat.le_add_right _ _),
            le_trans hlen_cr (Nat.le_add_right _ _)⟩
        · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hExt
          injection hExt with hExt; rw [← hExt] at hrs'
          injection hrs' with hrs'; subst hrs'
          have h58_60 : (2 ^ 58 : ℕ) < 2 ^ 60 := by decide
          exact ⟨lt_trans hrs58 h58_60, fun kv hkv => lt_trans (hsk58 kv hkv) h58_60,
            le_trans hlen_cr (Nat.le_add_right _ _)⟩
      · dsimp only [fsHsExt, Expr.eval, Expr.v3, Env.get_cons_zero, Env.get_cons_succ] at hext_some
        obtain ⟨_, hrs_e, hsk_e, hlen_e⟩ := hh1.2 ss_e rs_e hext_some
        have hm_60 : 2 ^ 58 + m * (maxForwardJumps + 1) < 2 ^ 60 := by
          have hle : m * (maxForwardJumps + 1) ≤ q * 25001 := by
            unfold maxForwardJumps; nlinarith
          have hq_lt : q < 2 ^ 32 := by omega
          have h25k : 25001 < 2 ^ 28 := by decide
          have hmul : q * 25001 < 2 ^ 32 * 2 ^ 28 := Nat.mul_lt_mul'' hq_lt h25k
          omega
        exact allWFPathsQ_ret (c := 1)
          ⟨by ewf hh1.mono (Nat.le_succ m),
           fun rsExt hExt rs' hrs' => by
             dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hExt
             injection hExt with hExt; rw [← hExt] at hrs'
             injection hrs' with hrs'; subst hrs'
             exact ⟨by omega, fun kv hkv => lt_trans (hsk_e kv hkv) hm_60, hlen_e⟩⟩
    refine allWFPathsQ_caseOpt
      (fun _ => allWFPathsQ_ret (c := 0)
        ⟨by ewf hh2,
         fun _ h => (opt_none_ne_some h).elim⟩)
      (fun rsExt hrsExt_eq => ?_)
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hrsExt_eq
    have hrs_bound := hrsExt rsExt hrsExt_eq
    dsimp only [fig8GenVpTy, vpTblTy, vpTy, Ty.denote] at htc_vp hvs_vp hnone_vp hvr_vp hsk_vp hex_vp rsExt hrs_bound
    rw [eval_bind]
    refine allWFPathsQ_bind_00
      (allWFPathsQ_noQuery_true (I' := fig8FsHdrIfaceShallow ℓ Pt) (fun _ => rfl)
        (sharedWF_fs Pt ℓ w n q) _ (by simp [rangeListC, Comp.queries]) _)
      fun rng _ => ?_
    refine allWFPathsQ_ret (c := 0)
      ⟨by ewf hh2,
       fun ps hps => ?_⟩
    dsimp only [realPartyE, vpMk, vpId, vpRoot, vpΓ, vpTcur, vpTcurNat, vpVR, unliftVRE, unliftEntryE,
      letE_eval, pair_eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      Env.get_cons_zero, Env.get_cons_succ] at hps
    injection hps with hps
    let f_unlift : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256)) :=
      fun idx =>
        match (vpE.eval ρ).2.2.2.1 idx with
        | none => none
        | some innerOpt =>
          match innerOpt with
          | none => rsExt
          | some rs => some rs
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
      | some innerOpt => cases innerOpt <;> rfl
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
      · rw [hf]
        dsimp only [f_unlift]
        rw [hnone_vp ep hep]
    · rw [hvR_eq] at hrs
      dsimp only [vR_out] at hrs
      rcases foldr_update_none_or_apply f_unlift (rng.take (q + 1)) ep with h0 | hf
      · rw [h0] at hrs; exact (opt_none_ne_some hrs).elim
      · rw [hf] at hrs
        dsimp only [f_unlift] at hrs
        rcases hvp_ep : (vpE.eval ρ).2.2.2.1 ep with _ | (_ | rs_loc) <;>
          rw [hvp_ep] at hrs
        · exact (opt_none_ne_some hrs).elim
        · obtain ⟨hlast, hsk, _⟩ := hrs_bound rs hrs
          exact ⟨hlast, hsk⟩
        · rcases Option.some.inj hrs.symm with rfl
          obtain ⟨hlast, hsk⟩ := hvr_vp ep (some rs) hvp_ep rs rfl
          have hm_reach60' : m * (maxForwardJumps + 1) < 2 ^ 60 :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ m)) hm_reach60
          exact ⟨lt_of_le_of_lt hlast hm_reach60',
            fun kv hkv => lt_of_le_of_lt (le_trans (hsk kv hkv) hlast) hm_reach60'⟩
    · rw [hvR_eq, htcur_eq]
      have hle_f :
          vrSkippedSum (vpE.eval ρ).2.2.2.2.2.2 vR_out ≤
          vrSkippedSum (vpE.eval ρ).2.2.2.2.2.2 f_unlift := by
        unfold vrSkippedSum
        refine sum_map_le_sum_map _ fun ep _ => ?_
        dsimp only [vR_out]
        rcases foldr_update_none_or_apply f_unlift (rng.take (q + 1)) ep with h0 | hf
        · rw [h0]; exact Nat.zero_le _
        · rw [hf]
      have hf_split :
          vrSkippedSum (vpE.eval ρ).2.2.2.2.2.2 f_unlift ≤
          vrSkippedSum (vpE.eval ρ).2.2.2.2.2.2 (fun ep => ((vpE.eval ρ).2.2.2.1 ep).bind id) +
            vrSkippedSum 0 (fun _ => rsExt) := by
        refine vrSkippedSum_le_of_eq_except _ i f_unlift _ rsExt ?_ ?_
        · dsimp only [f_unlift]
          rcases (vpE.eval ρ).2.2.2.1 i with _ | (_ | _)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        · intro ep hne
          dsimp only [f_unlift]
          rcases hvp : (vpE.eval ρ).2.2.2.1 ep with _ | (_ | _)
          · rfl
          · exact (hex_vp ep hne hvp).elim
          · rfl
      have hext_len :
          vrSkippedSum 0 (fun _ => rsExt) ≤
            260112 * (q + 2) + m * maxForwardJumps := by
        unfold vrSkippedSum
        have hr1 : List.range (0 + 1) = [0] := rfl
        rw [hr1, List.map_singleton, List.sum_singleton]
        rcases hrs_opt : rsExt with _ | rs
        · exact Nat.zero_le _
        · exact (hrs_bound rs hrs_opt).2.2
      have hm_sk : m * maxForwardJumps ≤ q * 25000 := by
        unfold maxForwardJumps; nlinarith
      have hvp_sk : vrSkippedSum (vpE.eval ρ).2.2.2.2.2.2
          (fun ep => ((vpE.eval ρ).2.2.2.1 ep).bind id) ≤ q * 25000 := by
        unfold maxForwardJumps at hsk_vp; nlinarith
      have hsum_le :
          vrSkippedSum (vpE.eval ρ).2.2.2.2.2.2 (fun ep => ((vpE.eval ρ).2.2.2.1 ep).bind id) +
            vrSkippedSum 0 (fun _ => rsExt) ≤ 350000 * (q + 2) := by
        omega
      exact le_trans hle_f (le_trans hf_split hsum_le)

theorem hooksFSC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hB0 : B0 ≤ (q + 1) * (maxForwardJumps + 1))
    (i : ℕ) :
    GenHooksCWFit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
      (lam := lam) (B0 := B0)
      (I' := fig8FsHdrIfaceShallow ℓ Pt)
      true (sharedWF_fs Pt ℓ w n q) w n q
      id id (VpExtraFS i) (FsHsWFit q i)
      (hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0) where
  hs_mono hm _ hh := hh.mono hm
  vpExtra_setVS hex ep hne := hex ep hne
  vpExtra_setVR_same {vp t0 rsv rsv'} hex hv hloc ep hne := by
    dsimp only [VpExtraFS]
    by_cases he : ep = t0
    · subst he
      rw [Function.update_self]
      intro hbad
      injection hbad with hbad
      have hrsv : rsv = none := hloc hbad
      subst hrsv
      exact hex ep hne hv
    · rw [Function.update_of_ne he]
      exact hex ep hne
  startSend_wf {m Γ'} := fsStartSendC_genWFit (ℓ := ℓ) (w := w) (n := n) (q := q) (m := m) (Γ' := Γ')
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) i
  startRecv_wf {m Γ'} := fsStartRecvC_genWFit (ℓ := ℓ) (w := w) (n := n) (q := q) (m := m) (Γ' := Γ')
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) i
  fsSend_wf {m} hm {Γ'} := fsFsSendC_genWFit (ℓ := ℓ) (w := w) (n := n) (q := q) (m := m) (Γ' := Γ')
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) hPtFixed hq32 i hm
  fsRecv_wf {m} hm {Γ'} hE ctxE pE tE rsvE hdrE eE recE ρ hh hrsv hhdr60 he60 hser hrec := by
    refine AllWFPathsQ.mono ?_ le_rfl
      (fsFsRecvC_genWFit (ℓ := ℓ) (w := w) (n := n) (q := q) (m := m) (Γ' := Γ')
        (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (lam := lam) (B0 := B0) hq32 hB0 i hm
        hE ctxE pE tE rsvE hdrE eE recE ρ hh hrsv hhdr60 he60 hser hrec)
    rintro ⟨out, h'⟩ ⟨hh', hout⟩
    refine ⟨hh', fun rsv' msgIdx pm hsome => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hout rsv' msgIdx pm hsome
    refine ⟨h1, h2, ?_, h4, h5⟩
    rcases hr1 : rsv' with _ | _ <;> rcases hr2 : rsvE.eval ρ with _ | _ <;>
      simp only [hr1, hr2, id] at h3 ⊢ <;> exact h3
  commit_wf _ _ _ _ _ _ hh hnew :=
    allWFPathsQ_ret ⟨hh, fun _ h => by injection h with h; exact h ▸ hnew⟩
  reveal_wf {m} hm {Γ'} := fsRevealC_genWFit (ℓ := ℓ) (w := w) (n := n) (qep := qep) (q := q) (m := m) (Γ' := Γ')
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) hPtFixed hWin hℓ hq32 hW i hm

private theorem vrSkippedSum_zero_id
    {v : Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (h0 : ∀ rs, v = some rs → rs.skippedKeys.length = 0) :
    vrSkippedSum 0 (fun ep => (if ep = 0 then some v else none).bind id) = 0 := by
  unfold vrSkippedSum
  have hr1 : List.range (0 + 1) = [0] := rfl
  rw [hr1, List.map_singleton, List.sum_singleton]
  simp only [↓reduceIte, Option.bind, id]
  cases v with
  | none => rfl
  | some rs => exact h0 rs rfl

theorem initFSEStateC_wfit [BitCodec Pt] [SampleableType Pt]
    {w : ℕ} (n q i : ℕ) {Γ'} (bE : Expr OO_gc Γ' .bool) (ρ : Env Γ') :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 0
      (fun es => FsHsWFit q i 0 es.2.1 ∧
        GenGsWFit (id : Option (RatchetSenderState (BitVec 256)) → _)
          (id : Option (RatchetReceiverState (BitVec 256) (BitVec 256)) → _)
          (VpExtraFS i) n q q es.1)
      ((initFSEStateC (q + 1) ⟨false, none, i⟩ 0 bE :
        Comp OO_gc (fig8FsHdrIfaceShallow ℓ Pt) Γ' _).eval ρ) := by
  unfold initFSEStateC
  rw [eval_bind_ret, eval_bind]
  refine allWFPathsQ_bind_00
    (allWFPathsQ_sample_true (fun _ => rfl) (sharedWF_fs Pt ℓ w n q) _ _ _)
    fun kr _ => ?_
  rw [eval_bind]
  refine allWFPathsQ_bind_00
    (allWFPathsQ_sample_true (fun _ => rfl) (sharedWF_fs Pt ℓ w n q) _ _ _)
    fun kc _ => ?_
  rw [eval_bind]
  refine allWFPathsQ_bind_00 (rootFSC_priv_wf (sharedWF_fs Pt ℓ w n q) (q + 1) i _ _ _ _ _)
    fun ⟨⟨σ, kVal, sid⟩, h1⟩ ⟨hca1, hext1, hsid_i⟩ => ?_
  dsimp only [fsHsEmptyE, fsHsMk, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hca1 hext1 hsid_i
  have hextP := extOfE_preserves_cache_ext (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) (B0 := B0) (q + 1) 0
    (.snd .v0) (.snd (.snd (.fst .v0)))
    (.cons ((σ, kVal, sid), h1) (.cons kc (.cons kr (.cons (bE.eval ρ) ρ))))
  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hextP
  refine allWFPathsQ_ret ⟨?_, ?_⟩
  · refine ⟨fun ep entry hentry _ => ?_, fun ss_e rs_e hex => ?_⟩
    · dsimp only [esMk, Expr.eval, Expr.v0, Env.get_cons_zero] at hentry
      erw [hextP.1] at hentry; rw [hca1] at hentry
      exact (opt_none_ne_some hentry).elim
    · dsimp only [esMk, Expr.eval, Expr.v0, Env.get_cons_zero] at hex
      erw [hextP.2.1] at hex; rw [hext1] at hex
      exact (opt_none_ne_some hex).elim
  · dsimp only [GenGsWFit, GenVpWFit, VpExtraFS, esMk, cGsInitE, cGsMk, mkPartiesE, vpMk,
      ite_eval, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
      Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, Ty.denote]
    rw [Nat.sub_self]
    refine ⟨⟨le_rfl, fun _ h => (opt_none_ne_some h).elim, ?_, ?_, ?_, ?_⟩,
      ⟨le_rfl, ?_, fun _ _ => rfl, fun _ _ h => (opt_none_ne_some h).elim, ?_,
       fun _ _ h => opt_none_ne_some h⟩,
      le_rfl, le_rfl, le_rfl, le_rfl, fun _ hr => by cases hr⟩
    · intro ep hep
      have hne : ep ≠ 0 := by omega
      simp [hne]
    · intro ep rsv hrsv rs hrs
      by_cases he0 : ep = 0
      · simp only [he0, ↓reduceIte, Option.some.injEq] at hrsv
        subst hrsv
        dsimp only [id] at hrs
        obtain ⟨_, rfl⟩ := ite_none_some_eq_some hrs
        exact fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 kVal
      · simp only [he0, ↓reduceIte] at hrsv
        exact (opt_none_ne_some hrsv).elim
    · refine le_of_eq_of_le (vrSkippedSum_zero_id fun rs hrs => ?_) (Nat.zero_le _)
      obtain ⟨_, rfl⟩ := ite_none_some_eq_some hrs
      exact fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 kVal
    · intro ep hne
      by_cases he0 : ep = 0
      · subst he0
        simp only [↓reduceIte]
        intro hbad
        injection hbad with hbad
        have hcond := ite_none_some_eq_none hbad
        obtain ⟨ik, hik⟩ := hextP.2.2 hcond
        exact hne (hsid_i ik hik)
      · simp only [he0, ↓reduceIte]
        exact opt_none_ne_some
    · intro ssv hssv ss hss
      injection hssv with hssv; subst hssv
      dsimp only [id] at hss
      obtain ⟨_, rfl⟩ := ite_none_some_eq_some hss
      rw [fsAtomicB_initSender_lastIndex]
    · simp [vrSkippedSum]

end GenEngineSteps

attribute [local irreducible]
  initFSEStateC fsStartSendC fsStartRecvC fsFsSendC fsFsRecvC fsRevealC

private theorem modeCfgEC_msg_choice {Pt : Type} [DecidableEq Pt] {ℓ B0 : ℕ}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ₁ : List (Ty (fig8CkaSig ℓ Pt))} {mo : Mode}
    (eE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ .nat)
    (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ .bool)
    (xE yE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ (.base .msg))
    (ρ₁ : Env Γ₁) :
    ((modeCfgEC _ mo).challMsgE eE bE xE yE).eval ρ₁ = xE.eval ρ₁ ∨
      ((modeCfgEC _ mo).challMsgE eE bE xE yE).eval ρ₁ = yE.eval ρ₁ := by
  dsimp only [modeCfgEC]; rw [ite_eval]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

section ExportedDslRedWFit
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ}
  (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
  (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (lam : Pt) (qep_c : ℕ)
include hPtFixed hWin hℓ hq32 hW

private theorem redFSPriv_dslRedWFit_gen (i : ℕ) (isCoin : Bool) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      (if isCoin then (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redFSPrivCoin i
       else (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redFSPriv i) := by
  cases isCoin <;> (
    dsimp only [fig8RedsInst]
    refine dslRedWFit_compileFsAtomic hℓ C Dh encPt encT idOf lam _
      (fun k es => FsHsWFit (ℓ := ℓ) (Pt := Pt) q i (q - k) es.2.1 ∧
        GenGsWFit (id : Option (RatchetSenderState (BitVec 256)) → _)
          (id : Option (RatchetReceiverState (BitVec 256) (BitVec 256)) → _)
          (VpExtraFS i) n q k es.1) ?_ ?_
    · dsimp only [redFSPrivUniProg, redFSPrivUniCoinProg]; rw [eval_bind]
      refine ((initFSEStateC_wfit (ℓ := ℓ) (w := w) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1)) n q i _ _).to_allWFPaths).bind
        fun _ ⟨hh, hes⟩ => allWFPaths_ret (by dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero]; rw [Nat.sub_self]; exact ⟨hh, hes⟩)
    · intro k hk t hqIn es ⟨hh, hInv⟩
      dsimp only [CostedReduction.impl, redFSPrivUniProg, redFSPrivUniCoinProg, implUniEC]
      exact (allWFPathsQ_handlerImpl_inr _ _ (gen_implEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW
        (hooksFSC_genWFit (qep := qep) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1))
          hPtFixed hWin hℓ hq32 hW le_rfl i)
        (q + 1) 3 qep_c _ modeCfgEC_msg_choice _ hk hqIn hh hInv).toQ).to_allWFPaths)

theorem fig8RedsInst_redFSPriv_dslRedWFit (i : ℕ) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redFSPriv i) :=
  redFSPriv_dslRedWFit_gen hPtFixed hWin hℓ hq32 hW Dh encPt C codec encT idOf lam qep_c i false

theorem fig8RedsInst_redFSPrivCoin_dslRedWFit (i : ℕ) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redFSPrivCoin i) :=
  redFSPriv_dslRedWFit_gen hPtFixed hWin hℓ hq32 hW Dh encPt C codec encT idOf lam qep_c i true

theorem fig8RedsInst_redCKAPriv_dslRedWFit (tL : Option ℕ) (i : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redCKAPriv tL i) := by
  dsimp only [fig8RedsInst]
  refine dslRedWFit_compileCkaAtomic hℓ C Dh encPt encT idOf lam _
    (fun k es => GenGsWFit some some (fun _ => True) n q k es.1) ?_ ?_
  · dsimp only [redCKAPrivProg]; rw [eval_bind]
    refine (AllWFPaths.true_trivial _).bind fun _ _ => ?_; rw [eval_bind]
    exact (initCKAEStateC_wfit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1)) n q ⟨false, tL, i⟩ _ _).bind
      fun _ hes => allWFPaths_ret (by ewf hes)
  · intro k hk t hqIn es hInv; dsimp only [CostedReduction.impl, redCKAPrivProg]
    exact allWFPaths_handlerImpl_inr _ _ ((gen_implEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW
      ((hooksCKAC_localWFit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1)) 1 ⟨false, tL, i⟩).toGenHooksCWFit
        (w := w) (n := n) (qep := qep) (q := q) hPtFixed hWin hℓ hq32 hW)
      (q + 1) 3 qep_c _ modeCfgEC_msg_choice _ hk hqIn trivial hInv).mono fun _ ⟨h1, _, h2⟩ => ⟨h1, h2⟩)

theorem fig8RedsInst_redCKAPrivU_dslRedWFit (tL : Option ℕ) (i : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redCKAPrivU tL i) := by
  dsimp only [fig8RedsInst]
  refine dslRedWFit_compileCkaAtomic hℓ C Dh encPt encT idOf lam _
    (fun k es => GenGsWFit some some (fun _ => True) n q k es.1) ?_ ?_
  · dsimp only [redCKAPrivUProg]; rw [eval_bind]
    refine (AllWFPaths.true_trivial _).bind fun _ _ => ?_; rw [eval_bind]
    exact (initCKAEStateC_wfit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1)) n q ⟨false, tL, i⟩ _ _).bind
      fun _ hes => allWFPaths_ret (by ewf hes)
  · intro k hk t hqIn es hInv; dsimp only [CostedReduction.impl, redCKAPrivUProg]
    exact allWFPaths_handlerImpl_inr _ _ ((gen_implEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW
      ((hooksCKAUC_localWFit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1)) 1 ⟨false, tL, i⟩).toGenHooksCWFit
        (w := w) (n := n) (qep := qep) (q := q) hPtFixed hWin hℓ hq32 hW)
      (q + 1) 3 qep_c _ modeCfgEC_msg_choice _ hk hqIn trivial hInv).mono fun _ ⟨h1, _, h2⟩ => ⟨h1, h2⟩)

theorem fig8RedsInst_redPRNGPriv_dslRedWFit (tL : Option ℕ) (i : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redPRNGPriv tL i) := by
  dsimp only [fig8RedsInst]
  refine dslRedWFit_compilePrngAtomic hℓ C Dh encPt encT idOf lam _
    (fun k es => GenGsWFit some some (fun _ => True) n q k es.1) ?_ ?_
  · dsimp only [redPRNGPrivProg]; rw [eval_bind]
    refine (AllWFPaths.true_trivial _).bind fun _ _ => ?_; rw [eval_bind]
    exact (initPRNGEStateC_wfit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1)) n q ⟨false, tL, i⟩ _ _).bind
      fun _ hes => allWFPaths_ret (by ewf hes)
  · intro k hk t hqIn es hInv; dsimp only [CostedReduction.impl, redPRNGPrivProg]
    exact allWFPaths_handlerImpl_inr _ _ ((gen_implEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW
      ((hooksPRNGC_localWFit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1)) ⟨false, tL, i⟩).toGenHooksCWFit
        (w := w) (n := n) (qep := qep) (q := q) hPtFixed hWin hℓ hq32 hW)
      (q + 1) 3 qep_c _ modeCfgEC_msg_choice _ hk hqIn trivial hInv).mono fun _ ⟨h1, _, h2⟩ => ⟨h1, h2⟩)
theorem fig8RedsInst_redCKAAuth_dslRedWFit (tL : Option ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redCKAAuth tL) := by
  dsimp only [fig8RedsInst]
  refine dslRedWFit_compileCkaAtomic hℓ C Dh encPt encT idOf lam _
    (fun k st => GenGsWFit some some (fun _ => True) n q k st.1.1) ?_ ?_
  · dsimp only [redCKAAuthBucketProg]
    rw [eval_bind]
    refine (initCKAEStateC_wfit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1)) n q ⟨true, tL, 0⟩ _ _).bind
      fun es hes => allWFPaths_ret (by ewf hes)
  · intro k hk t hqIn ⟨es0, winEp0⟩ hInv
    have hInv0 := GenGsWFit.mono (Nat.le_succ k) hInv
    have hHk := (hooksCKABucketC_localWFit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1)) 1 tL).toGenHooksCWFit
      (w := w) (n := n) (qep := qep) (q := q) hPtFixed hWin hℓ hq32 hW
    dsimp only [CostedReduction.impl]
    refine allWFPaths_handlerImpl_inr _ _ ?_
    dsimp only [redCKAAuthBucketProg]
    rw [eval_bind_ret]
    dsimp only [pair_eval, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
    rcases t with (((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
    · dsimp only [ckaSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      rw [eval_bind_ret]
      apply AllWFPathsG.toPlain
      refine gen_bucketAuth_tr_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk qep_c hk
        (stT := ckaBucketEsTy) Prod.fst ?_ ?_ ?_ ?_ ?_ ?_
      · exact hInv
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact fun _ => ⟨_, _, _, _, rfl⟩
      · exact fun _ _ => ⟨rfl, rfl⟩
      · refine fun _ _ _ _ => ⟨rfl, fun h1 h2 h3 h4 h5 h6 => ?_⟩
        refine gen_bucketAuth_tr_record_wfit hqIn hInv h1 h2 h3 h4 h5 h6 ?_ ?_ ?_ ?_ <;> rfl
    · dsimp only [ckaSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      exact allWFPaths_ret ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
    · dsimp only [ckaSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      rw [eval_bind]
      apply AllWFPaths.bind
      · apply AllWFPathsG.toPlain
        refine gen_deliverEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk (q + 1)
          (bucketAuthCfgEC 1 tL) hk hqIn _ _ _ ?_ trivial ?_
        · rfl
        · exact hInv
      · rintro ⟨_, _⟩ ⟨hout, _, hes'⟩; exact allWFPaths_ret ⟨hout, hes'⟩
    · dsimp only [ckaSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      rw [eval_bind]
      apply AllWFPaths.bind
      · apply AllWFPathsG.toPlain
        refine gen_injectEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk (q + 1) 3 qep_c
          (bucketAuthCfgEC 1 tL) hk hqIn _ _ _ ?_ trivial ?_
        · rfl
        · exact hInv
      · rintro ⟨_, _⟩ ⟨hout, _, hes'⟩; exact allWFPaths_ret ⟨hout, hes'⟩
    · dsimp only [ckaSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      apply AllWFPathsG.toPlain
      refine gen_bucketAuth_cr_wfit hHk hk P (stT := ckaBucketEsTy) Prod.fst ?_ ?_ ?_ ?_ ?_
      · exact hInv
      · exact ⟨rfl, rfl⟩
      · rfl
      · exact fun _ => ⟨rfl, rfl⟩
      · exact fun _ _ => ⟨rfl, _, _, rfl, rfl⟩

/-- Semantic `DslRedWFit` for `(fig8RedsInst ...).redPRNGAuth tL t` at `fig8QIn Pt ℓ w n`. -/
theorem fig8RedsInst_redPRNGAuth_dslRedWFit (tL : Option ℕ) (t_hyb : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redPRNGAuth tL t_hyb) := by
  dsimp only [fig8RedsInst]
  refine dslRedWFit_compilePrngAtomic hℓ C Dh encPt encT idOf lam _
    (fun k st => GenGsWFit some some (fun _ => True) n q k st.1.1.1) ?_ ?_
  · dsimp only [redPRNGAuthBucketHybridProg]
    rw [eval_bind]
    refine (AllWFPaths.true_trivial _).bind fun fm _ => ?_
    rw [eval_bind]
    refine (initPRNGBucketAuthEStateC_wfit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1))
      n q (q + 1) tL t_hyb _ _).bind fun es hes =>
      allWFPaths_ret (by ewf hes)
  · intro k hk t hqIn ⟨⟨es0, winEp0⟩, fm⟩ hInv
    have hInv0 := GenGsWFit.mono (Nat.le_succ k) hInv
    dsimp only [CostedReduction.impl]
    refine allWFPaths_handlerImpl_inr _ _ ?_
    dsimp only [redPRNGAuthBucketHybridProg]
    rw [eval_bind_ret]
    dsimp only [pair_eval, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
    cases fm
    · have hHk := (hooksPRNGBucketAuthMainC_localWFit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1))
        (q + 1) 1 qep_c tL t_hyb).toGenHooksCWFit
        (w := w) (n := n) (qep := qep) (q := q) hPtFixed hWin hℓ hq32 hW
      refine allWFPaths_ite (fun h => Bool.noConfusion h) (fun _ => ?_)
      rcases t with (((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
      · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        rw [eval_bind_ret]
        apply AllWFPathsG.toPlain
        refine gen_bucketAuth_tr_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk qep_c hk
          (stT := prngBucketAuthStage2RedEsTy) (fun s => s.1.1) ?_ ?_ ?_ ?_ ?_ ?_
        · exact hInv
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact fun _ => ⟨_, _, _, _, rfl⟩
        · exact fun _ _ => ⟨rfl, rfl⟩
        · refine fun _ _ _ _ => ⟨rfl, fun h1 h2 h3 h4 h5 h6 => ?_⟩
          refine gen_bucketAuth_tr_record_wfit hqIn hInv h1 h2 h3 h4 h5 h6 ?_ ?_ ?_ ?_ <;> rfl
      · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        exact allWFPaths_ret ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
      · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        rw [eval_bind]
        apply AllWFPaths.bind
        · apply AllWFPathsG.toPlain
          refine gen_deliverEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk (q + 1)
            (bucketAuthCfgEC 1 tL) hk hqIn _ _ _ ?_ trivial ?_
          · rfl
          · exact hInv
        · rintro ⟨_, _⟩ ⟨hout, _, hes'⟩; exact allWFPaths_ret ⟨hout, hes'⟩
      · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        rw [eval_bind]
        apply AllWFPaths.bind
        · apply AllWFPathsG.toPlain
          refine gen_injectEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk (q + 1) 3 qep_c
            (bucketAuthCfgEC 1 tL) hk hqIn _ _ _ ?_ trivial ?_
          · rfl
          · exact hInv
        · rintro ⟨_, _⟩ ⟨hout, _, hes'⟩; exact allWFPaths_ret ⟨hout, hes'⟩
      · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        apply AllWFPathsG.toPlain
        refine gen_bucketAuth_cr_wfit hHk hk P (stT := prngBucketAuthStage2RedEsTy) (fun s => s.1.1) ?_ ?_ ?_ ?_ ?_
        · exact hInv
        · exact ⟨rfl, rfl⟩
        · rfl
        · exact fun _ => ⟨rfl, rfl⟩
        · exact fun _ _ => ⟨rfl, _, _, rfl, rfl⟩
    · have hHk := (hooksPRNGBucketAuthForgedHdrC_localWFit (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (idOf := idOf) (lam := lam) (B0 := (q + 1) * (maxForwardJumps + 1))
        (q + 1) 1 qep_c tL t_hyb).toGenHooksCWFit
        (w := w) (n := n) (qep := qep) (q := q) hPtFixed hWin hℓ hq32 hW
      refine allWFPaths_ite (fun _ => ?_) (fun h => Bool.noConfusion h)
      rcases t with (((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
      · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        rw [eval_bind_ret]
        apply AllWFPathsG.toPlain
        refine gen_bucketAuth_tr_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk qep_c hk
          (stT := prngBucketAuthStage2RedEsTy) (fun s => s.1.1) ?_ ?_ ?_ ?_ ?_ ?_
        · exact hInv
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact fun _ => ⟨_, _, _, _, rfl⟩
        · exact fun _ _ => ⟨rfl, rfl⟩
        · refine fun _ _ _ _ => ⟨rfl, fun h1 h2 h3 h4 h5 h6 => ?_⟩
          refine gen_bucketAuth_tr_record_wfit hqIn hInv h1 h2 h3 h4 h5 h6 ?_ ?_ ?_ ?_ <;> rfl
      · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        exact allWFPaths_ret ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
      · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        rw [eval_bind]
        apply AllWFPaths.bind
        · apply AllWFPathsG.toPlain
          refine gen_deliverEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk (q + 1)
            (bucketAuthCfgEC 1 tL) hk hqIn _ _ _ ?_ trivial ?_
          · rfl
          · exact hInv
        · rintro ⟨_, _⟩ ⟨hout, _, hes'⟩; exact allWFPaths_ret ⟨hout, hes'⟩
      · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        rw [eval_bind]
        apply AllWFPaths.bind
        · apply AllWFPathsG.toPlain
          refine gen_injectEC_wfit (qep := qep) hPtFixed hWin hℓ hq32 hW hHk (q + 1) 3 qep_c
            (bucketAuthCfgEC 1 tL) hk hqIn _ _ _ ?_ trivial ?_
          · rfl
          · exact hInv
        · rintro ⟨_, _⟩ ⟨hout, _, hes'⟩; exact allWFPaths_ret ⟨hout, hes'⟩
      · dsimp only [prngSMCodec, eval_caseSum_gb, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        apply AllWFPathsG.toPlain
        refine gen_bucketAuth_cr_wfit hHk hk P (stT := prngBucketAuthStage2RedEsTy) (fun s => s.1.1) ?_ ?_ ?_ ?_ ?_
        · exact hInv
        · exact ⟨rfl, rfl⟩
        · rfl
        · exact fun _ => ⟨rfl, rfl⟩
        · exact fun _ _ => ⟨rfl, _, _, rfl, rfl⟩

end ExportedDslRedWFit

end GroupCFS

end Computational.Proofs.WordRAM.Session.Fig8WFitPrivFS
