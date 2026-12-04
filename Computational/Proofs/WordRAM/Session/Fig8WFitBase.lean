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
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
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

namespace Computational.Proofs.WordRAM.Session.Fig8WFitBase

/-! ## 1. Fixed `Fig8G` Input Query Guard `fig8QIn`, Width Headroom, and `sharedWF_f8` Helpers -/

/-- Fixed per-query input predicate extracted from `(sessionClassesAbs Pt ℓ w n q).f8`:
encoded bit-length `≤ sessQueryMaxF8 ℓ n`, equal public parts on `.ch`, and `.nat` leaves
fitting in both `w` and `60` bits. -/
@[expose] def fig8QIn (Pt : Type) [BitCodec Pt] [Zero Pt] (ℓ w n : ℕ)
    (t : (Fig8G Pt ℓ).Domain) : Prop :=
  (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n ∧
    fig8EqualPubChall t ∧
    natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
    natFieldsFit 60 (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t

theorem allGameQueriesFit_eq_allGameQueries {ι α : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] (B : ℕ) (oa : OracleComp (unifSpec + G) α) :
    AllGameQueriesFit B oa = AllGameQueries (fun t : G.Domain => (BitCodec.encode t).length ≤ B) oa :=
  rfl

/-- Every `Fig8Adv` in `(sessionClassesAbs Pt ℓ w n q).f8` satisfies `AllGameQueries (fig8QIn Pt ℓ w n)`. -/
theorem sessionClassesAbs_f8_allGameQueries {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n q : ℕ} :
    ∀ Z : Fig8Adv Pt ℓ, (sessionClassesAbs Pt ℓ w n q).f8 Z →
      AllGameQueries (fig8QIn Pt ℓ w n) Z := by
  intro Z ⟨⟨_, hNatW⟩, hFit0, hEqPub, hNat60⟩
  have hFit := fig8QueryFit_imp_allGameQueriesFit hFit0
  rw [allGameQueriesFit_eq_allGameQueries] at hFit
  exact allGameQueries_and hFit (allGameQueries_and hEqPub (allGameQueries_and hNatW hNat60))

/-- Every `Fig8Adv` in `(sessionClassesAbs Pt ℓ w n q).f8` makes at most `q` game queries. -/
theorem sessionClassesAbs_f8_isQueryBoundP {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n q : ℕ} :
    ∀ Z : Fig8Adv Pt ℓ, (sessionClassesAbs Pt ℓ w n q).f8 Z →
      IsQueryBoundP Z (fun qy => qy.isRight = true) q := by
  intro Z ⟨⟨hq, _⟩, _⟩
  exact hq.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢

section WidthAndCodecBounds

/-- `2 ^ 60 < 2 ^ w` under `RAMWordWindow w` (`64 ≤ w ≤ 192`). -/
theorem two_pow_60_lt_of_ramWordWindow {w : ℕ} (hWin : RAMWordWindow w) :
    2 ^ 60 < 2 ^ w :=
  Nat.pow_lt_pow_right (by decide) (by have := hWin.1; omega)

/-- Under `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, `.cr`'s cap `2 ^ 28 * (q + 2) < 2 ^ w`. -/
theorem fig8AnsCap_cr_lt_two_pow {ℓ w n qep q : ℕ}
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    2 ^ 28 * (q + 2) < 2 ^ w := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have h1 : 2 ^ 28 * (q + 2) ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN maxForwardJumps
    have hsq : 3 * (q + 2) ≤ (q + 3) ^ 2 := by nlinarith
    nlinarith
  have h2 : ratchetCostBudgetN (q + 2) (qep + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax MainSecurity.ramTime MainSecurity.ramTimeK
    omega
  omega

/-- Under `RAMWordWindow w`, `ℓ < 10 ^ 6`, and `RAMWidthOK`, every `fig8AnsCap ℓ q n g` fits strictly
below `2 ^ w`. -/
theorem fig8AnsCap_lt_two_pow {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g : SMTag) :
    fig8AnsCap ℓ q n g < 2 ^ w := by
  cases g with
  | cr =>
      dsimp only [fig8AnsCap]
      exact fig8AnsCap_cr_lt_two_pow hW
  | tr | ch =>
      have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
      have hw64 : 64 ≤ w := hWin.1
      have hle : 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤
          1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
        unfold sessQueryMaxSlot
        have hw1 : 1 ≤ 1024 * w := by omega
        nlinarith
      dsimp only [fig8AnsCap]
      exact lt_of_le_of_lt hle hSlot
  | dl | ij =>
      have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
      have hw64 : 64 ≤ w := hWin.1
      have hle : 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤
          1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
        unfold sessQueryMaxSlot
        have hw1 : 1 ≤ 1024 * w := by omega
        nlinarith
      dsimp only [fig8AnsCap]
      exact lt_of_le_of_lt hle hSlot

theorem natToBits_length_le : ∀ (k m : ℕ), m < 2 ^ k → (natToBits m).length ≤ k
  | 0, 0, _ => by simp [natToBits]
  | 0, _ + 1, h => by omega
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, h => by
      unfold natToBits
      simp only [List.length_cons]
      exact Nat.succ_le_succ (natToBits_length_le k ((m + 1) / 2)
        (by rw [Nat.pow_succ] at h; omega))

/-- Any `x < 2 ^ 60` encodes in `≤ 124` bits via `BitCodec.encode : ℕ → List Bool`. -/
theorem encode_nat_len_le_124_of_lt_two_pow_60 {x : ℕ} (hx : x < 2 ^ 60) :
    (BitCodec.encode x).length ≤ 124 := by
  rw [encode_nat_length_eq]
  have := natToBits_length_le 60 x hx
  omega


/-- Byte conservation for `lPubOf protoSignalCodec`: any parsed `LibsignalMsgPublicPart` has
`pub.pqmsg.length + (pub.addrs.getD []).length ≤ ct.1.1.length`, so its `BitCodec` encoding is at
most `9 * ct.1.1.length + 291` bits. -/
theorem lPubOf_protoSignalCodec_encode_le {ct : LibsignalCiphertextWithSalt32}
    {pub : LibsignalMsgPublicPart} (h : lPubOf protoSignalCodec ct = some pub) :
    (BitCodec.encode pub).length ≤ 9 * ct.1.1.length + 291 := by
  unfold lPubOf signalWireCodec at h
  dsimp only at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨hdr, body⟩, hparse, rfl⟩ := h
  rcases htf : SignalMessage.tryFrom protoSignalCodec (ct.1.1 ++ List.replicate macLength 0) with
      _ | sm <;> rw [htf] at hparse
  · simp at hparse
  · simp only [Option.some.injEq, Prod.mk.injEq] at hparse
    obtain ⟨rfl, rfl⟩ := hparse
    unfold SignalMessage.tryFrom at htf
    simp only [bind, Except.bind] at htf
    split_ifs at htf
    rcases hdec : protoSignalCodec.decode
        (((ct.1.1 ++ List.replicate macLength 0).take
          ((ct.1.1 ++ List.replicate macLength 0).length - macLength)).drop 1) with
        _ | pm <;> rw [hdec] at htf
    · simp at htf
    · dsimp only at htf
      rcases hrk : pm.ratchetKey with _ | rk <;> rw [hrk] at htf
      · simp at htf
      · dsimp only at htf
        rcases hpk : PublicKey.deserialize rk with _ | srk <;> rw [hpk] at htf
        · simp at htf
        · dsimp only at htf
          rcases hctr : pm.counter with _ | ctr <;> rw [hctr] at htf
          · simp at htf
          · dsimp only at htf
            rcases hct : pm.ciphertext with _ | ctext <;> rw [hct] at htf
            · simp at htf
            · simp only [pure, Except.pure, Except.ok.injEq] at htf
              subst htf
              have hcons := Computational.Proofs.WordRAM.Session.Fig8ProtoLen.protoSignal_decode_sum_le
                _ hdec
              have hslice : (((ct.1.1 ++ List.replicate macLength 0).take
                  ((ct.1.1 ++ List.replicate macLength 0).length - macLength)).drop 1).length ≤
                  ct.1.1.length := by
                simp [macLength]
              dsimp only [Computational.Proofs.WordRAM.Session.Fig8ProtoLen.protoPayloadSum] at hcons
              dsimp only [SignalMessage.header]
              change (BitCodec.encode
                (pm.previousCounter.getD 0, pm.pqRatchet.getD [], ct.2, pm.addresses)).length ≤ _
              rw [encode_prod_len, encode_prod_len, encode_prod_len]
              dsimp only
              rw [encode_bitvec_len, encode_bv8_list_len, encode_salt32_len]
              have hpq : (pm.pqRatchet.getD []).length =
                  Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen pm.pqRatchet := by
                cases pm.pqRatchet <;> rfl
              have haddr : (BitCodec.encode pm.addresses).length ≤
                  2 + 9 * Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen pm.addresses := by
                rcases pm.addresses with _ | ad
                · simp [BitCodec.encode, Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen]
                · simp [encode_option_some_len, encode_bv8_list_len,
                    Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen]; omega
              omega

/-- Extracting the `Fig8C` wire byte bound and `.nat` bounds from `fig8QIn` on `.dl`. -/
theorem fig8QIn_dl_bounds {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    {P : Party} {c : Fig8C Pt}
    (hq : fig8QIn Pt ℓ w n (.inl (.inl (.inr (P, c))))) :
    c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 ∧ 9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n := by
  obtain ⟨hlen, _, _, h60⟩ := hq
  have hn60 : c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 := by
    dsimp only [natFieldsFit, fig8SmCodec, fig8CtV, lctV, Ty.NatLeavesFit] at h60
    exact ⟨h60.2.1.1, h60.2.2.1⟩
  have hser : 9 * c.2.2.1.1.length ≤ (BitCodec.encode (.inl (.inl (.inr (P, c))) :
      (Fig8G Pt ℓ).Domain)).length := by
    rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len,
      encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len]
    dsimp only
    rw [encode_bv8_list_len]
    omega
  exact ⟨hn60.1, hn60.2, hser.trans hlen⟩

/-- Extracting the `Fig8C` wire byte bound and `.nat` bounds from `fig8QIn` on `.ij`. -/
theorem fig8QIn_ij_bounds {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    {P : Party} {c : Fig8C Pt}
    (hq : fig8QIn Pt ℓ w n (.inl (.inr (P, c)))) :
    c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 ∧ 9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n := by
  obtain ⟨hlen, _, _, h60⟩ := hq
  have hn60 : c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 := by
    dsimp only [natFieldsFit, fig8SmCodec, fig8CtV, lctV, Ty.NatLeavesFit] at h60
    exact ⟨h60.2.1.1, h60.2.2.1⟩
  have hser : 9 * c.2.2.1.1.length ≤ (BitCodec.encode (.inl (.inr (P, c)) :
      (Fig8G Pt ℓ).Domain)).length := by
    rw [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len,
      encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len]
    dsimp only
    rw [encode_bv8_list_len]
    omega
  exact ⟨hn60.1, hn60.2, hser.trans hlen⟩

/-- Extracting the message encoding bound `(BitCodec.encode pm).length ≤ sessQueryMaxF8 ℓ n` from
`fig8QIn` on `.tr`. -/
theorem fig8QIn_tr_msg_len {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    {P : Party} {pm : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    (hq : fig8QIn Pt ℓ w n (.inl (.inl (.inl (.inl (P, pm, r)))))) :
    (BitCodec.encode pm).length ≤ sessQueryMaxF8 ℓ n := by
  have hlen := hq.1
  have hpm : (BitCodec.encode pm).length ≤
      (BitCodec.encode (.inl (.inl (.inl (.inl (P, pm, r)))) : (Fig8G Pt ℓ).Domain)).length := by
    rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len,
      encode_prod_len (p := (P, pm, r)), encode_prod_len (p := (pm, r))]
    dsimp only
    omega
  exact hpm.trans hlen

/-- Extracting the message encoding bounds and `m₀.1 = m₁.1` from `fig8QIn` on `.ch`. -/
theorem fig8QIn_ch_msg_len {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    {P : Party} {m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    (hq : fig8QIn Pt ℓ w n (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) :
    (BitCodec.encode m₀).length ≤ sessQueryMaxF8 ℓ n ∧
      (BitCodec.encode m₁).length ≤ sessQueryMaxF8 ℓ n ∧
      m₀.1 = m₁.1 := by
  obtain ⟨hlen, heq, _, _⟩ := hq
  have hm : (BitCodec.encode m₀).length + (BitCodec.encode m₁).length ≤
      (BitCodec.encode (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))) :
        (Fig8G Pt ℓ).Domain)).length := by
    rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len, encode_sum_inr_len,
      encode_prod_len (p := (P, m₀, m₁, r)), encode_prod_len (p := (m₀, m₁, r)),
      encode_prod_len (p := (m₁, r))]
    dsimp only
    omega
  exact ⟨by omega, by omega, heq⟩

/-- `lBlank ℓ pm` has the exact same `BitCodec.encode` bit-length as `pm`. -/
theorem encode_lBlank_len {ℓ : ℕ} (pm : LibsignalMsgPublicPart × Plain ℓ) :
    (BitCodec.encode (lBlank ℓ pm)).length = (BitCodec.encode pm).length := by
  dsimp only [lBlank]
  rw [encode_prod_len, encode_prod_len, encode_plain_len, encode_plain_len]

end WidthAndCodecBounds

section SharedWFHelpers

theorem elem_encode_le_list_encode {α : Type} [BitCodec α] :
    ∀ {xs : List α} {x : α}, x ∈ xs → (BitCodec.encode x).length ≤ (BitCodec.encode xs).length
  | _ :: _, _, .head _ => by
      change _ ≤ (true :: (BitCodec.encode _ ++ _)).length
      simp only [List.length_cons, List.length_append]
      omega
  | y :: rest, x, .tail _ hmem => by
      have ih := elem_encode_le_list_encode hmem
      change _ ≤ (BitCodec.encode rest).length at ih
      change _ ≤ (true :: (BitCodec.encode y ++ BitCodec.encode rest)).length
      simp only [List.length_cons, List.length_append]
      omega

theorem skippedKeys_len_le_encode (sk : List (ℕ × BitVec 256)) :
    sk.length ≤ (BitCodec.encode sk).length := by
  induction sk with
  | nil => simp [BitCodec.encode]
  | cons kv rest ih =>
      change (rest.length + 1) ≤ (true :: (BitCodec.encode kv ++ BitCodec.encode rest)).length
      simp only [List.length_cons, List.length_append]
      omega

theorem mk_hcr {Pt : Type} {ℓ : ℕ} (t : (Fig8G Pt ℓ).Domain) (y : (Fig8G Pt ℓ).Range t)
    (h : ∀ P s (ht : t = .inr P), ht ▸ y = some s → ∀ k > s.tcur, s.vR k = none) :
    (match t, y with | .inr _, some s => ∀ k > s.tcur, s.vR k = none | _, _ => True) := by
  rcases t with _ | P
  · trivial
  · rcases y with _ | s
    · trivial
    · exact h P s rfl rfl

/-- Master constructor for `sharedWF_f8`: once the encoded bit-length satisfies `fig8AnsCap`,
`s.vR k = none` holds for `k > s.tcur` on `.cr`, and `NatLeavesLt (2 ^ 60)` holds on the DSL
decoded value, `ValFitsW w (aEnc ℓ Pt)` follows automatically under `RAMWordWindow w`, fixed-width
`Pt` (`≤ 512`), `ℓ < 10 ^ 6`, and `RAMWidthOK`. -/
theorem sharedWF_f8_of_len_and_nats {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (Fig8G Pt ℓ).Domain) (y : (Fig8G Pt ℓ).Range t)
    (hlen : ((OracleRangeCodec.codec (G := Fig8G Pt ℓ) t).encode y).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1)
    (hcr : ∀ P s (ht : t = .inr P), ht ▸ y = some s → ∀ k > s.tcur, s.vR k = none)
    (hnl : ∀ g x (h : t = fig8ToQ ℓ Pt g x),
      NatLeavesLt (2 ^ 60) ((fig8SmIface ℓ Pt).cod g) (fig8AnsBack ℓ Pt g x (h ▸ y))) :
    sharedWF_f8 Pt ℓ w n q t y := by
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtFixed
  have hw64 : 64 ≤ w := hWin.1
  have h2_64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h2_60 : 2 ^ 60 < 2 ^ w := two_pow_60_lt_of_ramWordWindow hWin
  have hSmallFits : ∀ m : ℕ, m ≤ 8 * 10 ^ 6 → Fits w m := fun m hm => by
    unfold Fits; have : 8 * 10 ^ 6 < 2 ^ 64 := by decide
    omega
  have hCapLt : ((OracleRangeCodec.codec (G := Fig8G Pt ℓ) t).encode y).length < 2 ^ w :=
    lt_of_le_of_lt hlen (fig8AnsCap_lt_two_pow hWin hℓ hW _)
  have hcrM := mk_hcr t y hcr
  refine ⟨fun g x h => ?_, hlen, hcrM, hnl⟩
  have hnl_g := hnl g x h
  subst h
  cases g with
  | tr =>
      rcases y with _ | ⟨⟨ep, T?⟩, idx, ⟨ser, tag⟩, salt⟩
      · trivial
      · dsimp only [fig8SmIface, fig8AnsBack, fig8CtV, lctV, wireSaltCtV, NatLeavesLt,
          ValFitsW, aEnc] at hnl_g ⊢
        have hSerFit : Fits w (BitCodec.encode ser).length := by
          change (BitCodec.encode ser).length < 2 ^ w
          change (BitCodec.encode (some ((ep, T?), (idx, ((ser, tag), salt))))).length < 2 ^ w at hCapLt
          rw [encode_option_some_len, encode_prod_len, encode_prod_len, encode_prod_len,
            encode_prod_len, encode_prod_len] at hCapLt
          dsimp only at hCapLt
          omega
        refine ⟨⟨lt_trans hnl_g.1.1 h2_60, ?_⟩, lt_trans hnl_g.2.1 h2_60,
          ⟨hSerFit, ?_⟩, ?_⟩
        · rcases T? with _ | pt
          · trivial
          · change (BitCodec.encode pt).length < 2 ^ w
            rw [hkPt pt]; exact hSmallFits kPt (by omega)
        · change (BitCodec.encode tag).length < 2 ^ w
          rw [encode_bitvec_len]; exact hSmallFits 64 (by omega)
        · change (BitCodec.encode _).length < 2 ^ w
          rw [encode_bitvec_len]; exact hSmallFits 256 (by omega)
  | ch =>
      rcases y with _ | ⟨⟨ep, T?⟩, idx, ⟨ser, tag⟩, salt⟩
      · trivial
      · dsimp only [fig8SmIface, fig8AnsBack, fig8CtV, lctV, wireSaltCtV, NatLeavesLt,
          ValFitsW, aEnc] at hnl_g ⊢
        have hSerFit : Fits w (BitCodec.encode ser).length := by
          change (BitCodec.encode ser).length < 2 ^ w
          change (BitCodec.encode (some ((ep, T?), (idx, ((ser, tag), salt))))).length < 2 ^ w at hCapLt
          rw [encode_option_some_len, encode_prod_len, encode_prod_len, encode_prod_len,
            encode_prod_len, encode_prod_len] at hCapLt
          dsimp only at hCapLt
          omega
        refine ⟨⟨lt_trans hnl_g.1.1 h2_60, ?_⟩, lt_trans hnl_g.2.1 h2_60,
          ⟨hSerFit, ?_⟩, ?_⟩
        · rcases T? with _ | pt
          · trivial
          · change (BitCodec.encode pt).length < 2 ^ w
            rw [hkPt pt]; exact hSmallFits kPt (by omega)
        · change (BitCodec.encode tag).length < 2 ^ w
          rw [encode_bitvec_len]; exact hSmallFits 64 (by omega)
        · change (BitCodec.encode _).length < 2 ^ w
          rw [encode_bitvec_len]; exact hSmallFits 256 (by omega)
  | dl =>
      rcases y with _ | (_ | ⟨t', i', m?⟩)
      · trivial
      · trivial
      · dsimp only [fig8SmIface, fig8AnsBack, smRrEnc, NatLeavesLt, ValFitsW, aEnc] at hnl_g ⊢
        refine ⟨lt_trans hnl_g.1 h2_60, lt_trans hnl_g.2.1 h2_60, ?_⟩
        rcases m? with _ | ⟨⟨pn, pqmsg, salt, addrs⟩, plain⟩
        · trivial
        · let pub0 : LibsignalMsgPublicPart :=
            { pn := pn, pqmsg := pqmsg, salt := salt, addrs := addrs }
          change (BitCodec.encode (some (RecvResult.accepted t' i'
            (some (pub0, plain))))).length < 2 ^ w at hCapLt
          rw [encode_option_some_len] at hCapLt
          have hrr : BitCodec.encode (RecvResult.accepted t' i' (some (pub0, plain))) =
              BitCodec.encode (some (t', i', some (pub0, plain))) := rfl
          rw [hrr, encode_option_some_len, encode_prod_len, encode_prod_len,
            encode_option_some_len, encode_prod_len] at hCapLt
          dsimp only at hCapLt
          have hpubeq : (BitCodec.encode pub0).length =
              32 + (BitCodec.encode pqmsg).length + 256 + (BitCodec.encode addrs).length := by
            change (BitCodec.encode (pn, pqmsg, salt, addrs)).length = _
            rw [encode_prod_len, encode_prod_len, encode_prod_len]
            dsimp only
            rw [encode_bitvec_len, encode_salt32_len]
            omega
          rw [hpubeq] at hCapLt
          dsimp only [pub0, lpubV, ValFitsW, aEnc]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · change (BitCodec.encode pn).length < 2 ^ w
            rw [encode_bitvec_len]; exact hSmallFits 32 (by omega)
          · change (BitCodec.encode pqmsg).length < 2 ^ w; omega
          · change (BitCodec.encode _).length < 2 ^ w
            rw [encode_bitvec_len]; exact hSmallFits 256 (by omega)
          · rcases addrs with _ | ad
            · trivial
            · rw [encode_option_some_len] at hCapLt
              change (BitCodec.encode ad).length < 2 ^ w; omega
          · change (BitCodec.encode plain).length < 2 ^ w
            rw [encode_plain_len]; exact hSmallFits (8 * ℓ) (by omega)
  | ij =>
      rcases y with _ | (_ | ⟨t', i', m?⟩)
      · trivial
      · trivial
      · dsimp only [fig8SmIface, fig8AnsBack, smRrEnc, NatLeavesLt, ValFitsW, aEnc] at hnl_g ⊢
        refine ⟨lt_trans hnl_g.1 h2_60, lt_trans hnl_g.2.1 h2_60, ?_⟩
        rcases m? with _ | ⟨⟨pn, pqmsg, salt, addrs⟩, plain⟩
        · trivial
        · let pub0 : LibsignalMsgPublicPart :=
            { pn := pn, pqmsg := pqmsg, salt := salt, addrs := addrs }
          change (BitCodec.encode (some (RecvResult.accepted t' i'
            (some (pub0, plain))))).length < 2 ^ w at hCapLt
          rw [encode_option_some_len] at hCapLt
          have hrr : BitCodec.encode (RecvResult.accepted t' i' (some (pub0, plain))) =
              BitCodec.encode (some (t', i', some (pub0, plain))) := rfl
          rw [hrr, encode_option_some_len, encode_prod_len, encode_prod_len,
            encode_option_some_len, encode_prod_len] at hCapLt
          dsimp only at hCapLt
          have hpubeq : (BitCodec.encode pub0).length =
              32 + (BitCodec.encode pqmsg).length + 256 + (BitCodec.encode addrs).length := by
            change (BitCodec.encode (pn, pqmsg, salt, addrs)).length = _
            rw [encode_prod_len, encode_prod_len, encode_prod_len]
            dsimp only
            rw [encode_bitvec_len, encode_salt32_len]
            omega
          rw [hpubeq] at hCapLt
          dsimp only [pub0, lpubV, ValFitsW, aEnc]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · change (BitCodec.encode pn).length < 2 ^ w
            rw [encode_bitvec_len]; exact hSmallFits 32 (by omega)
          · change (BitCodec.encode pqmsg).length < 2 ^ w; omega
          · change (BitCodec.encode _).length < 2 ^ w
            rw [encode_bitvec_len]; exact hSmallFits 256 (by omega)
          · rcases addrs with _ | ad
            · trivial
            · rw [encode_option_some_len] at hCapLt
              change (BitCodec.encode ad).length < 2 ^ w; omega
          · change (BitCodec.encode plain).length < 2 ^ w
            rw [encode_plain_len]; exact hSmallFits (8 * ℓ) (by omega)
  | cr =>
      rcases y with _ | s
      · trivial
      · dsimp only [fig8ToQ, fig8SmIface] at hcrM
        dsimp only [fig8SmIface, fig8AnsBack, Option.map, NatLeavesLt, ValFitsW, aEnc] at hnl_g ⊢
        unfold fig8StV at hnl_g ⊢
        dsimp only [NatLeavesLt, ValFitsW, aEnc] at hnl_g ⊢
        obtain ⟨_, _, hvs, hvr, _, _, htcur⟩ := hnl_g
        have hbv256 : ∀ v : BitVec 256, Fits w (BitCodec.encode v).length := fun v => by
          change (BitCodec.encode v).length < 2 ^ w
          rw [encode_bitvec_len]; exact hSmallFits 256 (by omega)
        refine ⟨trivial, hbv256 s.root, ?_, ?_, ?_, ?_, lt_trans htcur h2_60⟩
        · rcases hvs_opt : s.vS with _ | ss
          · trivial
          · rw [hvs_opt] at hvs
            dsimp only [Option.map, fsSendStV, NatLeavesLt, ValFitsW, aEnc] at hvs ⊢
            exact ⟨hbv256 ss.chainKey, lt_trans hvs.2 h2_60⟩
        · intro idx _
          by_cases hle : idx ≤ s.tcur
          · have hvr_i := hvr idx
            rcases hri : s.vR idx with _ | rs
            · trivial
            · rw [hri] at hvr_i
              dsimp only [Option.map, fsRecvStV, NatLeavesLt, ValFitsW, aEnc] at hvr_i ⊢
              have hmem : some rs ∈ (List.range (s.tcur + 1)).map s.vR := by
                rw [List.mem_map]
                exact ⟨idx, List.mem_range.mpr (by omega), hri⟩
              have helen := elem_encode_le_list_encode hmem
              change (BitCodec.encode (some s)).length < 2 ^ w at hCapLt
              rw [encode_option_some_len] at hCapLt
              have hs_enc : BitCodec.encode s =
                  BitCodec.encode (s.id, s.root, s.vS,
                    (List.range (s.tcur + 1)).map s.vR, s.γ, s.curCkaMsg, s.tcur) := rfl
              rw [hs_enc, encode_prod_len, encode_prod_len, encode_prod_len,
                encode_prod_len] at hCapLt
              dsimp only at hCapLt
              have hrslen : (BitCodec.encode (some rs)).length =
                  1 + 256 + (BitCodec.encode rs.lastIndex).length +
                    (BitCodec.encode rs.skippedKeys).length := by
                rw [encode_option_some_len]
                have hrs0 : BitCodec.encode rs =
                    BitCodec.encode (rs.chainKey, rs.lastIndex, rs.skippedKeys) := rfl
                rw [hrs0, encode_prod_len, encode_prod_len]
                dsimp only; rw [encode_bitvec_len]; omega
              have hsk := skippedKeys_len_le_encode rs.skippedKeys
              refine ⟨hbv256 rs.chainKey, lt_trans hvr_i.2.1 h2_60, ?_, ?_⟩
              · change rs.skippedKeys.length < 2 ^ w; omega
              · intro kv hkv
                have hkv60 := hvr_i.2.2 kv hkv
                exact ⟨lt_trans hkv60.1 h2_60, hbv256 kv.2⟩
          · have hnone : s.vR idx = none := hcrM idx (by omega)
            rw [hnone]; trivial
        · rcases hγ : s.γ with pt | bv
          · dsimp only [ckaStV, ValFitsW, aEnc]
            change (BitCodec.encode pt).length < 2 ^ w
            rw [hkPt pt]; exact hSmallFits kPt (by omega)
          · dsimp only [ckaStV, ValFitsW, aEnc]
            exact hbv256 bv
        · rcases hcur : s.curCkaMsg with _ | pt
          · trivial
          · dsimp only [ValFitsW, aEnc]
            change (BitCodec.encode pt).length < 2 ^ w
            rw [hkPt pt]; exact hSmallFits kPt (by omega)

/-- `none` (`default` on `(Fig8G Pt ℓ).Range t`) satisfies `sharedWF_f8` for every `t`. -/
theorem sharedWF_f8_default {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (t : (Fig8G Pt ℓ).Domain) :
    sharedWF_f8 Pt ℓ w n q t default := by
  rcases t with (((_ | _) | _) | _) | _ <;> exact sharedWF_f8_dflt ℓ w n q _

theorem fig8Range_eqRec_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {t₁ t₂ : (Fig8G Pt ℓ).Domain} (h : t₁ = t₂) (y : (Fig8G Pt ℓ).Range t₁) :
    HEq (Eq.rec (motive := fun q _ => (Fig8G Pt ℓ).Range q) y h) y := by
  cases h; exact HEq.rfl

theorem fig8AnsBack_tr_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {P : Party} {pm : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    {x : ((fig8SmIface ℓ Pt).dom .tr).denote}
    (h : ((.inl (.inl (.inl (.inl (P, pm, r))))) : (Fig8G Pt ℓ).Domain) = fig8ToQ ℓ Pt .tr x)
    (res : (Fig8G Pt ℓ).Range (.inl (.inl (.inl (.inl (P, pm, r)))))) :
    fig8AnsBack ℓ Pt .tr x (h ▸ res) = Option.map fig8CtV res := by
  exact congrArg (Option.map fig8CtV) (eq_of_heq (fig8Range_eqRec_eq h res))

theorem fig8AnsBack_ch_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {P : Party} {m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    {x : ((fig8SmIface ℓ Pt).dom .ch).denote}
    (h : ((.inl (.inl (.inl (.inr (P, m₀, m₁, r))))) : (Fig8G Pt ℓ).Domain) = fig8ToQ ℓ Pt .ch x)
    (res : (Fig8G Pt ℓ).Range (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) :
    fig8AnsBack ℓ Pt .ch x (h ▸ res) = Option.map fig8CtV res := by
  exact congrArg (Option.map fig8CtV) (eq_of_heq (fig8Range_eqRec_eq h res))

theorem fig8AnsBack_dl_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {P : Party} {c : Fig8C Pt}
    {x : ((fig8SmIface ℓ Pt).dom .dl).denote}
    (h : ((.inl (.inl (.inr (P, c)))) : (Fig8G Pt ℓ).Domain) = fig8ToQ ℓ Pt .dl x)
    (res : (Fig8G Pt ℓ).Range (.inl (.inl (.inr (P, c))))) :
    fig8AnsBack ℓ Pt .dl x (h ▸ res) =
      Option.map (smRrEnc (msgT := .prod lpubT ReductionDsl.PlainT) fun (pub, m) => (lpubV pub, m)) res := by
  exact congrArg
    (Option.map (smRrEnc (msgT := .prod lpubT ReductionDsl.PlainT) fun (pub, m) => (lpubV pub, m)))
    (eq_of_heq (fig8Range_eqRec_eq h res))

/-- Transfer `sharedWF_f8` from a `.tr` query to a `.ch` query with the exact same answer `res`. -/
theorem sharedWF_f8_ch_of_tr {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {P₁ P₂ : Party}
    {pm m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ} {r₁ r₂ : Option (BitVec 256)}
    {res : Option (Fig8C Pt)}
    (h : sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inl (P₁, pm, r₁))))) res) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (P₂, m₀, m₁, r₂))))) res := by
  obtain ⟨hvf, hlen, _, hnl⟩ := h
  have hxEq : (.inl (.inl (.inl (.inl (P₁, pm, r₁)))) : (Fig8G Pt ℓ).Domain) =
      fig8ToQ ℓ Pt .tr (ReductionDsl.partyToBool P₁, ((lpubV pm.1, pm.2), r₁)) := by
    dsimp only [fig8ToQ, fig8SmIface]
    rw [boolToParty_partyToBool, lpubOfV_lpubV]
  refine ⟨fun g x hEq => ?_, ?_, trivial, fun g x hEq => ?_⟩
  · cases g with
    | ch =>
        have hvf0 := hvf .tr _ hxEq
        rw [fig8AnsBack_tr_eq hxEq res] at hvf0
        rwa [fig8AnsBack_ch_eq hEq res]
    | _ => cases hEq
  · simpa [fig8OfQ, fig8AnsCap, OracleRangeCodec.codec] using hlen
  · cases g with
    | ch =>
        have hnl0 := hnl .tr _ hxEq
        rw [fig8AnsBack_tr_eq hxEq res] at hnl0
        rwa [fig8AnsBack_ch_eq hEq res]
    | _ => cases hEq

/-- Transfer `sharedWF_f8` between two `.ch` queries with the exact same answer `res`. -/
theorem sharedWF_f8_ch_of_ch {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {P₁ P₂ : Party}
    {m₀ m₁ m₀' m₁' : LibsignalMsgPublicPart × Plain ℓ} {r₁ r₂ : Option (BitVec 256)}
    {res : Option (Fig8C Pt)}
    (h : sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (P₁, m₀, m₁, r₁))))) res) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (P₂, m₀', m₁', r₂))))) res := by
  obtain ⟨hvf, hlen, _, hnl⟩ := h
  have hxEq : (.inl (.inl (.inl (.inr (P₁, m₀, m₁, r₁)))) : (Fig8G Pt ℓ).Domain) =
      fig8ToQ ℓ Pt .ch (ReductionDsl.partyToBool P₁,
        (lpubV m₀.1, m₀.2), (lpubV m₁.1, m₁.2), r₁) := by
    dsimp only [fig8ToQ, fig8SmIface]
    rw [boolToParty_partyToBool, lpubOfV_lpubV, lpubOfV_lpubV]
  refine ⟨fun g x hEq => ?_, ?_, trivial, fun g x hEq => ?_⟩
  · cases g with
    | ch =>
        have hvf0 := hvf .ch _ hxEq
        rw [fig8AnsBack_ch_eq hxEq res] at hvf0
        rwa [fig8AnsBack_ch_eq hEq res]
    | _ => cases hEq
  · simpa [fig8OfQ, fig8AnsCap, OracleRangeCodec.codec] using hlen
  · cases g with
    | ch =>
        have hnl0 := hnl .ch _ hxEq
        rw [fig8AnsBack_ch_eq hxEq res] at hnl0
        rwa [fig8AnsBack_ch_eq hEq res]
    | _ => cases hEq

/-- Erasing the message payload (`some m' ↦ none`) in an accepted `.dl` answer preserves `sharedWF_f8`. -/
theorem sharedWF_f8_dl_erase_msg {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {P : Party} {c : Fig8C Pt} {t' i' : ℕ}
    {m' : Option (LibsignalMsgPublicPart × Plain ℓ)}
    (h : sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inr (P, c)))) (some (.accepted t' i' m'))) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inr (P, c)))) (some (.accepted t' i' none)) := by
  obtain ⟨_, hlen, _, hnl⟩ := h
  have hxEq : (.inl (.inl (.inr (P, c))) : (Fig8G Pt ℓ).Domain) =
      fig8ToQ ℓ Pt .dl (ReductionDsl.partyToBool P, fig8CtV c) := by
    dsimp only [fig8ToQ, fig8SmIface]; rw [boolToParty_partyToBool, fig8CtOfV_fig8CtV]
  have hnl0 := hnl .dl (ReductionDsl.partyToBool P, fig8CtV c) hxEq
  rw [fig8AnsBack_dl_eq hxEq _] at hnl0
  dsimp only [Option.map, smRrEnc, NatLeavesLt] at hnl0
  refine sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ ?_
    (fun _ _ ht => by cases ht) (fun g x hEq => ?_)
  · refine le_trans ?_ hlen
    rw [encode_option_some_len, encode_option_some_len]
    have h1 : BitCodec.encode (RecvResult.accepted t' i' (none : Option (LibsignalMsgPublicPart × Plain ℓ))) =
        BitCodec.encode (some (t', i', (none : Option (LibsignalMsgPublicPart × Plain ℓ)))) := rfl
    have h2 : BitCodec.encode (RecvResult.accepted t' i' m') =
        BitCodec.encode (some (t', i', m')) := rfl
    rw [h1, h2, encode_option_some_len, encode_option_some_len,
      encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len]
    dsimp only
    rcases m' with _ | pm
    · omega
    · rw [encode_option_none_len, encode_option_some_len]; omega
  · cases g with
    | dl =>
        rw [fig8AnsBack_dl_eq hEq _]
        exact ⟨hnl0.1, hnl0.2.1, trivial⟩
    | _ => cases hEq

end SharedWFHelpers

/-! ## 2. Pathwise Challenger Fit (`AllWFPaths`), `QuerySubsumes`, and `DslRedWFit` Transfer -/

section AllWFPaths

/-- Pathwise postcondition predicate on `OracleComp (unifSpec + W) α`: holds whenever every path
whose challenger queries `(.inr t)` receive answers in `WF_W t` terminates in `Post`. Requires no
`CoinUnif` assumption on the coin simulator. -/
@[expose] def AllWFPaths {ιW α : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (Post : α → Prop) :
    OracleComp (unifSpec + W) α → Prop :=
  OracleComp.construct (C := fun _ => Prop)
    (fun a => Post a)
    (fun q _ rec =>
      match q with
      | .inl u => ∀ v : Fin (u + 1), rec v
      | .inr t => ∀ y : W.Range t, WF_W t y → rec y)

theorem AllWFPaths.pure {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {Post : α → Prop} {a : α} (ha : Post a) :
    AllWFPaths WF_W Post (Pure.pure a : OracleComp (unifSpec + W) α) := by
  simpa [AllWFPaths] using ha

theorem AllWFPaths.mono {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {P Q : α → Prop}
    (hPQ : ∀ a, P a → Q a) {oa : OracleComp (unifSpec + W) α}
    (h : AllWFPaths WF_W P oa) :
    AllWFPaths WF_W Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp only [AllWFPaths, construct_pure] at h ⊢
      exact hPQ a h
  | query_bind q _ ih =>
      rcases q with u | t
      · simp only [AllWFPaths, construct_query_bind] at h ⊢
        exact fun v => ih v (h v)
      · simp only [AllWFPaths, construct_query_bind] at h ⊢
        exact fun y hy => ih y (h y hy)

theorem AllWFPaths.bind {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPaths WF_W P oa)
    (hf : ∀ a, P a → AllWFPaths WF_W Q (f a)) :
    AllWFPaths WF_W Q (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp only [AllWFPaths, construct_pure, pure_bind] at hoa ⊢
      exact hf a hoa
  | query_bind q _ ih =>
      rcases q with u | t
      · simp only [AllWFPaths, bind_assoc, construct_query_bind] at hoa ⊢
        exact fun v => ih v (hoa v)
      · simp only [AllWFPaths, bind_assoc, construct_query_bind] at hoa ⊢
        exact fun y hy => ih y (hoa y hy)

theorem AllWFPaths.map {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {P : α → Prop} {Q : β → Prop}
    {f : α → β} {oa : OracleComp (unifSpec + W) α}
    (hoa : AllWFPaths WF_W P oa) (hf : ∀ a, P a → Q (f a)) :
    AllWFPaths WF_W Q (f <$> oa) := by
  rw [map_eq_bind_pure_comp]
  exact hoa.bind fun a ha => AllWFPaths.pure (hf a ha)

theorem AllWFPaths.liftM_probComp {ιW α : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) {Post : α → Prop}
    (p : ProbComp α) (hp : ∀ a ∈ support p, Post a) :
    AllWFPaths WF_W Post (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      simp only [liftM_pure]
      exact AllWFPaths.pure (hp a (by simp))
  | query_bind n mx ih =>
      simp only [liftM_bind]
      change AllWFPaths WF_W Post
        (liftM (OracleSpec.query (spec := unifSpec + W) (.inl n)) >>= fun u => liftM (mx u))
      rw [AllWFPaths, construct_query_bind]
      intro v
      refine ih v (fun a ha => hp a ?_)
      rw [mem_support_bind_iff]
      exact ⟨v, by simp, ha⟩

theorem AllWFPaths.query_inr {ιW : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (t : W.Domain) :
    AllWFPaths WF_W (WF_W t)
      (liftM ((unifSpec + W).query (.inr t)) : OracleComp (unifSpec + W) (W.Range t)) := by
  rw [← bind_pure (liftM ((unifSpec + W).query (.inr t)))]
  change AllWFPaths WF_W (WF_W t)
    (liftM (OracleSpec.query (spec := unifSpec + W) (.inr t)) >>= Pure.pure)
  rw [AllWFPaths, construct_query_bind]
  intro y hy
  simpa [construct_pure] using hy

/-- `QuerySubsumes` transports `AllWFPaths` backward (`oa₁` has a subset of paths under identical
challenger answers). -/
theorem AllWFPaths.of_querySubsumes {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {Post : α → Prop}
    {oa₁ oa₂ : OracleComp (unifSpec + W) α}
    (hsub : QuerySubsumes oa₁ oa₂) (h₂ : AllWFPaths WF_W Post oa₂) :
    AllWFPaths WF_W Post oa₁ := by
  induction hsub with
  | ret a => exact h₂
  | coin_l n k₁ oa₂ _ ih =>
      rw [AllWFPaths, construct_query_bind]
      exact fun u => ih u h₂
  | coin_r oa₁ n k₂ u _ ih =>
      rw [AllWFPaths, construct_query_bind] at h₂
      exact ih (h₂ u)
  | game q k₁ k₂ _ ih =>
      rw [AllWFPaths, construct_query_bind] at h₂ ⊢
      exact fun r hr => ih r (h₂ r hr)

/-- Evaluating an `AllWFPaths WF_W Post` computation under any `ImplWFit WF_W impl Inv` preserves
`Inv` and establishes `Post` on all reachable support elements. -/
theorem AllWFPaths.support_simulateQ {ιW α σ : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {Post : α → Prop}
    {oa : OracleComp (unifSpec + W) α}
    (hoa : AllWFPaths WF_W Post oa)
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WF_W impl Inv) {s : σ} (hs : Inv s) :
    ∀ q ∈ support ((simulateQ impl oa).run s), Post q.1 ∧ Inv q.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
      simp only [AllWFPaths, construct_pure] at hoa
      intro q hq
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨hoa, hs⟩
  | query_bind qy mx ih =>
      rcases qy with u | t
      · simp only [AllWFPaths, construct_query_bind] at hoa
        intro q hq
        rw [run_simulateQ_query_bind, mem_support_bind_iff] at hq
        obtain ⟨⟨v, s₁⟩, hv, hq⟩ := hq
        have hs₁ := hFit.coin_inv u s hs (v, s₁) hv
        exact ih v (hoa v) hs₁ q hq
      · simp only [AllWFPaths, construct_query_bind] at hoa
        intro q hq
        rw [run_simulateQ_query_bind, mem_support_bind_iff] at hq
        obtain ⟨⟨y, s₁⟩, hy, hq⟩ := hq
        obtain ⟨hWFy, hs₁⟩ := hFit.chal_fit t s hs (y, s₁) hy
        exact ih y (hoa y hWFy) hs₁ q hq

/-- Construct `DslRedWFit` directly from `AllWFPaths` invariants on `R.init` and `R.impl`. -/
theorem DslRedWFit.of_allWFPaths {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)}
    {Cd : GameCodec S G}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ}
    {R : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hdflt : ∀ t : G.Domain, WF_G t default)
    (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPaths WF_W (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k, k < qF → ∀ t, Q_in t → ∀ sR, InvR (k + 1) sR →
      AllWFPaths WF_W (fun p => WF_G t p.1 ∧ InvR k p.2) ((R.impl (.inr t)).run sR)) :
    DslRedWFit WF_W WF_G Q_in qF R :=
  DslRedWFit.of_stateInv hdflt InvR
    (fun hFit _ hs₀ p hp => hInit.support_simulateQ hFit hs₀ p hp)
    (fun hFit k hk t ht sR _ hsR hs q hq => by
      obtain ⟨⟨hAns, hInvR'⟩, hInv'⟩ := (hStep k hk t ht sR hsR).support_simulateQ hFit hs q hq
      exact ⟨hAns, hInvR', hInv'⟩)

/-- `guardRed cond realR ...` inherits `DslRedWFit` from `realR` whenever `cond` holds. -/
theorem dslRedWFit_guardRed_pos {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)}
    {Cd : GameCodec S G}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ}
    {cond : Prop} [Decidable cond] (hc : cond)
    {realR : CostedReduction O I G Cd .unit .unit .bool .bool}
    {dfltAIn : Expr O [] .unit} {dfltR : Expr O [] Cd.R} {dfltOut : Expr O [] .bool}
    (h : DslRedWFit WF_W WF_G Q_in qF realR) :
    DslRedWFit WF_W WF_G Q_in qF (guardRed cond realR dfltAIn dfltR dfltOut) := by
  rwa [guardRed_pos hc]

/-- `dummyFig8SmRed` always returns decoded `none = default` without challenger queries, so it
satisfies `DslRedWFit` unconditionally for any `WF_W` and `Q_in`. -/
theorem dslRedWFit_dummyFig8SmRed {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (ℓ w n q qF : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    {ιW : Type} {W : OracleSpec ιW} (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (WF_W : ∀ t : W.Domain, W.Range t → Prop)
    (Q_in : (Fig8G Pt ℓ).Domain → Prop) :
    DslRedWFit WF_W (sharedWF_f8 Pt ℓ w n q) Q_in qF
      (dummyFig8SmRed ℓ C Dh encPt encT lam I) := by
  refine DslRedWFit.of_allWFPaths (sharedWF_f8_default ℓ w n q) (fun _ _ => True) ?_ ?_
  · exact AllWFPaths.pure trivial
  · intro _ _ t _ _ _
    change AllWFPaths WF_W _ (Pure.pure (((fig8SmCodec ℓ Pt).rdec t (.inl none)), ()))
    refine AllWFPaths.pure ⟨?_, trivial⟩
    rcases t with (((_ | _) | _) | _) | _ <;> exact sharedWF_f8_dflt ℓ w n q _


/-- Step-level `DslRedWFit` transfer across `compilePureAuxRed M Ad R` via `QuerySubsumes`. -/
theorem dslRedWFit_compilePureAuxRed {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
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
    (hSamp : ∀ (s : I₁.smp.Samp) (x : (I₁.smp.sDom s).denote),
      QuerySubsumes
        ((M.sampMacro s).eval (.cons (toVal M.fSort toDen (I₁.smp.sDom s) x) (.cons aux₀ .nil)))
        (toVal M.fSort toDen (I₁.smp.sTy s) <$> I₁.liftP (I₁.smp.samp s x)))
    (hQuery : ∀ (g : I₁.Tag) (x : (I₁.dom g).denote),
      QuerySubsumes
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
    {Q_in : G.Domain → Prop} {qF : ℕ}
    (hdflt : ∀ t : G.Domain, WF_G t default)
    (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPaths WF_W (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k, k < qF → ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPaths WF_W (fun p => WF_G t p.1 ∧ InvR k p.2) ((R.impl (.inr t)).run s₁)) :
    DslRedWFit WF_W WF_G Q_in qF (compilePureAuxRed M Ad R) := by
  let R₂ := compilePureAuxRed M Ad R
  let mkSt : R.σ.denote → R₂.σ.denote := fun s => (toVal M.fSort toDen R.σ s, aux₀)
  refine DslRedWFit.of_allWFPaths hdflt
    (fun k s₂ => ∃ s₁ : R.σ.denote, s₂ = mkSt s₁ ∧ InvR k s₁) ?_ ?_
  · have hInitSub :
        QuerySubsumes
          (R₂.init.eval (.cons () .nil))
          ((fun (p : (Ty.unit.prod R.σ).denote) =>
            ((), mkSt p.2)) <$> R.init.eval (.cons () .nil)) := by
      simp only [R₂, compilePureAuxRed, Comp.eval, pure_bind, Expr.eval, Env.get, hSplitIn]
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
    exact AllWFPaths.of_querySubsumes hInitSub
      (hInit.map fun p hp => ⟨p.2, rfl, hp⟩)
  · intro k hk t ht s₂ ⟨s₁, hs₂, hs₁⟩
    subst hs₂
    have hStepSub :
        QuerySubsumes
          ((R₂.impl (.inr t)).run (mkSt s₁))
          (Prod.map id mkSt <$> (R.impl (.inr t)).run s₁) := by
      simp only [R₂, CostedReduction.impl, handlerImpl, StateT.run_mk,
        compilePureAuxRed, Comp.eval, pure_bind, Expr.eval, Env.get, mkSt]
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
      dsimp only [compilePureAuxRed, Ty.denote]
      rw [hm, bind_assoc, map_bind]
      refine ((QuerySubsumes.compilePureAuxComp_querySubsumes M toDen aux₀ hOp hSamp hQuery R.handle
        (.cons s₁ (.cons (C₁.qenc t) .nil))).bind fun _ => .refl _).trans ?_
      rw [bind_map_left]
      refine QuerySubsumes.of_eq (bind_congr fun p => ?_)
      simp only [pure_bind, map_pure, Prod.map, id_eq, toVal]
      congr 1; congr 1
      rw [callAdaptR_eval]
      exact hAdaptR t p.1
    exact AllWFPaths.of_querySubsumes hStepSub
      ((hStep k hk t ht s₁ hs₁).map fun p ⟨hwf, hinv⟩ => ⟨hwf, p.2, rfl, hinv⟩)

end AllWFPaths

/-! ## 3. Group A (`challSim` and `privRedB i`) -/

section GroupA

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ}


/-- Semantic `DslRedWFit` for `(fig8RedsInst ...).privRedB i` at `fig8QIn Pt ℓ w n`. -/
theorem fig8RedsInst_privRedB_dslRedWFit
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
    (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep_c i : ℕ) :
    DslRedWFit (sharedWF_f8 Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).privRedB i) := by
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
  · dsimp only [privRedBProg]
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
    · rw [show (((privRedBProg _ _ _ _).impl (.inr (.inl (.inl (.inl (.inl (P, msg, r))))))).run (mirrorEnc st)) = _ from
        handlerImpl_simHandleC_tr q (2 + 1) qep_c (some i) st P msg r]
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
    · rw [show (((privRedBProg _ _ _ _).impl (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (mirrorEnc st)) = _ from
        handlerImpl_simHandleC_ch_some q (2 + 1) qep_c i st P m₀ m₁ r]
      simp only [CryptoGames.SM.ThmB.simChall, CryptoGames.SM.ThmB.simSend,
        StateT.run_bind, StateT.run_get, pure_bind]
      rcases hep : st.epMgmt (2 + 1) qep_c P r.isSome with _ | s₁
      · simp only [StateT.run_pure, map_pure, Prod.map]
        exact AllWFPaths.pure ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
      · dsimp only
        by_cases hsc : !(s₁.safeCh (2 + 1) P)
        · simp only [hsc, ↓reduceIte, StateT.run_pure, map_pure, Prod.map]
          exact AllWFPaths.pure ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
            bind_assoc, pure_bind, map_bind]
          by_cases hti : s₁.epoch P = i
          · simp only [hti, ↓reduceIte]
            refine (AllWFPaths.query_inr (sharedWF_f8 Pt ℓ w n q) _).bind fun res hres => ?_
            rcases res with _ | ct
            · simp only [StateT.run_pure, map_pure, Prod.map]
              exact AllWFPaths.pure ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
            · exact AllWFPaths.pure ⟨sharedWF_f8_ch_of_ch hres, mirrorBoundInv_record _ hInv hep⟩
          · by_cases hlt : s₁.epoch P < i
            · simp only [hti, hlt, ↓reduceIte]
              refine (AllWFPaths.query_inr (sharedWF_f8 Pt ℓ w n q) _).bind fun res hres => ?_
              rcases res with _ | ct
              · simp only [StateT.run_pure, map_pure, Prod.map]
                exact AllWFPaths.pure ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
              · exact AllWFPaths.pure ⟨sharedWF_f8_ch_of_tr hres, mirrorBoundInv_record _ hInv hep⟩
            · simp only [hti, hlt, ↓reduceIte]
              refine (AllWFPaths.query_inr (sharedWF_f8 Pt ℓ w n q) _).bind fun res hres => ?_
              rcases res with _ | ct
              · simp only [StateT.run_pure, map_pure, Prod.map]
                exact AllWFPaths.pure ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
              · exact AllWFPaths.pure ⟨sharedWF_f8_ch_of_tr hres, mirrorBoundInv_record _ hInv hep⟩
    · rw [show (((privRedBProg _ _ _ _).impl (.inr (.inl (.inl (.inr (P, c)))))).run (mirrorEnc st)) = _ from
        handlerImpl_simHandleC_dl_trunc q (2 + 1) qep_c (some i) rfl st P c hTrans hChall]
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
    · rw [show (((privRedBProg _ _ _ _).impl (.inr (.inl (.inr (P, c))))).run (mirrorEnc st)) = _ from
        handlerImpl_simHandleC_ij_trunc q (2 + 1) qep_c (some i) st P c hTrans hChall]
      refine (AllWFPaths.query_inr (sharedWF_f8 Pt ℓ w n q)
        (.inl (.inr (P, c)))).bind fun res hres => ?_
      rcases res with _ | (_ | ⟨t', i', m'⟩)
      · exact AllWFPaths.pure ⟨hres, hInv0⟩
      · exact AllWFPaths.pure ⟨hres, hInv0⟩
      · exact AllWFPaths.pure ⟨hres, mirrorBoundInv_accept_take P ⟨P.other, t', i'⟩ hInv⟩
    · rw [show (((privRedBProg _ _ _ _).impl (.inr (.inr P))).run (mirrorEnc st)) = _ from
        handlerImpl_simHandleC_cr q (2 + 1) qep_c (some i) st P hTrans]
      simp only [CryptoGames.SM.Thm1.simCorr, StateT.run_bind, StateT.run_get, StateT.run_lift,
        bind_assoc, pure_bind, map_bind]
      refine (AllWFPaths.query_inr (sharedWF_f8 Pt ℓ w n q) (.inr P)).bind fun res hres => ?_
      rcases res with _ | stP
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
          map_pure, Prod.map]
        exact AllWFPaths.pure ⟨hres, hInv0⟩
      · simp only [Option.isSome_some, ↓reduceIte]
        exact AllWFPaths.pure ⟨hres, mirrorBoundInv_afterCorr P hInv⟩

end GroupA

end Computational.Proofs.WordRAM.Session.Fig8WFitBase
