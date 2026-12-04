/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in the exported site-aware RelocTight theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy  -- proof-setup: allow-public-import Red1RelocCap appears in the exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import relocTightPolicy and sessRelocBudget_tight33 appear in the exported theorems
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceSim
import Computational.Proofs.WordRAM.Session.TightAdviceSitesCore
import Computational.Proofs.WordRAM.Session.TightAdviceWeight
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge

/-!
# Site-Aware `2 ^ 33` (`1 GiB`) `RelocTight` Caps for Both Outer Simulators (`TightAdviceSitesBaseSim`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Combines `TightAdviceSim`'s `Red1StaticCap 900000000 1560000` bounds with exact syntactic
query-site counts (`compOpW sessOpQInd + compSQWeight sessSampQInd 1`) to prove
`Red1RelocCap relocTightPolicy tierM1_B tierM1_I` at `sessRelocBudget_tight33` (`1 GiB`) for both
outer simulator fields of `dynSessionRAMRedsTight`:
* `simFig8_reloc33` (`b ≤ 900M`, `l ≤ 1,560k`, `qSites ≤ 1,200`, `hSites ≤ 1,203`,
  `relocBits ≤ 1,598.94M ≤ 1,620M = tierM1_I`)
* `simDeliverForge_reloc33` (`b ≤ 900M`, `l ≤ 1,560k`, `qSites ≤ 1,400`, `hSites ≤ 1,403`,
  `relocBits ≤ 1,600.21M ≤ 1,620M = tierM1_I`)
* `dynSimReds_reloc33` (combined pair on `dynSessionRAMRedsTight`)
-/

public section

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open SessionPrim (sessPrimSpec)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp
  Comp CostedReduction Expr Iface Ops SMTag SMTagDF Sig Ty UniformSamplerTag Var
  atomicFig8Ops atomicSamplers atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec
  extractPtPrfBaseIface fig8SmIface fig8SmIfaceDF)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 liftCompEmpty
  renComp renExpr sessCurveOp sessGroupOp sessPtDecOp sessPtEncOp sessPureOp sessSpqrKemOp
  sessSymOp spqrRecvAtomicC spqrSendAtomicC wk1Comp wk1Expr)
open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted (honestExchangeFailsPolyC
  issue1275FixEsPolyC issue1275ScanStepPolyE sessPureE sessSpqrE swapChunk64StepC swapPairsStep64E)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
  (b64Take48ToB32E findRevHonestIdxE kemOnDeliverPostAtomicE kemTrackDeliverAtomicE listNthOptB)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initSimCAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (boolEqE boolOrE
  bytes2EqLitE ekSideIsAE encRandBvAtomicE honestExchangeFailsAtomicC isHeaderReceivedV1E
  isKeysUnsampledV1E issue1275FixEsC issue1275ScanStepE nextKemCandAtomicC nextKemCoinsAtomicE
  stepKemFailSendAtomicC stepPostKemSendE swapPairsStepE trE_c trE_cand trE_e trE_sendCtr
  trE_sentB trE_st trMk)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfDrawRcOptC
  dfDrawRqC dfHaltedT dfSendStepHaltedC dfStepHaltedC nextKemCandPolyC
  simDeliverForgeFinishHaltedC simDeliverForgeInitHaltedC smRRecvPackEH stepKemFailSendPolyC
  wkTop1CompH classifySmQEH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (fwdAccRrE
  fwdAmbCondE fwdAnswerC fwdEvalCKSC fwdEvictC fwdEvictedE fwdHonestCE fwdHookC fwdInTE fwdMkCE
  fwdNewGuardRejectE fwdNoneOutE fwdOnAcceptC fwdOnAcceptFinishE fwdOrElseOptE fwdProbeC
  fwdRecvDispatchC fwdRecvNewC fwdRecvSameC fwdRefuseE fwdRejOutE fwdResyncC fwdSaltEqE
  fwdScAcceptUpdateE fwdScAmbE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfCorrStepC
  dfIdxPredU32E dfIsSomeE dfNatNeE dfOrE dfPostCorrStateE dfPostSendStateE dfSmRCorrSomeE
  dfSmRNoneE dfSmRSendSomeE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC candK1EntryE
  candK2EntryE candK3EntryE candK4CurE candK4InnerE chainCountStepE chainSeedIterC
  ckCandNatE findSomeOptB getLastOptB gpRecvChains gpRootKey gpSenderChain hmacOneE
  kDecryptAtomicE kDecryptAtomicPE knownSeedBAtomicFastC knownSeedDecryptAtomicFastC
  mkPubInpE mkPubRawAtomicC orElseOptE parseBodyE parseRecvRawAtomicC snapCandFastE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (callSub2C extractHaltedRecvOptE
  isHaltedSendOrChallE liftCoinToFig8C simFig8HaltedFinishC simFig8HaltedInitC
  simFig8HaltedRawStepC simFig8HaltedSendHookC simFig8HaltedStepSendC simFig8RedProgHalted
  simFig8RedProgHaltedReal simHaltedStepDispatchC stepKemFailSendFig8C)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (defaultMcAtomicE eqFig8CAtomicE
  f8Cur f8Gamma f8Id f8Mk f8Root f8Tcur f8VR f8VS fig8ReceiveAtomicE fig8SendStepAtomicE
  fsReceiveAtomicE keptEvalAtomicE keptOfStAtomicE keptRecvAtomicE keptSendAtomicE
  optPtEqAtomicE sameWireFig8AtomicE sanAtAtomicE sanGammaAtomicE sanRSAtomicE
  senderToFreshVrAtomicE sentEvalAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT initSimCE
  initSimMirE keptT keptUnknownE sentEntryT simBaseT simFullT simMirT simRecT snapT)
open CryptoGames.SM (healedByE isSomeE maxAccGet maxAccSet maxN maxOptE minN orE otherE pGet pSet
  posEpoch posEq posIdx posSender posTy sendsInE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (anyChainKeyNoneE eLet
  eMapOpt eraseFirstNatC findChainIdxE getChainDE ghostAcceptC ghostRejectsE
  idKeyAtomLitE liftFig8Expr listGetDConstE listSetAtConstE mAcceptE mAfterCorrFastE mB
  mChall mChallContainsE mComp mCompContainsE mCorrAllowedFastE mCorrs mDeleteE mEpMgmtE mEpoch
  mIdx mInTransitE mInWinE mLeakE mLeaks mMaxAcc mMk mNoBobEpoch0E mNoSpkCorrE mRecordE mSafeChE
  mSafeInjE mSetWin mTL mTrans mTrivialE mWin
  modifyChainAcceptC pkLitE pushChainE
  revealSpkChainsE runFig8WithIds sOpCurve sOpGrp sOpPtDec sOpPtEnc sOpPure sOpSpqr sOpSym
  scBase scKept scMk scSent scSetBase scSnaps srecCt srecPos ssAmb
  ssChains ssHonest ssMir ssMk ssPn ssPq ssSetAmb ssSetMirWin ssStopped ssUnackA takeListE
  toGhostE toGhostRcSomeE toGhostRcsE toGhostScE toGhostTailE unconsB)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (corrBlockedE corrChainsUpdE
  corrNoneReplyE corrSomeOutE simFig8StepCorrBody simFig8StepCorrC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C honestLookupE
  mkCAtomicE noneOutE recvHookOfBranchesC recvNewEvictedE recvNewOfFwdC recvNewRangeBadE
  recvNewSCAmbE recvNewSaltEqE rejOutE wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (evalCKSAtomicC
  fwaC' fwaCi? fwaIsDel fwaPk fwaPq' fwaQ fwaSC fwaW fwhC' fwhCi? fwhHonest fwhIsDel fwhPk fwhPq'
  fwhQ fwhSC fwhToAnsInp fwhW inTransitHonestE isResAcceptedE mkCE onAccBase onAccCi? onAccI
  onAccIsDel onAccM onAccPk onAccPq' onAccQ onAccT onAccW onAcceptPureAtomicC onAnsBase onAnsCi?
  onAnsIsDel onAnsPk onAnsPq' onAnsQ onAnsRes onAnsW onAnswerPureAtomicC poI poLct poPk poPq'
  poT? recvSameBranchAtomicC rsmCi rsmHonest rsmIsDel rsmParsed rsmQ rsmSC rsmW rsyC rsyCi? rsyPk
  rsyPq' rsyQ rsyR rsySC rsyW scUpdateKeptRecv semFwdAnswerAtomicC semFwdHookAtomicC
  semResyncAtomicC ssAcceptUpdate)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (scPostSendAtomicE
  simSendQueryC unpackSendQE)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux chainGenExpr
  ckaRecvExpr ckaSendExpr defaultEExpr fsRecvExpr fsSendExpr lPubOfExpr
  opGrp opPtEncPk opPure opSym optBytesEqExpr pkLitExpr prngUpExpr unitsPowExpr)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftC liftRed withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynExtOps elimDynComp
  elimDynRed instDynComp instDynExpr instDynRed pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynSimDeliverForge dynSimDeliverForgeExt
  dynSimDeliverForge_inst dynSimFig8 dynSimFig8Ext dynSimFig8_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterSessRed
  dynSessPhaseCodecCode mkDynOuterSessRedParams)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileSessAdv
  dropSamplePtC liftSessBaseRed ptStbl sessBaseIface withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_simDeliverForge_eq v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDst outerFB outerHB outerSessTD
  outerSessTS outerSessXF outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfSessQueryCodeAll_opCap
  f8SessQueryCodeAll_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1RelocCap)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (compOpW_renameM exprOpW_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compSQWeight)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (red1HSites red1QSites
  relocTightPolicy sessRelocBudget_tight33)
open Computational.Proofs.WordRAM.Session.TightAdviceSim
  (dynSessionRAMRedsTight_simDeliverForge_tight36 dynSessionRAMRedsTight_simFig8_tight36)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesCore (QueryCodeQHLe
  codecCodeNoQHM_dynSessPhaseCodecCode compOpW_elimDynComp_zero
  compQueries_dropSamplePtC_f8 compQueries_liftC_eq compSQWeight_elimDynComp_eq
  compileRedB_sites_gen dfSessQueryCodeAll_opCap_qhLe extNoQHM_sessSpqrExtCode
  f8SessQueryCodeAll_opCap_qhLe noQHM_atomicSpqrStateSplitTbl noQHM_finishPCN noQHM_handlePCN
  noQHM_initPCN opQInd red1RelocCap_relocTight_of_static_and_sites sampNoQHM_sessBaseSampCode
  sampQInd)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight eWeight exprOpW_renExpr
  compOpW_renComp initKemTrackAtomicE_ew_le sessCW sessEW sessOpMacroLDyn sessOpWCap
  spqrRecvAtomicC_cw_le spqrSendAtomicC_cw_le)

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseSim

/-! ## §1. Exact Query-Count Indicator & `compileDynOuterSessRed` Bridge -/

section SimQueryCore

private def sessOpQInd {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ
  | .inl (.inl (.inl (.inl _))) => 0
  | _ => 1

private def sessSampQInd {ℓ : ℕ} {Pt : Type} [SampleableType Pt] :
    (atomicSamplers ℓ Pt).Samp → ℕ
  | .base .pt => 1
  | _ => 0

private def qE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) : ℕ :=
  exprOpW sessOpQInd e

private def qC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sQ : I.smp.Samp → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t) : ℕ :=
  compOpW sessOpQInd c + compSQWeight sQ (fun _ => 1) c

private def qeHide {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) (ub : ℕ) : ℕ :=
  min (qE e) ub

private def qcHide {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sQ : I.smp.Samp → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t) (ub : ℕ) : ℕ :=
  min (qC sQ c) ub

private theorem qE_eq_hide {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t} {ub : ℕ}
    (h : qE e ≤ ub) : qE e = qeHide e ub :=
  (Nat.min_eq_left h).symm

private theorem qC_eq_hide {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {sQ : I.smp.Samp → ℕ} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t} {ub : ℕ}
    (h : qC sQ c ≤ ub) : qC sQ c = qcHide sQ c ub :=
  (Nat.min_eq_left h).symm

private theorem qeHide_def {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) (ub : ℕ) :
    qeHide e ub = min (qE e) ub := rfl

private theorem qcHide_def {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sQ : I.smp.Samp → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t) (ub : ℕ) :
    qcHide sQ c ub = min (qC sQ c) ub := rfl

private theorem opQInd_sessTblL_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    opQInd (sessTblL ℓ Pt W C K Dh encPt encT decT lam) =
      sessOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) := by
  funext o
  rcases o with (((p | (pe | s)) | g) | (pd | cv)) | sp
  · rfl
  · cases pe; rfl
  · cases s <;> rfl
  · cases g <;> rfl
  · cases pd; rfl
  · cases cv <;> rfl
  · cases sp <;> rfl

private theorem sampQInd_ptStbl_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    sampQInd (ptStbl ℓ Pt W I) = sessSampQInd (ℓ := ℓ) (Pt := Pt) := by
  funext s
  rcases s with _ | _ | (_ | _ | _ | _) <;> rfl

private theorem compSQWeight_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (r : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      compSQWeight sW qW (c.renameM r) = compSQWeight sW qW c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, r, .bind c k | _, _, _, r, .ite _ c k | _, _, _, r, .caseOpt _ c k
  | _, _, _, r, .caseSum _ c k => by
      dsimp only [Comp.renameM, compSQWeight]
      rw [compSQWeight_renameM sW qW _ c, compSQWeight_renameM sW qW _ k]
  | _, _, _, r, .iter _ _ b | _, _, _, r, .findM _ _ b | _, _, _, r, .anyM _ _ b
  | _, _, _, r, .mapM _ _ b | _, _, _, r, .consumeFirstM _ _ b _ | _, _, _, r, .foldM _ _ _ b =>
      compSQWeight_renameM sW qW _ b

private theorem compSQWeight_renComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      compSQWeight sW qW (renComp f c) = compSQWeight sW qW c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, f, .bind c k | _, _, _, f, .ite _ c k | _, _, _, f, .caseOpt _ c k
  | _, _, _, f, .caseSum _ c k => by
      dsimp only [renComp, compSQWeight]
      rw [compSQWeight_renComp sW qW _ c, compSQWeight_renComp sW qW _ k]
  | _, _, _, f, .iter _ _ b | _, _, _, f, .findM _ _ b | _, _, _, f, .anyM _ _ b
  | _, _, _, f, .mapM _ _ b | _, _, _, f, .consumeFirstM _ _ b _ | _, _, _, f, .foldM _ _ _ b =>
      compSQWeight_renComp sW qW _ b

private theorem exprOpW_instDynExpr_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t),
      exprOpW sessOpQInd
          (instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB e) =
        exprOpW (fun o : (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)).Op =>
          match o with | Sum.inl o => sessOpQInd o | Sum.inr _ => 0) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprOpW_instDynExpr_zero idA idB a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b => by
      dsimp only [instDynExpr, exprOpW]
      rw [exprOpW_instDynExpr_zero idA idB a, exprOpW_instDynExpr_zero idA idB b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [instDynExpr, exprOpW]
      rw [exprOpW_instDynExpr_zero idA idB a, exprOpW_instDynExpr_zero idA idB b,
        exprOpW_instDynExpr_zero idA idB c]
  | _, _, .op (Sum.inl o) a => by
      dsimp only [instDynExpr, exprOpW]; rw [exprOpW_instDynExpr_zero idA idB a]
  | _, _, .op (Sum.inr (.idKey isB)) a => by
      have ih := exprOpW_instDynExpr_zero idA idB a
      change 0 + (0 + exprOpW sessOpQInd
        (instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB a)) =
        0 + exprOpW (fun o : (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)).Op =>
          match o with | Sum.inl o => sessOpQInd o | Sum.inr _ => 0) a
      rw [ih]; omega
  | _, _, .op (Sum.inr (.lIds66 odd)) a => by
      have ih := exprOpW_instDynExpr_zero idA idB a
      change 0 + exprOpW sessOpQInd
        (instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB a) =
        0 + exprOpW (fun o : (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)).Op =>
          match o with | Sum.inl o => sessOpQInd o | Sum.inr _ => 0) a
      rw [ih]

private theorem compOpW_instDynComp_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I Γ t),
      compOpW sessOpQInd
          (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB c) =
        compOpW (fun o : (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)).Op =>
          match o with | Sum.inl o => sessOpQInd o | Sum.inr _ => 0) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpW_instDynExpr_zero idA idB e
  | _, _, .bind c k => by
      dsimp only [instDynComp, compOpW]
      rw [compOpW_instDynComp_zero idA idB c, compOpW_instDynComp_zero idA idB k]
  | _, _, .ite e c k | _, _, .caseOpt e c k | _, _, .caseSum e c k => by
      dsimp only [instDynComp, compOpW]
      rw [exprOpW_instDynExpr_zero idA idB e, compOpW_instDynComp_zero idA idB c,
        compOpW_instDynComp_zero idA idB k]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [instDynComp, compOpW]
      rw [exprOpW_instDynExpr_zero idA idB e, compOpW_instDynComp_zero idA idB b]
  | _, _, .consumeFirstM _ l b mk | _, _, .foldM _ l mk b => by
      dsimp only [instDynComp, compOpW]
      rw [exprOpW_instDynExpr_zero idA idB l, exprOpW_instDynExpr_zero idA idB mk,
        compOpW_instDynComp_zero idA idB b]

private theorem compSQWeight_instDynComp_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : Computational.Proofs.WordRAM.Session.DynIdBase.PureOpLift ℓ Pt O)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      compSQWeight sW qW (instDynComp L idA idB c) = compSQWeight sW qW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [instDynComp, compSQWeight]
      rw [compSQWeight_instDynComp_eq L sW qW idA idB c,
        compSQWeight_instDynComp_eq L sW qW idA idB k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compSQWeight_instDynComp_eq L sW qW idA idB b

private theorem compQueries_liftSessBaseRed_elimDyn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool) :
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (elimDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R_ext)
    let RI := instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext
    compQueries RL.init + compQueries RL.handle + compQueries RL.finish =
      qC (I := withAtomicSmp I) sessSampQInd RI.init +
        qC (I := withAtomicSmp I) sessSampQInd RI.handle +
        qC (I := withAtomicSmp I) sessSampQInd RI.finish := by
  have hElimOp : ∀ {Γ t} (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) Γ t),
      compOpW sessOpQInd (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) c) =
        compOpW sessOpQInd
          (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB c) := by
    intro Γ t c
    rw [compOpW_elimDynComp_zero _ _ (fun _ => Nat.zero_add _) (fun _ => Nat.zero_add _),
      compOpW_instDynComp_zero idA idB c]
    congr 1; funext o; cases o <;> rfl
  have hDrop : ∀ {Γ t}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t),
      compQueries (I := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (Fig8Compile.dropSamplePtC
          (J := Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I)
            (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I)
            (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c)
          (Fig8Compile.noSamplePt_liftC W I _ c)) =
      qC (I := withAtomicSmp I) sessSampQInd c := by
    intro Γ t c
    dsimp only [sessBaseIface]
    exact ((compQueries_dropSamplePtC_f8
        (J := Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I)
          (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
        (Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I)
          (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c)
        (Fig8Compile.noSamplePt_liftC W I _ c)).trans
      (compQueries_liftC_eq (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c)).trans (by
      rw [opQInd_sessTblL_eq, sampQInd_ptStbl_eq]
      rfl)
  dsimp only [liftSessBaseRed, liftRed]
  rw [hDrop, hDrop, hDrop]
  dsimp only [elimDynRed, instDynRed, qC, compOpW, compSQWeight, exprOpW, Expr.v0, Expr.v1,
    Expr.v2, Expr.v3]
  simp only [compOpW_renameM, compSQWeight_renameM, hElimOp, compSQWeight_elimDynComp_eq,
    compSQWeight_instDynComp_eq, Nat.zero_add, Nat.add_zero]

private theorem compileDynOuterSessRed_sites_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {L_min : ℕ} (hqc : QueryCodeQHLe L_min qc) (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool) :
    let Tr := compileDynOuterSessRed C K Dh encPt encT decT lam I w hw0 n q
      (atomicSpqrStateSplitTbl ℓ Pt w) qc
      (elimDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R_ext)
    let RI := instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext
    red1QSites Tr ≤
      qC (I := withAtomicSmp I) sessSampQInd RI.init +
        qC (I := withAtomicSmp I) sessSampQInd RI.handle +
        qC (I := withAtomicSmp I) sessSampQInd RI.finish ∧
    red1HSites Tr ≤ red1QSites Tr + 3 := by
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
    (elimDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R_ext)
  let cc := dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerFB ℓ n) (outerSessTD n)
    (outerSessTS ℓ)
  let rc := nativeRC E (sessBaseExtCodeC w hw0 qc) RL cc
    (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF
  have hCC := codecCodeNoQHM_dynSessPhaseCodecCode ℓ Pt w hw0 (outerFB ℓ n) (outerSessTD n)
    (outerSessTS ℓ)
  have hSites := compileRedB_sites_gen 35 w
    (extNoQHM_sessSpqrExtCode ℓ Pt C K Dh encPt encT decT lam w
      (noQHM_atomicSpqrStateSplitTbl ℓ Pt w))
    (sampNoQHM_sessBaseSampCode w hw0) hqc RL rc
    (noQHM_initPCN hCC _ _ _ _ _ _ _ _)
    (noQHM_handlePCN hCC _ _ _ _ _ _ _)
    (noQHM_finishPCN hCC _ _ _ _ _ _ _)
  dsimp only [compileDynOuterSessRed, compileSessAdv, mkDynOuterSessRedParams, sessBaseExtCodeC]
  exact ⟨hSites.1.trans_eq
    (compQueries_liftSessBaseRed_elimDyn C K Dh encPt encT decT lam I idA idB R_ext), hSites.2.1⟩

private theorem mul_qE_le_sessEW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      487816 * qE e ≤ sessEW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
      Nat.zero_le _
  | _, _, .op o a => by
      have iha := mul_qE_le_sessEW a
      have ho : 487816 * sessOpQInd o ≤ 434 * sessOpMacroLDyn o + sessOpWCap o := by
        rcases o with (((p | (pe | s)) | g) | (pd | cv)) | sp
        · dsimp only [sessOpQInd]; omega
        · dsimp only [sessOpQInd, sessOpMacroLDyn]; omega
        · dsimp only [sessOpQInd, sessOpMacroLDyn]; omega
        · dsimp only [sessOpQInd, sessOpMacroLDyn]; omega
        · dsimp only [sessOpQInd, sessOpMacroLDyn]; omega
        · dsimp only [sessOpQInd, sessOpMacroLDyn]; omega
        · cases sp <;> (dsimp only [sessOpQInd, sessOpMacroLDyn]; omega)
      dsimp only [qE, exprOpW, sessEW, eWeight,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen] at iha ⊢
      omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      have iha := mul_qE_le_sessEW a
      dsimp only [qE, exprOpW, sessEW, eWeight,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen] at iha ⊢
      omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b => by
      have iha := mul_qE_le_sessEW a
      have ihb := mul_qE_le_sessEW b
      dsimp only [qE, exprOpW, sessEW, eWeight,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen] at iha ihb ⊢
      omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      have iha := mul_qE_le_sessEW a
      have ihb := mul_qE_le_sessEW b
      have ihc := mul_qE_le_sessEW c
      dsimp only [qE, exprOpW, sessEW, eWeight,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen] at iha ihb ihc ⊢
      omega

private theorem mul_compOpW_le_sessCW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t),
      487816 * compOpW sessOpQInd c ≤ sessCW sW qW c
  | _, _, .ret e => mul_qE_le_sessEW e
  | _, _, .sample _ e | _, _, .query _ e => by
      have he := mul_qE_le_sessEW e
      dsimp only [qE, compOpW, sessCW, cWeight, sessEW, eWeight,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen] at he ⊢
      omega
  | _, _, .bind c k => by
      have hc := mul_compOpW_le_sessCW sW qW c
      have hk := mul_compOpW_le_sessCW sW qW k
      dsimp only [compOpW, sessCW, cWeight,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen] at hc hk ⊢
      omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := mul_qE_le_sessEW b
      have hc := mul_compOpW_le_sessCW sW qW c
      have hd := mul_compOpW_le_sessCW sW qW d
      dsimp only [qE, compOpW, sessCW, cWeight, sessEW, eWeight,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen] at hb hc hd ⊢
      omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := mul_qE_le_sessEW e
      have hb := mul_compOpW_le_sessCW sW qW b
      dsimp only [qE, compOpW, sessCW, cWeight, sessEW, eWeight,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen] at he hb ⊢
      omega
  | _, _, .consumeFirstM _ l b mk | _, _, .foldM _ l mk b => by
      have hl := mul_qE_le_sessEW l
      have hmk := mul_qE_le_sessEW mk
      have hb := mul_compOpW_le_sessCW sW qW b
      dsimp only [qE, compOpW, sessCW, cWeight, sessEW, eWeight,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen] at hl hmk hb ⊢
      omega

private theorem compSQWeight_liftCompEmpty {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (sQ : I'.smp.Samp → ℕ) (qQ : I'.Tag → ℕ) :
    ∀ {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
      {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
      (c : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.zeroPqxdhPrims C K decT encT)
        (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.emptyE2EIface I') Γ t),
      compSQWeight sQ qQ
        (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) c) = 0
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => nomatch s
  | _, _, .query g _ => nomatch g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftCompEmpty, compSQWeight]
      rw [compSQWeight_liftCompEmpty sQ qQ c, compSQWeight_liftCompEmpty sQ qQ k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compSQWeight_liftCompEmpty sQ qQ b

end SimQueryCore

/-! ## §2. Automated `qC` Query-Site Bounds via `Auto.AstMetric` + `auto_ast` -/

section SimQueryHelpers

open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astExprM astCompM opWSpec sqWeightSpec)
open Computational.Proofs.WordRAM.Session.TightAdviceAstBridge (addSpec astCompM_addSpec
  astCompM_renComp astExprM_renExpr compOpW_eq_ast compSQWeight_eq_ast)

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private def qCSpec {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (sQ : I.smp.Samp → ℕ) :
    AstCostSpec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I :=
  addSpec (opWSpec I sessOpQInd) (sqWeightSpec I sQ (fun _ => 1))

omit [SampleableType Pt] in
private theorem qC_eq_ast {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (sQ : I.smp.Samp → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t) :
    qC (I := I) sQ c = astCompM (qCSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I sQ) c := by
  dsimp only [qC, qCSpec]
  rw [compOpW_eq_ast, compSQWeight_eq_ast, ← astCompM_addSpec]

omit [SampleableType Pt] in
private theorem astExprM_liftFig8Expr_q {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sQ : I.smp.Samp → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      astExprM (qCSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I sQ)
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e) =
        astExprM (addSpec (opWSpec (O := ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) I
          (fun o => sessOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Sum.inl (Sum.inl o))))
          (sqWeightSpec (O := ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) I sQ (fun _ => 1))) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      exact congrArg _ (astExprM_liftFig8Expr_q (I := I) sQ a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_q (I := I) sQ a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_q (I := I) sQ a, astExprM_liftFig8Expr_q (I := I) sQ b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_q (I := I) sQ a, astExprM_liftFig8Expr_q (I := I) sQ b,
        astExprM_liftFig8Expr_q (I := I) sQ c]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem astExprM_qC_congrI {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (opQ : O.Op → ℕ) (sQ₁ : I₁.smp.Samp → ℕ) (sQ₂ : I₂.smp.Samp → ℕ) :
    ∀ {Γ t} (e : Expr O Γ t),
      astExprM (addSpec (opWSpec I₁ opQ) (sqWeightSpec I₁ sQ₁ (fun _ => 1))) e =
        astExprM (addSpec (opWSpec I₂ opQ) (sqWeightSpec I₂ sQ₂ (fun _ => 1))) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [astExprM]; exact congrArg _ (astExprM_qC_congrI opQ sQ₁ sQ₂ a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [astExprM]; rw [astExprM_qC_congrI opQ sQ₁ sQ₂ a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM]; rw [astExprM_qC_congrI opQ sQ₁ sQ₂ a, astExprM_qC_congrI opQ sQ₁ sQ₂ b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => by
      dsimp only [astExprM]
      rw [astExprM_qC_congrI opQ sQ₁ sQ₂ a, astExprM_qC_congrI opQ sQ₁ sQ₂ b,
        astExprM_qC_congrI opQ sQ₁ sQ₂ c]; rfl

private theorem astCompM_liftCoinToFig8C_q :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (ReductionDsl.coinOnlyIface ℓ Pt) Γ t),
      astCompM (qCSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (fig8SmIface ℓ Pt) sessSampQInd)
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C c) =
        astCompM (qCSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (ReductionDsl.coinOnlyIface ℓ Pt) sessSampQInd) c
  | _, _, .ret e | _, _, .sample _ e => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM, qCSpec]
      rw [astExprM_qC_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sessOpQInd sessSampQInd sessSampQInd]; rfl
  | _, _, .query g _ => nomatch g
  | _, _, .bind c k => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astCompM_liftCoinToFig8C_q c, astCompM_liftCoinToFig8C_q k]; rfl
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astCompM_liftCoinToFig8C_q c, astCompM_liftCoinToFig8C_q d]
      dsimp only [qCSpec]
      rw [astExprM_qC_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sessOpQInd sessSampQInd sessSampQInd]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astCompM_liftCoinToFig8C_q b]
      dsimp only [qCSpec]
      rw [astExprM_qC_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sessOpQInd sessSampQInd sessSampQInd]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astCompM_liftCoinToFig8C_q p]
      dsimp only [qCSpec]
      rw [astExprM_qC_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sessOpQInd sessSampQInd sessSampQInd l,
        astExprM_qC_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sessOpQInd sessSampQInd sessSampQInd mk]; rfl
  | _, _, .foldM _ l z b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astCompM_liftCoinToFig8C_q b]
      dsimp only [qCSpec]
      rw [astExprM_qC_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sessOpQInd sessSampQInd sessSampQInd l,
        astExprM_qC_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sessOpQInd sessSampQInd sessSampQInd z]; rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem qC_simFig8HaltedInitC_le :
    qC (I := fig8SmIface ℓ Pt) sessSampQInd
      (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 15 := by
  rw [qC_eq_ast]; auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem qC_simFig8HaltedRawStepC_le (idA idB : IdentityKey) (qep q : ℕ) :
    qC (I := fig8SmIface ℓ Pt) sessSampQInd
      (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) ≤ 1150 := by
  dsimp only [simFig8HaltedRawStepC,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew.simFig8RecvNewSpec_of_fwd]
  rw [qC_eq_ast]
  have hRE1 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) =>
    astExprM_renExpr (qCSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) sessSampQInd) f e
  have hRC1 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt) Γ t) =>
    astCompM_renComp (qCSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIface ℓ Pt) sessSampQInd) f c
  have hRE2 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) =>
    astExprM_renExpr (qCSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (ReductionDsl.coinOnlyIface ℓ Pt) sessSampQInd) f e
  have hRC2 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) =>
    astCompM_renComp (qCSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (ReductionDsl.coinOnlyIface ℓ Pt) sessSampQInd) f c
  have hLF := fun {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) =>
    astExprM_liftFig8Expr_q (I := fig8SmIface ℓ Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) sessSampQInd e
  have hLC := fun {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) =>
    astCompM_liftCoinToFig8C_q (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) c
  auto_ast

set_option maxRecDepth 4096 in
private theorem qC_simFig8HaltedFinishC_le :
    qC (I := fig8SmIface ℓ Pt) sessSampQInd
      (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 0 := by
  rw [qC_eq_ast]; auto_ast

/-- **Base Simulator 1/2 (`simFig8`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I` at
`sessRelocBudget_tight33` (`b ≤ 900M`, `l ≤ 1,560k`, `qSites ≤ 1,200`, `hSites ≤ 1,203`,
`relocBits ≤ 1,598.94M ≤ 1,620M`). -/
theorem simFig8_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).simFig8 := by
  have hSt := dynSessionRAMRedsTight_simFig8_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
    hop2PrgParams hop2PrfParams xSFig8
  have hSites := compileDynOuterSessRed_sites_le (n := n) (q := q) C K Dh encPt encT decT lam
    (fig8SmIface ℓ Pt) hw0
    (f8SessQueryCodeAll_opCap w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
    (f8SessQueryCodeAll_opCap_qhLe hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
    defaultIdKey defaultIdKey
    (dynSimFig8Ext (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)
  have hInst := dynSimFig8_inst (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam defaultIdKey
    defaultIdKey qep q
  have hR : instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) defaultIdKey defaultIdKey
      (dynSimFig8Ext (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) =
      simFig8RedProgHaltedReal (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
        (min qep (q + 4)) q := by
    rw [hInst, v1SessionRedsHaltedClamped_simFig8_eq]
    unfold simFig8RedProgHalted
    simp only [hℓ, ↓reduceIte]
  have hInit := qC_simFig8HaltedInitC_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hStep := qC_simFig8HaltedRawStepC_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
    (min qep (q + 4)) q
  have hFin := qC_simFig8HaltedFinishC_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hQ : red1QSites (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8).simFig8 ≤ 1200 := by
    have h1 := hSites.1
    rw [hR] at h1
    dsimp only [simFig8RedProgHaltedReal] at h1
    exact h1.trans (by omega)
  have hH : red1HSites (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8).simFig8 ≤ 1203 :=
    hSites.2.trans (Nat.add_le_add_right hQ 3)
  exact red1RelocCap_relocTight_of_static_and_sites hSt hQ hH (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem qC_simDeliverForgeInitHaltedC_le :
    qC (I := fig8SmIfaceDF ℓ Pt) sessSampQInd
      (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 15 := by
  rw [qC_eq_ast]; auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem qC_dfStepHaltedC_le (idA idB : IdentityKey) (qep q : ℕ) :
    qC (I := fig8SmIfaceDF ℓ Pt) sessSampQInd
      (dfStepHaltedC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) ≤ 1320 := by
  dsimp only [dfStepHaltedC,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr.simDeliverForgeSendCorrSpec]
  rw [qC_eq_ast]
  have hRE1 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) =>
    astExprM_renExpr (qCSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIfaceDF ℓ Pt) sessSampQInd) f e
  have hRC1 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt) Γ t) =>
    astCompM_renComp (qCSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmIfaceDF ℓ Pt) sessSampQInd) f c
  have hLF := fun {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) =>
    astExprM_liftFig8Expr_q (I := fig8SmIfaceDF ℓ Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) sessSampQInd e
  auto_ast

set_option maxRecDepth 4096 in
private theorem qC_simDeliverForgeFinishHaltedC_le :
    qC (I := fig8SmIfaceDF ℓ Pt) sessSampQInd
      (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 0 := by
  rw [qC_eq_ast]; auto_ast

/-- **Base Simulator 2/2 (`simDeliverForge`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`
at `sessRelocBudget_tight33` (`b ≤ 900M`, `l ≤ 1,560k`, `qSites ≤ 1,400`, `hSites ≤ 1,403`,
`relocBits ≤ 1,600.21M ≤ 1,620M`). -/
theorem simDeliverForge_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).simDeliverForge := by
  have hSt := dynSessionRAMRedsTight_simDeliverForge_tight36 hWin hℓ hW hPt C K Dh encPt encT decT
    lam hw0 hop2PrgParams hop2PrfParams xSFig8
  have hSites := compileDynOuterSessRed_sites_le (n := n) (q := q) C K Dh encPt encT decT lam
    (fig8SmIfaceDF ℓ Pt) hw0
    (dfSessQueryCodeAll_opCap w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    (dfSessQueryCodeAll_opCap_qhLe hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    defaultIdKey defaultIdKey
    (dynSimDeliverForgeExt (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)
  have hInst := dynSimDeliverForge_inst (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam defaultIdKey
    defaultIdKey qep q
  have hR : instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) defaultIdKey defaultIdKey
      (dynSimDeliverForgeExt (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) =
      { σ := dfHaltedT ℓ Pt
        init := simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
        handle := dfStepHaltedC (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
          (min qep (q + 4)) q
        finish := simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam } := by
    rw [hInst, v1SessionRedsHaltedClamped_simDeliverForge_eq]
    unfold Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted
      Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.simDeliverForgeRedProgHalted
    simp only [hℓ, ↓reduceDIte]
  have hInit := qC_simDeliverForgeInitHaltedC_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hStep := qC_dfStepHaltedC_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
    (min qep (q + 4)) q
  have hFin := qC_simDeliverForgeFinishHaltedC_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hQ : red1QSites (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8).simDeliverForge ≤ 1400 := by
    have h1 := hSites.1
    rw [hR] at h1
    dsimp only at h1
    exact h1.trans (by omega)
  have hH : red1HSites (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8).simDeliverForge ≤ 1403 :=
    hSites.2.trans (Nat.add_le_add_right hQ 3)
  exact red1RelocCap_relocTight_of_static_and_sites hSt hQ hH (by decide) (by decide)

/-- Combined `2 ^ 33` (`1 GiB`) `RelocTight` bundle for both outer simulator fields
(`simFig8`, `simDeliverForge`) of `dynSessionRAMRedsTight`. -/
theorem dynSimReds_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    let B := sessRelocBudget_tight33
    Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.simFig8 ∧
      Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.simDeliverForge :=
  ⟨simFig8_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0 hop2PrgParams hop2PrfParams xSFig8,
    simDeliverForge_reloc33 hWin hℓ hW hPt C K Dh encPt encT decT lam hw0
      hop2PrgParams hop2PrfParams xSFig8⟩

end SimQueryHelpers

end Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseSim
