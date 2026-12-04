/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in the exported tight static-cap theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap appears in the exported tight static-cap theorems
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost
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
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSessPhaseCodecCaps
import Computational.Proofs.WordRAM.Session.DynSimCaps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.OuterDFRedNodes
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps
import Computational.Proofs.WordRAM.Session.SimDynCodeSums
import Computational.Proofs.WordRAM.Session.SimQCCaps
import Computational.Proofs.WordRAM.Session.SimStaticCaps
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceQC
import Computational.Proofs.WordRAM.Session.TightAdviceSharp
import Computational.Proofs.WordRAM.Session.TightAdviceWeight
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge

/-!
# Tight `2 ^ 36` Static Caps for the Two Outer Simulators (`Session/TightAdviceSim`)

**Not trusted.** Proves sharp `Red1StaticCap 900000000 1560000` (`M1` tier of
`SessChainBudget.tight36`) for both outer simulator fields of `dynSessionRAMRedsTight`:
* `dynSessionRAMRedsTight_simFig8_tight36`
* `dynSessionRAMRedsTight_simDeliverForge_tight36`
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open SessionPrim (sessPrimSpec)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp
  Comp CostedReduction Expr Iface Ops SMTag SMTagDF Sig Ty UniformSamplerTag Var
  atomicFig8Ops atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec extractPtPrfBaseIface
  fig8SmIface fig8SmIfaceDF)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 renComp
  renExpr sessCurveOp sessGroupOp sessPtDecOp sessPtEncOp sessPureOp sessSpqrKemOp sessSymOp
  wk1Comp wk1Expr)
open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted (honestExchangeFailsPolyC
  issue1275FixEsPolyC issue1275ScanStepPolyE sessPureE sessSpqrE swapChunk64StepC swapPairsStep64E)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
  (kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initSimCAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (stepKemFailSendAtomicC)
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
  candK2EntryE candK3EntryE candK4CurE candK4EntryE candK4InnerE chainCountStepE chainSeedIterC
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
  scBase scKept scMk scSent scSetBase scSnaps srecCt srecMsg srecPos ssAmb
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
  ckaInitAExpr ckaRecvExpr ckaSendExpr defaultEExpr fsRecvExpr fsSendExpr lPubOfExpr lamIExpr
  opGrp opPtEncPk opPure opSym optBytesEqExpr pkLitExpr prngUpExpr unitsPowExpr)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftC liftRed withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode asmExtWC
  concreteCompMapCfmCode concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI
  reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey elimDynComp elimDynRed
  instDynComp instDynRed pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynSimDeliverForge dynSimDeliverForgeExt
  dynSimDeliverForge_inst dynSimFig8 dynSimFig8Ext dynSimFig8_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterSessRed
  dynSessPhaseCodecCode mkDynOuterSessRedParams)
open Computational.Proofs.WordRAM.Session.DynSessPhaseCodecCaps (dynSessPhaseCodecCode_desLen_le
  dynSessPhaseCodecCode_serLen_le dynSessPhaseCodecCode_small)
open Computational.Proofs.WordRAM.Session.DynSimCaps (dynSimDeliverForge_redOps_sessSmallHmac
  dynSimFig8_redOps_sessSmallHmac)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileRedB_reSampR compileSessAdv
  dropSamplePtC liftSessBaseRed ptStbl reSampEC sessBaseIface sessPtIface sessReSampFn
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets (Fig8BaseQCCaps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampEC_sessBaseExtCodeC_eq
  sessBaseExtCodeC sessBaseSampCode_L sessBaseSampCode_W)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_reSampC_eq)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (clampQueryCode clampQueryCode_queryW
  compileComp_clampQueryCode_eq compileRedB_clampQueryCode_eq compReq_clampQueryCode_eq
  liftSessBaseRed_queriesIn_small nativeRC_pcCaps sessSmallHmacOpB sessSmallTag)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.OuterDFRedNodes (sessSpqr_compReq_le_nodes_of_req)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDst outerFB outerHB
  outerSessTD outerSessTS outerSessXF outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfSessQueryCodeAll_opCap
  f8SessQueryCodeAll_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps (atomicSpqrStateSplitTbl_bnd)
open Computational.Proofs.WordRAM.Session.SimDynCodeSums (dynSimDeliverForge_lifted_sums
  dynSimFig8_lifted_sums)
open Computational.Proofs.WordRAM.Session.SimQCCaps (qcSimDF_caps qcSimF8_caps)
open Computational.Proofs.WordRAM.Session.SimStaticCaps (outerSess_FB_HB_le)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_simDeliverForge_eq v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (ExtCodeCLBy ExtOpLen QueryLBy
  asmExtCodeC_extCodeCLBy compLen_le_tightCompLen compOpW_liftC_le compOpW_mono compOpW_renameM
  compileRedB_tight_cap liftCompLen liftExprLen pureOpLenTight pureOpWTight
  sessOpLenTight sessOpWTight sessSpqrSplit_extOpLen sessSpqrSplit_extWOp_tight tightCompLen
  tightExprLen
  tightCompLen_liftC_le)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (liftCompLen_renameM macroCompLen macroExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (dfChalTagLen f8ChalTagLen
  sessTbl_postLen6 sessTbl_postOpW0)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (
  dfSessQueryCodeAll_opCap_clamp_queryLBy_sharp elimDynRed_sessBase_sharpWeight_le
  f8SessQueryCodeAll_opCap_clamp_queryLBy_sharp sessBaseTagLenSharp sessGrpTagLenSharp
  sessSpqrTagLenSharp sessSymTagLenSharp sharpCW sharpCW_le_sessCW sharpEW sharpEW_le_sessEW
  sharpEW_sOpCurve sharpEW_sOpGrp sharpEW_sOpPtDec sharpEW_sOpPtEnc sharpEW_sOpPure sharpEW_sOpSpqr
  sharpEW_sOpSym sharpEW_sessCurveOp sharpEW_sessGroupOp sharpEW_sessPtDecOp sharpEW_sessPtEncOp
  sharpEW_sessPureOp sharpEW_sessSpqrKemOp sharpEW_sessSymOp sharpOpMacroLDyn
  sharpOpMacroLDyn_le_sessOpMacroLDyn sharpOpWCap sharpOpWCap_le_sessOpWCap sharpPureOpMacroLDyn
  sharpPureOpWCap sharpSampM sharpSampM_le_sessSampM)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight cWeight_anyM cWeight_bind
  cWeight_caseOpt cWeight_caseSum cWeight_consumeFirstM cWeight_eq_hide cWeight_findM cWeight_foldM
  cWeight_ite cWeight_iter cWeight_mapM cWeight_mono cWeight_query cWeight_renComp cWeight_renameM cWeight_ret
  cWeight_sample cWeight_wk1Comp compOpW_elimDynComp_le_instDyn cwHide cwHide_def eWeight
  eWeight_add eWeight_and eWeight_anyB eWeight_appendL eWeight_bool eWeight_caseOpt eWeight_caseSum
  eWeight_cons eWeight_divK eWeight_eqN eWeight_eq_hide eWeight_findB eWeight_foldrB eWeight_fst
  eWeight_inl eWeight_inr eWeight_ite eWeight_len eWeight_letE eWeight_lt eWeight_mapB
  eWeight_modK eWeight_mulK eWeight_nat eWeight_nil eWeight_none eWeight_not eWeight_op
  eWeight_pair eWeight_renExpr eWeight_renameM eWeight_snd eWeight_some eWeight_sub eWeight_take eWeight_tconst
  eWeight_tget eWeight_tset eWeight_unit eWeight_var eWeight_wk1Expr ewHide ewHide_def
  findRevHonestIdxE_ew_le initKemTrackAtomicE_ew_le kemOnDeliverPostAtomicE_ew_le
  liftCompLen_elimDynComp_le_macro_instDyn liftOpMacroL_sessBase_le liftSampMacroL_ptStbl_le
  pureOpMacroLDyn pureOpWCap sessCW sessEW sessEW_sOpCurve sessEW_sOpGrp sessEW_sOpPtDec
  sessEW_sOpPtEnc sessEW_sOpPure sessEW_sOpSpqr sessEW_sOpSym sessEW_sessCurveOp
  sessEW_sessGroupOp sessEW_sessPtDecOp sessEW_sessPtEncOp sessEW_sessPureOp
  sessEW_sessSpqrKemOp sessEW_sessSymOp sessOpMacroLDyn sessOpWCap sessOpWTight_le_cap sessSampM
  spqrRecvAtomicC_cw_le spqrSendAtomicC_cw_le stepKemFailSendAtomicC_cw_le)

namespace Computational.Proofs.WordRAM.Session.TightAdviceSim

/-! ## §1. Generic Tight Closer for Split-Table Outer Simulators (`M1`) -/

section GenericSim

private theorem compLitW_reSampC' {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compLitW (reSampC f c) = compLitW c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | _ => simp only [reSampC, compLitW, *]

private theorem tightCompLen_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opL : O.Op → ℕ) (sL : ℕ) (qL : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      tightCompLen (I := reSampI I f) opL sL qL (reSampC f c) =
        tightCompLen (I := I) opL sL qL c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, tightCompLen]
      rw [tightCompLen_reSampC_eq f opL sL qL c, tightCompLen_reSampC_eq f opL sL qL k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, tightCompLen]
      have ih := tightCompLen_reSampC_eq f opL sL qL b
      omega

private theorem compOpW_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compOpW opW (reSampC f c) = compOpW opW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, compOpW]
      rw [compOpW_reSampC_eq f opW c, compOpW_reSampC_eq f opW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, compOpW]
      rw [compOpW_reSampC_eq f opW b]

private theorem tightCompLen_dropSamplePtC_f8_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (opL : O.Op → ℕ) (sL : ℕ) (qL : J.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t)
      (h : Computational.Proofs.WordRAM.Session.Fig8Compile.noSamp
        Computational.Proofs.WordRAM.Session.Fig8Compile.isSamplePt c = true),
      tightCompLen opL sL (I := withBaseSmp J) qL (dropSamplePtC c h) =
        tightCompLen opL sL (I := withAtomicSmp J) qL c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s e, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      dsimp only [dropSamplePtC, tightCompLen]
      rw [tightCompLen_dropSamplePtC_f8_eq opL sL qL c (Bool.and_eq_true_iff.mp h).1,
        tightCompLen_dropSamplePtC_f8_eq opL sL qL k (Bool.and_eq_true_iff.mp h).2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      dsimp only [dropSamplePtC, tightCompLen]
      have ih := tightCompLen_dropSamplePtC_f8_eq opL sL qL b h
      omega

private theorem compOpW_dropSamplePtC_f8_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t)
      (h : Computational.Proofs.WordRAM.Session.Fig8Compile.noSamp
        Computational.Proofs.WordRAM.Session.Fig8Compile.isSamplePt c = true),
      compOpW opW (dropSamplePtC c h) = compOpW opW c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s e, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      dsimp only [dropSamplePtC, compOpW]
      rw [compOpW_dropSamplePtC_f8_eq opW c (Bool.and_eq_true_iff.mp h).1,
        compOpW_dropSamplePtC_f8_eq opW k (Bool.and_eq_true_iff.mp h).2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      dsimp only [dropSamplePtC, compOpW]
      rw [compOpW_dropSamplePtC_f8_eq opW b h]

/-- Generic tight static cap for split-table outer session simulators (`simFig8`,
`simDeliverForge`). -/
private theorem compileDynOuterSessRed_split_tight {ℓ w n qep q capB capL M : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (chalLen : I.Tag → ℕ)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy .unit)
      .unit .bool .bool)
    (hSmall : RedOps (fun o => sessSmallHmacOpB o = true) R)
    (hSums :
      let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
      compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧
        compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : QueryLBy
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      (sessBaseTagLenSharp chalLen)
      (Computational.Proofs.WordRAM.Session.Fig8ExtCode.reSampQC
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (clampQueryCode sessSmallTag qc)))
    (hM : 434 * (liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.init +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.handle +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle +
        compOpW (sessOpWTight ℓ) R.finish) ≤ M)
    (hCapL : 7248 + M / 434 ≤ capL)
    (hCapB : 3146838 + M + 210763776 ≤ capB)
    (hMN : M ≤ 10 ^ 12) :
    Red1StaticCap capB capL
      (compileDynOuterSessRed C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q
        (atomicSpqrStateSplitTbl ℓ Pt w) qc R) := by
  let hw0 := pos_of_ramWordWindow hWin
  let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num)
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN512 : 512 ≤ N := by dsimp only [N]; norm_num
  have hPtN : ptBitsOf Pt ≤ N := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ N := by
    have : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
    dsimp only [N]; omega
  have hcap : wordCap w ≤ N := by
    dsimp only [wordCap, N]
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2
    omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
  let R_re := reSampR f RL
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let qcC := clampQueryCode sessSmallTag qc
  let EC_c := reSampEC f (sessBaseExtCodeC w hw0 qcC)
  let cc := dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerFB ℓ n) (outerSessTD n)
    (outerSessTS ℓ)
  let rc := nativeRC E EC_re R_re cc
    (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF
  have hSmL : RedQueriesIn (fun g => sessSmallTag g = true) RL :=
    liftSessBaseRed_queriesIn_small hSmall
  have hSmRe : RedQueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (fun g => sessSmallTag g = true) R_re :=
    ⟨(queriesIn_reSampC f _ RL.init).2 hSmL.init, (queriesIn_reSampC f _ RL.handle).2 hSmL.handle,
      (queriesIn_reSampC f _ RL.finish).2 hSmL.finish⟩
  have hTeq : compileDynOuterSessRed C K Dh encPt encT decT lam I w hw0 n q
      (atomicSpqrStateSplitTbl ℓ Pt w) qc R = compileRedB 35 w E EC_c R_re rc := by
    dsimp only [compileDynOuterSessRed, compileSessAdv, mkDynOuterSessRedParams]
    rw [← nativeRC_reSampR f E (sessBaseExtCodeC w hw0 qc) RL cc
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF]
    rw [← compileRedB_reSampR f 35 w E (sessBaseExtCodeC w hw0 qc) RL rc]
    exact compileRedB_clampQueryCode_eq hw0 sessSmallTag qc E R_re rc hSmRe
  rw [hTeq]
  -- Tight extension-code bounds
  have hEL : ExtOpLen sessOpLenTight E :=
    sessSpqrSplit_extOpLen C K Dh encPt encT decT lam hw64
  have hEW := sessSpqrSplit_extWOp_tight (ℓ := ℓ) C K Dh encPt encT decT lam hw64 hN15 hwN
  have hECW : ExtWC N EC_c := by
    dsimp only [EC_c]
    rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtWC _ _ concreteCompMapCfmCode (by omega)
      (sessBaseSampCode_W hw0 (by omega) hcap hN512)
      (clampQueryCode_queryW sessSmallTag _ hQC.qW)
      (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtCodeCLBy
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      75 (sessBaseTagLenSharp chalLen) EC_c := by
    dsimp only [EC_c]
    rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtCodeC_extCodeCLBy _ _ (sessBaseSampCode_L (by omega) le_rfl) hQLBy
  -- Tight lengths & op widths on `R_re`
  have hPostL := sessTbl_postLen6 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (TEmbed.primL (sessPrimSpec ℓ Pt) W) sessOpLenTight
  have hPostW := sessTbl_postOpW0 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (TEmbed.primL (sessPrimSpec ℓ Pt) W) (sessOpWTight ℓ)
  have hLI : compLen E EC_c R_re.init ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.init := by
    refine (compLen_le_tightCompLen hEL hECL R_re.init).trans ?_
    dsimp only [R_re, RL, reSampR, liftSessBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_f8_eq
      (J := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) _ _)
      (tightCompLen_liftC_le _ (TEmbed.mid (sessPrimSpec ℓ Pt) W) _ _ _ _ _ hPostL R.init)
  have hLS : compLen E EC_c R_re.handle ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.handle := by
    refine (compLen_le_tightCompLen hEL hECL R_re.handle).trans ?_
    dsimp only [R_re, RL, reSampR, liftSessBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_f8_eq
      (J := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) _ _)
      (tightCompLen_liftC_le _ (TEmbed.mid (sessPrimSpec ℓ Pt) W) _ _ _ _ _ hPostL R.handle)
  have hLF : compLen E EC_c R_re.finish ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.finish := by
    refine (compLen_le_tightCompLen hEL hECL R_re.finish).trans ?_
    dsimp only [R_re, RL, reSampR, liftSessBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_f8_eq
      (J := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) _ _)
      (tightCompLen_liftC_le _ (TEmbed.mid (sessPrimSpec ℓ Pt) W) _ _ _ _ _ hPostL R.finish)
  have hWI : compOpW (sessOpWTight ℓ) R_re.init ≤ compOpW (sessOpWTight ℓ) R.init := by
    dsimp only [R_re, RL, reSampR, liftSessBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_f8_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.init
  have hWS : compOpW (sessOpWTight ℓ) R_re.handle ≤ compOpW (sessOpWTight ℓ) R.handle := by
    dsimp only [R_re, RL, reSampR, liftSessBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_f8_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.handle
  have hWF : compOpW (sessOpWTight ℓ) R_re.finish ≤ compOpW (sessOpWTight ℓ) R.finish := by
    dsimp only [R_re, RL, reSampR, liftSessBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_f8_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.finish
  -- Node / litW sums on `R_re`
  have hNodesRe : compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤
      562037024 := by
    have h := hSums.1
    dsimp only at h
    dsimp only [R_re, reSampR]
    rw [compNodes_reSampC_eq, compNodes_reSampC_eq, compNodes_reSampC_eq]
    exact h
  have hLitRe : compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤
      210763776 := by
    have h := hSums.2
    dsimp only at h
    dsimp only [R_re, reSampR]
    rw [compLitW_reSampC', compLitW_reSampC', compLitW_reSampC']
    exact h
  -- `compReq` on clamped EC
  have hTblReq : ∀ o io, atomicSpqrStateSplitTbl ℓ Pt w o = some io → ∀ ra, io.req ra ≤ ra + 32 :=
    fun o io ho ra => ((atomicSpqrStateSplitTbl_bnd (ℓ := ℓ) (Pt := Pt) hw64 hwN).req_le o io ho
      ra).trans (by omega)
  have hReqRe : ∀ {Γ t} (cm : Comp _ _ Γ t), compReq E EC_re cm ≤ 32 * compNodes cm :=
    fun cm => sessSpqr_compReq_le_nodes_of_req hw64 (by decide : 7 ≤ 32)
      (atomicSpqrStateSplitTbl ℓ Pt w) hTblReq qc hQC.qR cm
  have hReqC : ∀ {Γ t} (cm : Comp _ _ Γ t), compReq E EC_c cm ≤ 32 * compNodes cm :=
    fun cm => by rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E cm]; exact hReqRe cm
  -- `pcCaps`
  have hLenI_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E R_re.init hSmRe.init).1
  have hLenH_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E R_re.handle hSmRe.handle).1
  have hLenF_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E R_re.finish hSmRe.finish).1
  obtain ⟨hFB1, hHB⟩ := outerSess_FB_HB_le (qep := qep) (q := q) hWin hℓ hW
  have hDesLe : ∀ t, cc.desLen t ≤ 1200 := fun t =>
    dynSessPhaseCodecCode_desLen_le (ℓ := ℓ) (Pt := Pt) (FB := outerFB ℓ n)
      (tD := outerSessTD n) (tS := outerSessTS ℓ) hw0 t
  have hSerLe : ∀ t, cc.serLen t ≤ 1200 := fun t =>
    dynSessPhaseCodecCode_serLen_le (ℓ := ℓ) (Pt := Pt) (FB := outerFB ℓ n)
      (tD := outerSessTD n) (tS := outerSessTS ℓ) hw0 t
  have hNbig : 1 + 1200 + 5 + M / 434 + 7 + 2 + 1200 ≤ N := by
    have : 1 + 1200 + 5 + 10 ^ 12 / 434 + 7 + 2 + 1200 ≤ 2 ^ 192 := by norm_num
    dsimp only [N]; omega
  have hpc := nativeRC_pcCaps (cP := 2415)
    (FB := outerFB ℓ n) (HB := outerHB ℓ n)
    (dst := outerDst) (xI := outerSessXI ℓ) (xS := outerSessXS ℓ n q) (xF := outerSessXF)
    hN15 E EC_re R_re cc
    (dynSessPhaseCodecCode_small hw0 hwN hN512 hPtN hℓN hFB1)
    (by omega) hHB (by dsimp only [outerDst, N]; norm_num)
    (by have := hDesLe (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy .unit)
        have := hSerLe .unit; omega)
    (by have := hDesLe (e2eSessionCodec ℓ Pt).Q
        have := hSerLe (e2eSessionCodec ℓ Pt).R; omega)
    (by have := hDesLe .bool; have := hSerLe .bool; omega)
    (by have := hDesLe (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy .unit)
        have := hSerLe .unit; rw [hLenI_eq]; change _ + compLen E EC_c _ + 7 + 2 + _ ≤ _; omega)
    (by have := hDesLe (e2eSessionCodec ℓ Pt).Q
        have := hSerLe (e2eSessionCodec ℓ Pt).R; rw [hLenH_eq]; change _ + compLen E EC_c _ + 7 + 2 + _ ≤ _; omega)
    (by have := hDesLe .bool; have := hSerLe .bool; rw [hLenF_eq]; change _ + compLen E EC_c _ + 3 + 2 + _ ≤ _; omega)
  have hReq : rc.init.dst + compReq E EC_c R_re.init ≤ N ∧
      rc.step.dst + compReq E EC_c R_re.handle ≤ N ∧
      rc.fin.dst + compReq E EC_c R_re.finish ≤ N := by
    have hr1 := hReqC R_re.init
    have hr2 := hReqC R_re.handle
    have hr3 := hReqC R_re.finish
    have hBig : outerDst + 32 * 562037024 ≤ 2 ^ 192 := by dsimp only [outerDst]; norm_num
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [rc, nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
         Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
         Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN, N]
       omega)
  have hN193 : N ≤ 2 ^ 193 := by dsimp only [N]; norm_num
  have hFitsN : 2415 + (compLen E EC_c R_re.init + compLen E EC_c R_re.handle +
      compLen E EC_c R_re.finish) + 1 ≤ N := by
    have : 2415 + 10 ^ 12 / 434 + 1 ≤ 2 ^ 192 := by norm_num
    dsimp only [N]; omega
  refine compileRedB_tight_cap (N := N) (cP := 2415)
    (Lbody := compLen E EC_c R_re.init + compLen E EC_c R_re.handle + compLen E EC_c R_re.finish)
    (Wtot := (compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish) +
      (compOpW (sessOpWTight ℓ) R_re.init + compOpW (sessOpWTight ℓ) R_re.handle +
        compOpW (sessOpWTight ℓ) R_re.finish))
    (opW := sessOpWTight ℓ) E EC_c R_re rc
    hN15 hN193 hwN hEW hECW hpc hReq le_rfl le_rfl hFitsN
    (by omega) (by omega)

end GenericSim

/-! ## §2. Automated `sharpCW` Bounds via `Auto.AstMetric` + `auto_ast` -/

section SimWeights

open Computational.Proofs.WordRAM.Session.TightAdviceAstBridge (astCompM_renComp astExprM_renExpr
  cWeightForm_eq_ast)

private def f8QW : SMTag → ℕ
  | .cr => 1724
  | _ => 1124

private def dfQW : SMTagDF → ℕ
  | .cr => 1724
  | .df => 1274
  | _ => 1124

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astExprM astCompM)

omit [SampleableType Pt] in
private theorem astExprM_liftFig8Expr_cw {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      astExprM (TightAdviceAstBridge.cWeightSpec I sharpOpMacroLDyn sharpOpWCap sW qW)
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e) =
        astExprM (TightAdviceAstBridge.cWeightSpec (O := ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) I
          (fun o => sharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Sum.inl (Sum.inl o)))
          (fun o => sharpOpWCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Sum.inl (Sum.inl o)))
          sW qW) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      exact congrArg _ (astExprM_liftFig8Expr_cw (I := I) sW qW a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_cw (I := I) sW qW a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_cw (I := I) sW qW a, astExprM_liftFig8Expr_cw (I := I) sW qW b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.liftFig8Expr, astExprM]
      rw [astExprM_liftFig8Expr_cw (I := I) sW qW a, astExprM_liftFig8Expr_cw (I := I) sW qW b,
        astExprM_liftFig8Expr_cw (I := I) sW qW c]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem astExprM_cw_congrI {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (opM opW : O.Op → ℕ) (sW₁ : I₁.smp.Samp → ℕ) (qW₁ : I₁.Tag → ℕ)
    (sW₂ : I₂.smp.Samp → ℕ) (qW₂ : I₂.Tag → ℕ) :
    ∀ {Γ t} (e : Expr O Γ t),
      astExprM (TightAdviceAstBridge.cWeightSpec I₁ opM opW sW₁ qW₁) e =
        astExprM (TightAdviceAstBridge.cWeightSpec I₂ opM opW sW₂ qW₂) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [astExprM]
      exact congrArg _ (astExprM_cw_congrI opM opW sW₁ qW₁ sW₂ qW₂ a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [astExprM]; rw [astExprM_cw_congrI opM opW sW₁ qW₁ sW₂ qW₂ a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM]
      rw [astExprM_cw_congrI opM opW sW₁ qW₁ sW₂ qW₂ a, astExprM_cw_congrI opM opW sW₁ qW₁ sW₂ qW₂ b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => by
      dsimp only [astExprM]
      rw [astExprM_cw_congrI opM opW sW₁ qW₁ sW₂ qW₂ a, astExprM_cw_congrI opM opW sW₁ qW₁ sW₂ qW₂ b,
        astExprM_cw_congrI opM opW sW₁ qW₁ sW₂ qW₂ c]; rfl

private theorem astCompM_liftCoinToFig8C_cw :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (ReductionDsl.coinOnlyIface ℓ Pt) Γ t),
      astCompM (TightAdviceAstBridge.cWeightSpec (fig8SmIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM f8QW)
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C c) =
        astCompM (TightAdviceAstBridge.cWeightSpec (ReductionDsl.coinOnlyIface ℓ Pt)
          sharpOpMacroLDyn sharpOpWCap sharpSampM Empty.elim) c
  | _, _, .ret e | _, _, .sample _ e => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_cw_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sharpOpMacroLDyn sharpOpWCap sharpSampM f8QW sharpSampM Empty.elim]; rfl
  | _, _, .query g _ => nomatch g
  | _, _, .bind c k => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astCompM_liftCoinToFig8C_cw c, astCompM_liftCoinToFig8C_cw k]; rfl
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_cw_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sharpOpMacroLDyn sharpOpWCap sharpSampM f8QW sharpSampM Empty.elim,
        astCompM_liftCoinToFig8C_cw c, astCompM_liftCoinToFig8C_cw d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_cw_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sharpOpMacroLDyn sharpOpWCap sharpSampM f8QW sharpSampM Empty.elim,
        astCompM_liftCoinToFig8C_cw b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_cw_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sharpOpMacroLDyn sharpOpWCap sharpSampM f8QW sharpSampM Empty.elim l,
        astCompM_liftCoinToFig8C_cw p,
        astExprM_cw_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sharpOpMacroLDyn sharpOpWCap sharpSampM f8QW sharpSampM Empty.elim mk]; rfl
  | _, _, .foldM _ l z b => by
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.liftCoinToFig8C, astCompM]
      rw [astExprM_cw_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sharpOpMacroLDyn sharpOpWCap sharpSampM f8QW sharpSampM Empty.elim l,
        astExprM_cw_congrI (I₁ := fig8SmIface ℓ Pt) (I₂ := ReductionDsl.coinOnlyIface ℓ Pt)
        sharpOpMacroLDyn sharpOpWCap sharpSampM f8QW sharpSampM Empty.elim z,
        astCompM_liftCoinToFig8C_cw b]; rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem simFig8HaltedInitC_cw_le :
    sharpCW sharpSampM f8QW (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤
      8000000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast]
  auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem simFig8HaltedRawStepC_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    sharpCW sharpSampM f8QW (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q) ≤ 605000000 := by
  dsimp only [sharpCW, cWeight, simFig8HaltedRawStepC,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew.simFig8RecvNewSpec_of_fwd]
  rw [cWeightForm_eq_ast]
  have hRE1 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) =>
    astExprM_renExpr (TightAdviceAstBridge.cWeightSpec (fig8SmIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM f8QW) f e
  have hRC1 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt) Γ t) =>
    astCompM_renComp (TightAdviceAstBridge.cWeightSpec (fig8SmIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM f8QW) f c
  have hRE2 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) =>
    astExprM_renExpr (TightAdviceAstBridge.cWeightSpec (ReductionDsl.coinOnlyIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM Empty.elim) f e
  have hRC2 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) =>
    astCompM_renComp (TightAdviceAstBridge.cWeightSpec (ReductionDsl.coinOnlyIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM Empty.elim) f c
  have hLF := fun {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) =>
    astExprM_liftFig8Expr_cw (I := fig8SmIface ℓ Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) sharpSampM f8QW e
  have hLC := fun {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (ReductionDsl.coinOnlyIface ℓ Pt) Γ t) =>
    astCompM_liftCoinToFig8C_cw (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) c
  auto_ast

set_option maxRecDepth 4096 in
private theorem simFig8HaltedFinishC_cw_le :
    sharpCW sharpSampM f8QW (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤
      100000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast]
  auto_ast

/-- **`M1` tight static cap** (`900M` bits, `1,560k` instrs) for `simFig8`. -/
theorem dynSessionRAMRedsTight_simFig8_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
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
    Red1StaticCap 900000000 1560000
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).simFig8 := by
  refine compileDynOuterSessRed_split_tight (qep := qep) (M := 615000000) hWin hℓ hW hPt
    C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) _ f8ChalTagLen _
    (dynSimFig8_redOps_sessSmallHmac C K Dh encPt encT decT lam qep q)
    (dynSimFig8_lifted_sums C K Dh encPt encT decT lam qep q hWin hℓ hW)
    (qcSimF8_caps (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam)
    (f8SessQueryCodeAll_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin)
      (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n))
    ?_ (by norm_num) (by norm_num) (by norm_num)
  have hB := elimDynRed_sessBase_sharpWeight_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hℓ (fig8SmIface ℓ Pt) f8ChalTagLen f8QW
    (fun g => by cases g <;> (dsimp only [f8ChalTagLen, f8QW]; omega))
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
  have hInit := simFig8HaltedInitC_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hStep := simFig8HaltedRawStepC_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
    (min qep (q + 4)) q
  have hFin := simFig8HaltedFinishC_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  refine hB.trans ?_
  rw [hR]
  dsimp only [simFig8RedProgHaltedReal]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem simDeliverForgeInitHaltedC_cw_le :
    sharpCW sharpSampM dfQW
      (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 4500000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast]
  auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem dfStepHaltedC_cw_le (idA idB : IdentityKey) (qep q : ℕ) :
    sharpCW sharpSampM dfQW
      (dfStepHaltedC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) ≤ 668500000 := by
  dsimp only [sharpCW, cWeight, dfStepHaltedC,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr.simDeliverForgeSendCorrSpec]
  rw [cWeightForm_eq_ast]
  have hRE1 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) =>
    astExprM_renExpr (TightAdviceAstBridge.cWeightSpec (fig8SmIfaceDF ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM dfQW) f e
  have hRC1 := fun {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt) Γ t) =>
    astCompM_renComp (TightAdviceAstBridge.cWeightSpec (fig8SmIfaceDF ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM dfQW) f c
  have hLF := fun {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) =>
    astExprM_liftFig8Expr_cw (I := fig8SmIfaceDF ℓ Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) sharpSampM dfQW e
  auto_ast

set_option maxRecDepth 4096 in
private theorem simDeliverForgeFinishHaltedC_cw_le :
    sharpCW sharpSampM dfQW
      (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 100000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast]
  auto_ast

/-- **`M1` tight static cap** (`900M` bits, `1,560k` instrs) for `simDeliverForge`. -/
theorem dynSessionRAMRedsTight_simDeliverForge_tight36 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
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
    Red1StaticCap 900000000 1560000
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).simDeliverForge := by
  refine compileDynOuterSessRed_split_tight (qep := qep) (M := 673500000) hWin hℓ hW hPt
    C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) _ dfChalTagLen _
    (dynSimDeliverForge_redOps_sessSmallHmac C K Dh encPt encT decT lam qep q)
    (dynSimDeliverForge_lifted_sums C K Dh encPt encT decT lam qep q hWin hℓ hW)
    (qcSimDF_caps (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam)
    (dfSessQueryCodeAll_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin)
      (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n))
    ?_ (by norm_num) (by norm_num) (by norm_num)
  have hB := elimDynRed_sessBase_sharpWeight_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hℓ (fig8SmIfaceDF ℓ Pt) dfChalTagLen dfQW
    (fun g => by cases g <;> (dsimp only [dfChalTagLen, dfQW]; omega))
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
  have hInit := simDeliverForgeInitHaltedC_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hStep := dfStepHaltedC_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
    (min qep (q + 4)) q
  have hFin := simDeliverForgeFinishHaltedC_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  refine hB.trans ?_
  rw [hR]
  dsimp only
  omega

end SimWeights

end Computational.Proofs.WordRAM.Session.TightAdviceSim
