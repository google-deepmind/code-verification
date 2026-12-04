/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynIdsBase
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import DynIdOp/dynExtOps/elimDynRed/elimDynRed2 appear in public definitions and theorems
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in public instantiation and evaluation theorems
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase  -- proof-setup: allow-public-import FSHdrTag/routerStTy/fig8CkaOpsShallow/compileFsMultiAtomic/compileFsMultiDFAtomic appear in public Group-4B router definitions and theorems
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import fsPreOpB/fsOpB/fsOpB0/lWireAd66/RedGenOK1 appear in public FS operator and safety theorems
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import fig8UnliftedOpB/sessUnliftedOpB/sessPureOpB/sessFlatTag appear in public Group-4B/5 theorems
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fsChalAnsA/fsSessQueryCode/fig8ChalAnsA/fig8DFChalAnsA appear in public Group-4B/5 RedGenOK1 theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps  -- proof-setup: allow-public-import sessOkOpB/sessSpqrExtCode/dfSessQueryCodeAll/f8SessQueryCodeAll appear in public Group-5 theorems
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted

/-!
# Dynamic-Identity DSL Lifting for FS, MultiFS, and Outer Simulators (`DynIdsFsSim`)

**Not trusted.** Provides the `(idA, idB)`-independent `ReductionDsl` liftings (`...Ext` over
`dynExtOps O` and eliminated `dyn...` over `O` with input `dynInTy rIn = .prod (IdsT ℓ Pt) rIn`)
for all 13 reductions of `v1SessionRedsHaltedClamped` whose bodies reference `(idA, idB)` beyond
`init`:

* **§1 Shared combinators**: `liftStaticRed`, `liftStaticRed2`, structure-eta `castOpsE` /
  `castOpsC` / `castOpsR` / `castOps2R`, `PureMacroBundle` instantiation across `compilePureRed` /
  `compilePureTwoStageRed`, and reverse-instantiation `RedOps` / `Red2Ops` / `RedQueriesIn` /
  `RedQueriesIn2` transfer.
* **§2 Group 4A (8 `FsCostedReds` reductions, `1–8/13`)**: `dynFsPrgRedZero`, `dynFsMultiRed`,
  `dynFsSlotSaltRed`, `dynFsLSaltRed`, `dynFsSlotWireRed`, `dynFsLWireRed`, `dynFsPrgRedAuth`, and
  `dynFsMultiRedAuth`, plus `.signalMsgParse`-free `RedOps fsOpB0`, unconditional 66-byte
  `CompSafeAt … lWireAd66` (and `g.isLeft = true ∧ lWireAd66`), and closed `RedGenOK1 35`
  (`dynFsLWireRedR_gen` and `dynFsLWireRedR_gen_isLeft`) for `dynFsLWireRed`.
* **§3 Group 4B (3 MultiFS router reductions, `9–11/13`)**: exported `routerQueryMacroExt`,
  `compileFsMultiAtomicExt`, `compileFsMultiDFAtomicExt`, and concrete `dynFig8RedFSAuth`,
  `dynBFs`, `dynBFsU` with `.eval`, `totalCost`, lifted `totalQueries`, `RedOps`, and closed
  `RedGenOK1 35` (`RAMMacros.none`, `64 ≤ w ≤ 192`).
* **§4 Group 5 (2 outer simulators, `12–13/13`)**: `dynSimFig8` and `dynSimDeliverForge` with
  `.eval`, `totalCost`, lifted `totalQueries`, `RedOps sessOkOpB`, and
  `RedGenOK1 35` (`dynSimFig8_redGenOK1_of_extraTbl`, `dynSimDeliverForge_redGenOK1_of_extraTbl`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaSMQ ckaSMQDF
  ckaSMR ckaSMRDF ckaSamplers)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey currentVersion
  maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey lAeadR lChainPRG lIdeal lIds)
open CryptoGames.SM.Construction (Header Mode PartyState bucketAuthCfgEC bucketModeHandleDFPaperC
  bucketParPaperAuthCfgEC finishFSMultiE fsMultiCommitC fsMultiDFBucketCommitC
  fsMultiDFBucketFsSendC fsMultiDFBucketHsTy fsMultiDFBucketModeRevealC
  fsMultiDFBucketPaperFsRecvC fsMultiDFBucketPaperModeStartRecvC fsMultiDFBucketPaperStartSendC
  fsMultiDFBucketRedEsTy fsMultiEsTy fsMultiFsRecvC fsMultiFsSendC fsMultiHsTy fsMultiRevealC
  fsMultiStartRecvC fsMultiStartSendC fsMultiVpTy fsaeadMultiHeaderAdIface healEpoch hooksFSMultiC
  hooksFSMultiDFBucketPaperModeC initFSMultiDFBucketPaperEStateC initFSMultiEStateC
  isHonestHdrMultiDFBucketE redFSAuthDFPaperMultiBucketModeProg
  redFSAuthDFPaperMultiBucketModeProgGen redFSAuthDFPaperMultiProg)
open CryptoVerification.E2E (Bytes idsOf paramsV1 v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedClamped_fs v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedRaw_fig8 v1SessionRedsPaper vecU8)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SaltPrfG SlotG WireG)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt evalTwoStage1)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSymOp AtomicUnifBase B BV128 BV256 BV512 Comp
  CostedReduction Env Expr FSAEADTag GameCodec GhostStT IdKey Iface Mid OTCCATag Ops PK PlainT PtT
  SMTag SMTagDF Sig TwoStageCostedReduction Ty U32 U64 UniformSamplerTag Var atomicBaseSamplers
  atomicFig8Ops atomicFsOps atomicPureOps atomicSamplers atomicSessionOps atomicSig bits
  coinOnlyBaseIface derivedMsgKeysT e2eSessionCodec fig8CtT fig8HdrT fig8PubAdT fig8SmCodec
  fig8SmCodecDF fig8SmIface fig8SmIfaceDF fig8StT fsRecvStT fsRrT fsSendStT fsaeadHeaderIface
  fsaeadPubCodec fsaeadPubTargetIface fsaeadRatchetCodec lctT liftRen lpubT recvResultT
  saltPrfTargetIface signalParsedT slotAdT slotOtccaCodec slotOtccaTargetIface smQT smRT
  unifSamplers wireOtccaTargetIface wireSaltCtT wireSignalHdrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness
  fsCostedRedsInst fsLSaltRedAtomic fsLWireRedAtomic fsMultiRedAtomic fsMultiRedAuthAtomic
  fsPrgRedAuthAtomic fsPrgRedZeroAtomic fsSlotSaltRedAtomic fsSlotWireRedAtomic hybBaseTy
  hybOpMacro hybToDen lSaltMacroBundle lWireMacroBundle multiMacroBundle prgZeroMacroBundle
  slotSwMacroBundle swBaseTy swOpMacro swToDen)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle castHandlePre
  castResume compWkTop1 compilePureComp compilePureExpr compilePureRed compilePureTwoStageRed
  mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqPlainExpr eqSaltExpr
  eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 fitPlainExpr idKeyLitExpr
  lHeaderExpr lIdsExpr lPubOfExpr opPtEncPk opPure opSym pkLitExpr saltOfSlotAdExpr
  sampleIdealComp sampleMsgKeyComp)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux dummyTwoStageRed guardRed
  guardTwoStageRed mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed TEmbed.mid guardQ inlRed inlRed2 liftC liftE liftRed liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono exprOpsB
  exprOps_of_exprOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompGen (eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_extOKOn_opB compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode asmExtCodeC
  concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_renameM
  exprOps_renameM queriesIn_liftC queriesIn_liftE red2Ops_inlRed2 red2Ops_liftRed2 redOps_inlRed
  redOps_liftRed)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.SpecG (wireEvalA_bind)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp)
open Computational.Proofs.WordRAM.RamLib.Run (mem_support_obind)
open Computational.Proofs.WordRAM.Session.DynIdBase (DynIdOp IdsT PureOpLift botVar defaultIdKey
  defaultIdOf dynExtOps dynIdKeyE dynInTy dynLIds66E dynLIdsExpr dynPartyIdKeyE elimDynComp
  elimDynComp_cost_le_of_noLIds elimDynExpr elimDynRed elimDynRed2 elimDynRed2_eval1
  elimDynRed2_eval2 elimDynRed2_evalTwoStage1 elimDynRed2_totalCost_le elimDynRed_eval
  elimDynRed_totalCost_le instDynComp instDynComp_liftStaticC instDynComp_renameM instDynExpr
  instDynExpr_liftStaticE instDynExpr_renameM instDynRed instDynRed2 instDynRed2_totalCost
  instDynRed_totalCost liftC_elimDynComp_queries_eq liftRed2_elimDynRed2_totalQueries_eq
  liftRed_elimDynRed_totalQueries_eq liftStaticC liftStaticE mapMidIds noLIdsC noLIdsE
  pureOpLiftFig8 pureOpLiftFs pureOpLiftSession queriesIn_elimDynComp red2Ops_elimDynRed2
  redOps_elimDynRed redQueriesIn2_elimDynRed2 redQueriesIn_elimDynRed ren2 ren3 wkBotVar)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftCoin2 fsLiftRest1 fsLiftRest2
  fsPadIface fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsExtCode (BindQueryVar0 CompSafeAt QueryCodeOKAt
  asmCompileComp_okOn_at compOps_compilePureComp compSafeAt_of_queriesIn compileExpr_sumInl_okOn
  exprOps_compilePureExpr_on fsAdvSampCode fsAdvSampCode_ok35 fsEMF0 fsOpB fsOpB0 fsOpB0_imp_fsOpB
  fsPreOpB fsPreOpB0 lSaltRedR_ops lWireAd66 lWireRedR_ops lWireRedR_ops0 multiRedAuthR_ops
  multiRedR_ops prgRedAuthR_ops prgRedZeroR_ops red2Ops_compilePureTwoStageRed red2Ops_reSampR2
  redOps_compilePureRed redOps_compilePureRed_on redOps_reSampR slotSaltRedR_ops slotWireRedR_ops)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsLiftCoin2R fsSampFn slotOtccaTargetIfaceR
  wireOtccaTargetIfaceR)
open CryptoGames.SM (admissibleLastLeakGuesses isSomeE minN orE pGet pSet posTy sendsInE)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cGsSt cGsTy cRecTy challEC corrDoomE
  corrECPaper corrECShiftedPaper deliverEC deliverForgeEC deliverForgeECGen esTy implECDFPaper
  implECDFShiftedPaperGen implECPaper implECShiftedPaperGen injectEC injectECGen leakDoomE
  modeCfgEC transmitEC vSendC vpTblTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.PRFPRNG (FSHdrTag fsaeadHeaderAdIface prngSMCodec prngSMCodecDF prngSig)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsMultiBucketAuthCommitC
  fsMultiBucketAuthFsRecvC fsMultiBucketAuthFsSendC fsMultiBucketAuthRevealC
  fsMultiBucketAuthStartRecvC fsMultiBucketAuthStartSendC fsMultiBucketHsTy fsMultiBucketRedEsTy
  hooksFSMultiBucketAuthC initFSMultiBucketAuthEStateC isHonestHdrMultiBucketE
  redFSAuthMultiBucketProg)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (redFSAuthDFShiftedDir2PaperMultiProg
  redFSAuthDFShiftedPaperMultiGenProg redFSAuthDFShiftedPaperMultiProg)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle callAdaptR
  callPureMacroAux compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (compileFsDFAtomic fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters ckaToFig8Adapters
  fSortCKA fig8AdaptQ fig8AdaptQDF fig8AdaptR fig8AdaptRDF fig8SplitIn)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro fig8CkaOpsShallow
  fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp
  emptySaltSlotAtomExpr ensureSessInit envFst2 envId1 envSwapFst2 exprWk1 fsMultiPureAuxBundle
  fsMultiSampMacro fsaeadMultiAtomicIface hybSessStTy initHybSessStExpr initRealSessComp
  initRouterStExpr initSlotSessComp liftBaseSamp liftEnv1 liftEnv2 liftEnvFold liftEnvFst
  liftEnvMk3 liftEnvPred2 liftFsCoinComp liftFsExpr liftFsSlotComp liftNoQuerySlotComp
  liftSlotHybStep mapRrWithPubExpr realChStep realCrStep realCsStep realDlStep realEntryTy
  realIjStep realTrStep renEmpty renId1 renId2 renSwap2 renUnit2 routerQueryMacro routerStTy
  runLazyPubSess saltSlotStAtomTy slotChStep slotCrStep slotCsStep slotDlStep slotEntryTy
  slotIjStep slotOtccaImpl slotSessStTy slotTrStep substExpr substNoQueryComp substQueryComp
  substQueryRed toFsTag)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsDFShallowProg
  dummyFsStage2AtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed coinBranchRed
  redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg redFSAuthDFShiftedDir2PaperMultiAtomicProg
  redFSAuthDFShiftedPaperMultiAtomicProg renSkip1 renWk1)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampFig8CostedReds
  clampSessionCostedReductionFamily clampSessionCostedReductions dummyFig8CostedReds
  dummyFig8SmDFRed dummyFig8SmRed)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (clamped_fig8_redFSAuth_redOps)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8ChalAnsA fig8DFChalAnsA
  fig8RedGenOK1_fs fsChalAnsA fsSessQueryCode)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessReSampFn sessReSampWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB sessBaseExtCodeC
  sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij
  fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_B_fs_redOps
  v1SessionRedsHaltedClamped_B_fs_u_redOps v1SessionRedsHaltedClamped_simDeliverForge_eq
  v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.ReductionDsl.Fig8Atomic (ckaRecvExpr ckaSendExpr defaultEExpr fsRecvExpr
  fsSendExpr prngUpExpr)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKit (dfSessQueryCodeAll
  dfSessQueryCodeAll_ok f8SessQueryCodeAll f8SessQueryCodeAll_ok)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB sessRedGenOK1_spqrExtCode
  sessSpqrExtCode v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit
  v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renExpr)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (keptT sentEntryT simBaseT
  simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (findChainIdxE getChainDE
  ghostRejectsE idKeyAtomLitE liftFig8Expr mAfterCorrFastE mCorrAllowedFastE mEpoch mIdx mInWinE
  mNoBobEpoch0E mRecordE mSafeChE mSafeInjE mWin revealSpkChainsE runFig8WithIds sOpPure scBase
  scKept scMk scSent scSnaps ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssStopped ssUnackA
  toGhostE toGhostTailE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap (optBytesLitE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (isZeroPtOptAtomicE kDecOutT
  kDecryptAtomicE kDecryptAtomicPE knownSeedBAtomicFastC knownSeedDecryptAtomicFastC mkPubAtomicC
  orElseOptE parseOutT parseRecvAtomicC toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (defaultMcAtomicE eqFig8CAtomicE
  f8Cur f8Gamma f8Id f8Mk f8Root f8Tcur f8VR f8VS fig8ReceiveAtomicE fig8SendStepAtomicE
  fsReceiveAtomicE keptEvalAtomicE keptOfStAtomicE keptRecvAtomicE keptSendAtomicE sanAtAtomicE
  sanRSAtomicE senderToFreshVrAtomicE sentEvalAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (scPostSendAtomicE simSendQueryC
  unpackSendQE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (corrBlockedE corrChainsUpdE
  corrNoneReplyE corrSomeOutE simFig8StepCorrBody simFig8StepCorrC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (evalCKInpT
  evalCKSAtomicC fwaC' fwaCi? fwaIsDel fwaPk fwaPq' fwaQ fwaSC fwaW fwdAnsInpT fwdHookInpT fwhC'
  fwhCi? fwhHonest fwhIsDel fwhPk fwhPq' fwhQ fwhSC fwhToAnsInp fwhW inTransitHonestE
  isResAcceptedE mkCE onAcceptPureAtomicC onAnswerPureAtomicC poI poLct poPk poPq' poT?
  recvSameBranchAtomicC recvSameInpT resyncInpT rsmCi rsmHonest rsmIsDel rsmParsed rsmQ rsmSC rsmW
  rsyC rsyCi? rsyPk rsyPq' rsyQ rsyR rsySC rsyW scUpdateKeptRecv semFwdAnswerAtomicC
  semFwdHookAtomicC semResyncAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C honestLookupE
  mkCAtomicE noneOutE recvHookInpT recvHookOfBranchesC recvNewEvictedE recvNewInpT recvNewOfFwdC
  recvNewRangeBadE recvNewSCAmbE recvNewSaltEqE recvOutT recvRefuseE rejOutE wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (callSub2C extractHaltedRecvOptE
  haltedSendInpT isHaltedSendOrChallE simFig8HaltedFinishC simFig8HaltedInitC
  simFig8HaltedRawStepC simFig8HaltedSendHookC simFig8HaltedStepSendC simFig8RedProgHalted
  simHaltedStepDispatchC simHaltedT stepKemFailSendFig8C)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle (dfFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfCorrStepC
  dfIdxPredU32E dfIsSomeE dfNatNeE dfOrE dfPostCorrStateE dfPostSendArgT dfPostSendStateE
  dfSendCorrStateT dfSmRCorrSomeE dfSmRNoneE dfSmRSendSomeE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfFwdEvictInT
  dfFwdInT dfRecvInT dfRecvNewInT dfRecvOutT dfRecvSameInT dfStepT fwdAnswerC fwdEvalCKSC
  fwdEvictC fwdEvictedE fwdHonestCE fwdHookC fwdInTE fwdMkCE fwdNewGuardRejectE fwdNoneOutE
  fwdOnAcceptC fwdOrElseOptE fwdProbeC fwdRecvDispatchC fwdRecvNewC fwdRecvSameC fwdRefuseE
  fwdRejOutE fwdResyncC fwdSaltEqE fwdScAcceptUpdateE fwdScAmbE singletonWk)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH
  dfDrawRcOptC dfDrawRqC dfHaltedT dfSendHaltedInpT dfSendStepHaltedC dfStepHaltedC
  simDeliverForgeFinishHaltedC simDeliverForgeInitHaltedC simDeliverForgeRedProgHalted
  smRRecvPackEH stepKemFailSendPolyC wkTop1CompH)

namespace Computational.Proofs.WordRAM.Session.DynIdsFsSim

open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynIdsBase (castCkaC castCkaE castCkaR
  castCkaR_coinBranchRed castCkaR_redFSAuthDFPaperMulti castCkaR_redFSAuthDFPaperMultiBucketMode
  castCkaR_redFSAuthDFShiftedGen castCkaR_redFSAuthMultiBucket castExpr1 castOps2R
  castOps2R_multiRedAuthProg_poly castOps2R_multiRedProg_poly castOps2R_prgRedAuthProg_poly
  castOps2R_prgRedZeroProg_poly castOpsC castOpsC_realChSrc_poly castOpsC_realCsSrc_poly
  castOpsC_realDlSrc_poly castOpsC_realIjSrc_poly castOpsC_realTrSrc_poly castOpsC_slotChSrc_poly
  castOpsC_slotDlSrc_poly castOpsC_slotIjSrc_poly castOpsC_slotTrSrc_poly castOpsE castOpsR
  compilePureAuxComp_castCkaC hybCodEqPoly hybDomEqPoly hybOpMap hybOpsPoly
  instDynComp_substQueryComp instDynRed2_compilePureTwoStageRed instDynRed2_guardTwoStageRed
  instDynRed_compilePureRed instDynRed_liftStaticRed instDynRed_substQueryRed liftStaticRed2
  mkCostedReduction_eq)

/-! ## 1. Shared Combinators -/

section SharedCombinators

/-- Embed a static 1-stage `CostedReduction` over `O` into `dynExtOps O`. -/
@[expose, reducible] def liftStaticRed {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction O I G Cd rIn aIn aOut out) :
    CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out :=
  AutoSessFig8FsDynIdsBase.liftStaticRed R

theorem compOps_of_instDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {P : O.Op → Prop}
    (hUnmk : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (a : Expr O Γ (p.dom ℓ Pt)), ExprOps P (L.mkPure p a) → ExprOps P a)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (h : CompOps P (instDynComp L idA idB c)) :
    CompOps (Sum.elim P (fun _ => True)) c :=
  AutoSessFig8FsDynIdsBase.compOps_of_instDynComp L hUnmk idA idB c h

theorem redOps_elimDynRed_of_inst {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} {P : O.Op → Prop}
    (hPure : ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    (hUnmk : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (a : Expr O Γ (p.dom ℓ Pt)), ExprOps P (L.mkPure p a) → ExprOps P a)
    (idA idB : IdentityKey) {R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out}
    (hInst : RedOps P (instDynRed L idA idB R)) :
    RedOps P (elimDynRed L R) :=
  AutoSessFig8FsDynIdsBase.redOps_elimDynRed_of_inst L hPure hUnmk idA idB hInst

theorem red2Ops_elimDynRed2_of_inst {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} {P : O.Op → Prop}
    (hPure : ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    (hUnmk : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (a : Expr O Γ (p.dom ℓ Pt)), ExprOps P (L.mkPure p a) → ExprOps P a)
    (idA idB : IdentityKey)
    {R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out}
    (hInst : Red2Ops P (instDynRed2 L idA idB R)) :
    Red2Ops P (elimDynRed2 L R) :=
  AutoSessFig8FsDynIdsBase.red2Ops_elimDynRed2_of_inst L hPure hUnmk idA idB hInst

theorem instDynExpr_compilePureExpr {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ O₁' : Ops S₁} (fOp : O₁.Op → O₁'.Op)
    (hDom : ∀ o, O₁.dom o = O₁'.dom (fOp o)) (hCod : ∀ o, O₁.cod o = O₁'.cod (fOp o))
    {O₂ : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O₂) (idA idB : IdentityKey)
    {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (baseTy : S₁.Base → Ty (atomicSig ℓ Pt))
    (toDen : (b : S₁.Base) → S₁.den b → (baseTy b).denote)
    (opM₁ : (o : O₁.Op) → Expr (dynExtOps O₂) [mapTy baseTy (O₁.dom o)] (mapTy baseTy (O₁.cod o)))
    (opM₂ : (o : O₁'.Op) → Expr O₂ [mapTy baseTy (O₁'.dom o)] (mapTy baseTy (O₁'.cod o)))
    (sampM₁ : (s : I₁.smp.Samp) → Comp (dynExtOps O₂) I₂ [mapTy baseTy (I₁.smp.sDom s)] (mapTy baseTy (I₁.smp.sTy s)))
    (sampM₂ : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy baseTy (I₁.smp.sDom s)] (mapTy baseTy (I₁.smp.sTy s)))
    (queryM₁ : (g : I₁.Tag) → Comp (dynExtOps O₂) I₂ [mapTy baseTy (I₁.dom g)] (mapTy baseTy (I₁.cod g)))
    (queryM₂ : (g : I₁.Tag) → Comp O₂ I₂ [mapTy baseTy (I₁.dom g)] (mapTy baseTy (I₁.cod g)))
    (hOp : ∀ o, castExpr1 (congrArg (mapTy baseTy) (hDom o)) (congrArg (mapTy baseTy) (hCod o))
      (instDynExpr L idA idB (opM₁ o)) = opM₂ (fOp o))
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) :
    instDynExpr L idA idB (compilePureExpr ⟨baseTy, toDen, opM₁, sampM₁, queryM₁⟩ e) =
      compilePureExpr ⟨baseTy, toDen, opM₂, sampM₂, queryM₂⟩ (castOpsE fOp hDom hCod e) :=
  AutoSessFig8FsDynIdsBase.instDynExpr_compilePureExpr fOp hDom hCod L idA idB baseTy toDen
    opM₁ opM₂ sampM₁ sampM₂ queryM₁ queryM₂ hOp e

theorem instDynComp_compilePureComp {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ O₁' : Ops S₁} (fOp : O₁.Op → O₁'.Op)
    (hDom : ∀ o, O₁.dom o = O₁'.dom (fOp o)) (hCod : ∀ o, O₁.cod o = O₁'.cod (fOp o))
    {O₂ : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O₂) (idA idB : IdentityKey)
    {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (baseTy : S₁.Base → Ty (atomicSig ℓ Pt))
    (toDen : (b : S₁.Base) → S₁.den b → (baseTy b).denote)
    (opM₁ : (o : O₁.Op) → Expr (dynExtOps O₂) [mapTy baseTy (O₁.dom o)] (mapTy baseTy (O₁.cod o)))
    (opM₂ : (o : O₁'.Op) → Expr O₂ [mapTy baseTy (O₁'.dom o)] (mapTy baseTy (O₁'.cod o)))
    (sampM₁ : (s : I₁.smp.Samp) → Comp (dynExtOps O₂) I₂ [mapTy baseTy (I₁.smp.sDom s)] (mapTy baseTy (I₁.smp.sTy s)))
    (sampM₂ : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy baseTy (I₁.smp.sDom s)] (mapTy baseTy (I₁.smp.sTy s)))
    (queryM₁ : (g : I₁.Tag) → Comp (dynExtOps O₂) I₂ [mapTy baseTy (I₁.dom g)] (mapTy baseTy (I₁.cod g)))
    (queryM₂ : (g : I₁.Tag) → Comp O₂ I₂ [mapTy baseTy (I₁.dom g)] (mapTy baseTy (I₁.cod g)))
    (hOp : ∀ o, castExpr1 (congrArg (mapTy baseTy) (hDom o)) (congrArg (mapTy baseTy) (hCod o))
      (instDynExpr L idA idB (opM₁ o)) = opM₂ (fOp o))
    (hSamp : ∀ s, instDynComp L idA idB (sampM₁ s) = sampM₂ s)
    (hQuery : ∀ g, instDynComp L idA idB (queryM₁ g) = queryM₂ g)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    instDynComp L idA idB (compilePureComp ⟨baseTy, toDen, opM₁, sampM₁, queryM₁⟩ c) =
      compilePureComp ⟨baseTy, toDen, opM₂, sampM₂, queryM₂⟩ (castOpsC fOp hDom hCod c) :=
  AutoSessFig8FsDynIdsBase.instDynComp_compilePureComp fOp hDom hCod L idA idB baseTy toDen
    opM₁ opM₂ sampM₁ sampM₂ queryM₁ queryM₂ hOp hSamp hQuery c

end SharedCombinators

/-! ## 2. Group 4A: Dynamic-Identity `FsCostedReds` (8 Reductions + `lWireRed` Safety) -/

section Group4AFs

variable (ℓ : ℕ) {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicFsOps ℓ Pt C encT
local notation "AOpsExt" => dynExtOps (atomicFsOps ℓ Pt C encT)

/-- Dynamic-identity counterpart of `FsAtomicOps.aeadKEncExpr`. -/
@[expose] def aeadKEncExprExt :
    Expr AOpsExt [.prod derivedMsgKeysT (.prod slotAdT PlainT)] wireSaltCtT :=
  let argT : Ty ASig := .prod derivedMsgKeysT (.prod slotAdT PlainT)
  let Γ₀ : List (Ty ASig) := [argT]
  let Γ₁ : List (Ty ASig) := B 32 :: Γ₀
  let vArg : Expr AOpsExt Γ₀ argT := .var .zero
  let mk := Expr.fst vArg
  let ad := Expr.fst (Expr.snd vArg)
  let hdr := Expr.fst (Expr.snd ad)
  let pub := Expr.snd (Expr.snd ad)
  let ct := liftStaticE (opSym ℓ Pt C encT .aes256CbcEnc
    (.pair (Expr.fst (Expr.fst (Expr.fst (.var .zero))))
      (.pair (Expr.snd (Expr.fst (Expr.fst (.var .zero)))) (Expr.snd (Expr.snd (.var .zero))))))
  let srk : Expr AOpsExt Γ₀ PK := liftStaticE (Expr.caseOpt (Expr.snd (Expr.fst (Expr.snd (Expr.fst (Expr.snd (.var .zero))))))
    (pkLitExpr ℓ Pt C encT dummyKey)
    (opPtEncPk ℓ Pt C encT (.var .zero)))
  let ids : Expr AOpsExt Γ₀ (.prod IdKey IdKey) :=
    Expr.ite (.eqN (.modK 2 (Expr.fst hdr)) (.nat 1))
      (.pair (dynPartyIdKeyE .A) (dynPartyIdKeyE .B))
      (.pair (dynPartyIdKeyE .B) (dynPartyIdKeyE .A))
  let pqClamp := liftStaticE (opPure ℓ Pt C encT (.bytesTake 32)
    (.pair (.nat 96) (Expr.fst (Expr.snd (Expr.snd (Expr.snd (Expr.fst (Expr.snd (.var .zero)))))))))
  let addrsClamp : Expr AOpsExt Γ₀ (.opt (B 32)) :=
    liftStaticE (Expr.caseOpt
      (Expr.snd (Expr.snd (Expr.snd (Expr.snd (Expr.snd (Expr.fst (Expr.snd (.var .zero)))))))) .none
      (.some (opPure ℓ Pt C encT (.bytesTake 32) (.pair (.nat 128) (.var .zero)))))
  let sHdr := Expr.pair (liftStaticE (opPure ℓ Pt C encT (.u8Lit currentVersion) .unit))
    (.pair srk (.pair (liftStaticE (opPure ℓ Pt C encT .u32OfNat (.sub (Expr.fst (Expr.fst (Expr.snd (.var .zero)))) (.nat 1))))
      (Expr.fst pub)))
  let raw := @Expr.op ASig AOpsExt Γ₀ (Sum.inl (Sum.inr (Sum.inr .signalMsgEncode)))
    (.pair sHdr (.pair ct (.pair pqClamp
      (.pair addrsClamp (.pair (Expr.fst ids) (.pair (Expr.snd ids) (Expr.snd mk)))))))
  .letE raw
    (liftStaticE
      (let vRaw : Expr AOps Γ₁ (B 32) := .var .zero
       let vArg1 : Expr AOps Γ₁ argT := .var (.succ .zero)
       let n := Expr.sub (opPure ℓ Pt C encT (.bytesLen 32) vRaw) (.nat 8)
       let ser := opPure ℓ Pt C encT (.bytesTake 32) (.pair n vRaw)
       let tag := opPure ℓ Pt C encT .bytesToU64Le
         (opPure ℓ Pt C encT (.bytesTakeK 32 8)
           (opPure ℓ Pt C encT (.bytesDrop 32) (.pair n vRaw)))
       .pair (.pair ser tag) (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd vArg1)))))

theorem instDynExpr_aeadKEncExprExt (idA idB : IdentityKey) :
    instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (aeadKEncExprExt ℓ C encT) =
      aeadKEncExpr ℓ Pt C encT (idsOf idA idB) := rfl

/-- Dynamic-identity counterpart of `FsAtomicOps.aeadKDecExpr`. -/
@[expose] def aeadKDecExprExt :
    Expr AOpsExt [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] (.opt PlainT) :=
  let argT : Ty ASig := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)
  let Γ₀ : List (Ty ASig) := [argT]
  let Γ₁ : List (Ty ASig) := signalParsedT :: Γ₀
  .caseOpt
    (liftStaticE (opPure ℓ Pt C encT .signalMsgParse
      (opPure ℓ Pt C encT .bytesAppend8
        (.pair (Expr.fst (Expr.fst (Expr.snd (Expr.snd (.var .zero)))))
          (opPure ℓ Pt C encT (.bytesLit 8 (List.replicate 8 0#8)) .unit)))))
    .none
    (let vP : Expr AOpsExt Γ₁ signalParsedT := .var .zero
     let vArg1 : Expr AOpsExt Γ₁ argT := .var (.succ .zero)
     let mk1 := Expr.fst vArg1
     let ad1 := Expr.fst (Expr.snd vArg1)
     let hdr1 := Expr.fst (Expr.snd ad1)
     let ids : Expr AOpsExt Γ₁ (.prod IdKey IdKey) :=
       Expr.ite (.eqN (.modK 2 (Expr.fst hdr1)) (.nat 1))
         (.pair (dynPartyIdKeyE .A) (dynPartyIdKeyE .B))
         (.pair (dynPartyIdKeyE .B) (dynPartyIdKeyE .A))
     let fullWire : Expr AOpsExt Γ₁ (B 32) := liftStaticE (opPure ℓ Pt C encT .bytesAppend8
       (.pair (Expr.fst (Expr.fst (Expr.snd (Expr.snd (.var (.succ .zero))))))
         (opPure ℓ Pt C encT .u64LeBytes
           (Expr.snd (Expr.fst (Expr.snd (Expr.snd (.var (.succ .zero)))))))))
     let macOk := @Expr.op ASig AOpsExt Γ₁ (Sum.inl (Sum.inr (Sum.inr .signalMsgVerifyMac)))
       (.pair fullWire (.pair (Expr.snd (Expr.snd (Expr.snd vP)))
         (.pair (Expr.fst ids) (.pair (Expr.snd ids) (Expr.snd mk1)))))
     let hdrOk : Expr AOpsExt Γ₁ .bool := liftStaticE (eqWireSignalHdrExpr ℓ Pt C encT
       (.pair (Expr.fst (.var .zero)) (Expr.snd (Expr.snd (.var .zero))))
       (lHeaderExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var (.succ .zero))))))
     .ite (.and macOk hdrOk)
       (liftStaticE (opSym ℓ Pt C encT .aes256CbcDec
         (.pair (Expr.fst (Expr.fst (Expr.fst (.var (.succ .zero)))))
           (.pair (Expr.snd (Expr.fst (Expr.fst (.var (.succ .zero)))))
             (Expr.fst (Expr.snd (.var .zero)))))))
       .none)

theorem instDynExpr_aeadKDecExprExt (idA idB : IdentityKey) :
    instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (aeadKDecExprExt ℓ C encT) =
      aeadKDecExpr ℓ Pt C encT (idsOf idA idB) := rfl

/-- Dynamic-identity counterpart of `FsAtomicOps.aeadREncExpr`. -/
@[expose] def aeadREncExprExt :
    Expr AOpsExt [.prod BV256 (.prod slotAdT PlainT)] wireSaltCtT :=
  let argT : Ty ASig := .prod BV256 (.prod slotAdT PlainT)
  let mksT : Ty ASig := .prod BV256 (.prod BV256 (.prod BV128 U32))
  .letE
    (liftStaticE (opSym ℓ Pt C encT .deriveMsgKeys
      (.pair (Expr.fst (.var .zero))
        (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
          (.some (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var .zero)))))))))
    (let vMks : Expr AOpsExt [mksT, argT] mksT := .var .zero
     let vArg1 : Expr AOpsExt [mksT, argT] argT := .var (.succ .zero)
     let mk := Expr.pair (.pair (Expr.fst vMks) (Expr.fst (Expr.snd (Expr.snd vMks))))
       (Expr.fst (Expr.snd vMks))
     .letE (.pair mk (Expr.snd vArg1))
       (Expr.renameM (fun ⦃_⦄ v => match v with | .zero => .zero | .succ w => nomatch w)
         (aeadKEncExprExt ℓ C encT)))

theorem instDynExpr_aeadREncExprExt (idA idB : IdentityKey) :
    instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (aeadREncExprExt ℓ C encT) =
      aeadREncExpr ℓ Pt C encT (idsOf idA idB) := by
  dsimp only [aeadREncExprExt, aeadREncExpr, exprWkTop1, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_renameM, instDynExpr_aeadKEncExprExt]
  congr 2

/-- Dynamic-identity counterpart of `FsAtomicOps.aeadRDecExpr`. -/
@[expose] def aeadRDecExprExt :
    Expr AOpsExt [.prod BV256 (.prod slotAdT wireSaltCtT)] (.opt PlainT) :=
  let argT : Ty ASig := .prod BV256 (.prod slotAdT wireSaltCtT)
  let mksT : Ty ASig := .prod BV256 (.prod BV256 (.prod BV128 U32))
  .ite
    (liftStaticE (opPure ℓ Pt C encT .bv256Eq
      (.pair (Expr.snd (Expr.snd (Expr.snd (.var .zero))))
        (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var .zero)))))))
    (.letE
      (liftStaticE (opSym ℓ Pt C encT .deriveMsgKeys
        (.pair (Expr.fst (.var .zero))
          (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
            (.some (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var .zero)))))))))
      (let vMks : Expr AOpsExt [mksT, argT] mksT := .var .zero
       let vArg1 : Expr AOpsExt [mksT, argT] argT := .var (.succ .zero)
       let mk := Expr.pair (.pair (Expr.fst vMks) (Expr.fst (Expr.snd (Expr.snd vMks))))
         (Expr.fst (Expr.snd vMks))
       .letE (.pair mk (Expr.snd vArg1))
         (Expr.renameM (fun ⦃_⦄ v => match v with | .zero => .zero | .succ w => nomatch w)
           (aeadKDecExprExt ℓ C encT))))
    .none

theorem instDynExpr_aeadRDecExprExt (idA idB : IdentityKey) :
    instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (aeadRDecExprExt ℓ C encT) =
      aeadRDecExpr ℓ Pt C encT (idsOf idA idB) := by
  dsimp only [aeadRDecExprExt, aeadRDecExpr, exprWkTop1, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_renameM,
    instDynExpr_aeadKDecExprExt]
  congr 3

/-! ### Dynamic-identity `PureMacroBundle`s (`prgZero`, `multi`, `slotSw`, `lSalt`, `lWire`) -/

section MacroBundles

variable [DecidableEq Pt]

@[expose, reducible] def hybOpsGen
    (ae : CryptoGames.AEADScheme (BitVec 256)
      (ℕ × (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
      (Plain ℓ) LCt)
    (G : ℕ → PRGScheme (BitVec 256) (BitVec 256 × BitVec 256)) :=
  hybOpsPoly ae G

@[expose, reducible] def hybOpsOf (idOf : Party → IdentityKey) :=
  hybOpsGen (Pt := Pt) ℓ (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F)

@[expose, reducible] def swOpsGen (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf : Party → IdentityKey) :=
  CryptoGames.AEAD.Costed.saltWireOps C codec ℓ encT idOf 1

@[expose, reducible] def swOpsOf (idOf : Party → IdentityKey) :=
  swOpsGen (Pt := Pt) ℓ C encT clampedProtoSignalCodec idOf

@[expose, reducible] def swOpMap :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) →
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) :=
  fun x => x

section CastInstProofs

attribute [local irreducible]
  CryptoGames.Ratchet.LibsignalInst.lIds
  CryptoGames.AEAD.Costed.libsignalAeadKeyIndexedAd
  CryptoGames.Ratchet.LibsignalInst.lAeadK
  CryptoGames.Ratchet.LibsignalInst.lAeadR
  Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec
  Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf

theorem hybDomEqGen
    (ae₁ ae₂ : CryptoGames.AEADScheme (BitVec 256)
      (ℕ × (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
      (Plain ℓ) LCt)
    (G : ℕ → PRGScheme (BitVec 256) (BitVec 256 × BitVec 256))
    (o : Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) :
    (hybOpsGen (Pt := Pt) ℓ ae₁ G).dom o = (hybOpsGen (Pt := Pt) ℓ ae₂ G).dom (hybOpMap o) :=
  hybDomEqPoly ae₁ ae₂ G o

theorem hybCodEqGen
    (ae₁ ae₂ : CryptoGames.AEADScheme (BitVec 256)
      (ℕ × (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
      (Plain ℓ) LCt)
    (G : ℕ → PRGScheme (BitVec 256) (BitVec 256 × BitVec 256))
    (o : Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) :
    (hybOpsGen (Pt := Pt) ℓ ae₁ G).cod o = (hybOpsGen (Pt := Pt) ℓ ae₂ G).cod (hybOpMap o) :=
  hybCodEqPoly ae₁ ae₂ G o

theorem hybDomEq (idOf : Party → IdentityKey) :
    ∀ o : Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp,
      (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).dom o =
        (hybOpsOf (Pt := Pt) ℓ C encT idOf).dom (hybOpMap o) :=
  hybDomEqGen ℓ (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf)
    (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F)

theorem hybCodEq (idOf : Party → IdentityKey) :
    ∀ o : Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp,
      (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).cod o =
        (hybOpsOf (Pt := Pt) ℓ C encT idOf).cod (hybOpMap o) :=
  hybCodEqGen ℓ (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf)
    (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F)

private theorem swDomEqPoly {Pt : Type} [DecidableEq Pt] (ℓ : ℕ) (encT : Pt → PublicKey)
    (aeK₁ aeK₂ : CryptoGames.AEADScheme ((CryptoGames.AEAD.Costed.saltWireSig Pt ℓ).den .msgKey)
      (ℕ × (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
      (Plain ℓ) CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
    (aeR₁ aeR₂ : CryptoGames.AEADScheme (BitVec 256)
      (ℕ × (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
      (Plain ℓ) CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
    (idOf₁ idOf₂ : Party → IdentityKey) (kAEAD : ℕ)
    (o : Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
          Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) :
    (ReductionDsl.Ops.sum
      (CryptoGames.OTCCA.Costed.otccaOps (S := CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)
        (.base .msgKey) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
        (.base .plain) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) aeK₁ kAEAD
        (.base .salt) (fun a => a.2.2.salt))
      (ReductionDsl.Ops.sum
        (CryptoGames.OTCCA.Costed.otccaOps (S := CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)
          (.base .seed) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
          (.base .plain) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) aeR₁ kAEAD
          (.base .salt) (fun a => a.2.2.salt))
        (CryptoGames.AEAD.Costed.wireOps ℓ encT idOf₁))).dom o =
    (ReductionDsl.Ops.sum
      (CryptoGames.OTCCA.Costed.otccaOps (S := CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)
        (.base .msgKey) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
        (.base .plain) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) aeK₂ kAEAD
        (.base .salt) (fun a => a.2.2.salt))
      (ReductionDsl.Ops.sum
        (CryptoGames.OTCCA.Costed.otccaOps (S := CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)
          (.base .seed) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
          (.base .plain) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) aeR₂ kAEAD
          (.base .salt) (fun a => a.2.2.salt))
        (CryptoGames.AEAD.Costed.wireOps ℓ encT idOf₂))).dom (swOpMap o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _)) <;>
    exact Eq.refl _

private theorem swCodEqPoly {Pt : Type} [DecidableEq Pt] (ℓ : ℕ) (encT : Pt → PublicKey)
    (aeK₁ aeK₂ : CryptoGames.AEADScheme ((CryptoGames.AEAD.Costed.saltWireSig Pt ℓ).den .msgKey)
      (ℕ × (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
      (Plain ℓ) CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
    (aeR₁ aeR₂ : CryptoGames.AEADScheme (BitVec 256)
      (ℕ × (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
      (Plain ℓ) CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
    (idOf₁ idOf₂ : Party → IdentityKey) (kAEAD : ℕ)
    (o : Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
          Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) :
    (ReductionDsl.Ops.sum
      (CryptoGames.OTCCA.Costed.otccaOps (S := CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)
        (.base .msgKey) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
        (.base .plain) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) aeK₁ kAEAD
        (.base .salt) (fun a => a.2.2.salt))
      (ReductionDsl.Ops.sum
        (CryptoGames.OTCCA.Costed.otccaOps (S := CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)
          (.base .seed) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
          (.base .plain) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) aeR₁ kAEAD
          (.base .salt) (fun a => a.2.2.salt))
        (CryptoGames.AEAD.Costed.wireOps ℓ encT idOf₁))).cod o =
    (ReductionDsl.Ops.sum
      (CryptoGames.OTCCA.Costed.otccaOps (S := CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)
        (.base .msgKey) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
        (.base .plain) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) aeK₂ kAEAD
        (.base .salt) (fun a => a.2.2.salt))
      (ReductionDsl.Ops.sum
        (CryptoGames.OTCCA.Costed.otccaOps (S := CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)
          (.base .seed) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
          (.base .plain) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) aeR₂ kAEAD
          (.base .salt) (fun a => a.2.2.salt))
        (CryptoGames.AEAD.Costed.wireOps ℓ encT idOf₂))).cod (swOpMap o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _)) <;>
    exact Eq.refl _

theorem swDomEqGen (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey)
    (o : Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
          Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) :
    (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁).dom o =
      (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂).dom (swOpMap o) :=
  swDomEqPoly ℓ encT _ _ _ _ idOf₁ idOf₂ 1 o

theorem swCodEqGen (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey)
    (o : Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
          Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) :
    (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁).cod o =
      (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂).cod (swOpMap o) :=
  swCodEqPoly ℓ encT _ _ _ _ idOf₁ idOf₂ 1 o

theorem swDomEq (idOf : Party → IdentityKey) :
    ∀ o : Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
          Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp),
      (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).dom o =
        (swOpsOf (Pt := Pt) ℓ C encT idOf).dom (swOpMap o) :=
  swDomEqGen ℓ C encT clampedProtoSignalCodec defaultIdOf idOf

theorem swCodEq (idOf : Party → IdentityKey) :
    ∀ o : Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
          Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp),
      (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).cod o =
        (swOpsOf (Pt := Pt) ℓ C encT idOf).cod (swOpMap o) :=
  swCodEqGen ℓ C encT clampedProtoSignalCodec defaultIdOf idOf

@[expose] def hybOpMacroExt :
    (o : (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op) →
    Expr AOpsExt
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).dom o)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).cod o))
  | .inl () => liftStaticE (chainGenExpr ℓ Pt C encT (.snd (.var .zero)))
  | .inr .enc => aeadREncExprExt ℓ C encT
  | .inr .dec => aeadRDecExprExt ℓ C encT
  | .inr .saltOf => .unit
  | .inr .eqAD => liftStaticE (eqFig8PubAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr .eqM => liftStaticE (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr .eqC => liftStaticE (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr .eqSalt => .bool true

private theorem castExpr1_via {S : Sig} {O : Ops S} {a₁ a₂ b₁ b₂ a₀ b₀ : Ty S}
    {ha : a₁ = a₂} {hb : b₁ = b₂}
    {e₁ : Expr O [a₁] b₁} {e₂ : Expr O [a₂] b₂}
    {e₁' e₂' : Expr O [a₀] b₀}
    (h : e₁' = e₂')
    (ha₁ : a₁ = a₀) (ha₂ : a₂ = a₀) (hb₁ : b₁ = b₀) (hb₂ : b₂ = b₀)
    (h₁ : castExpr1 ha₁ hb₁ e₁ = e₁') (h₂ : castExpr1 ha₂ hb₂ e₂ = e₂') :
    castExpr1 ha hb e₁ = e₂ := by
  subst ha₁ ha₂ hb₁ hb₂ h₁ h₂; exact h

theorem instDynExpr_hybOpMacroExt (idA idB : IdentityKey) :
    (o : (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op) →
    castExpr1
        (congrArg (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))) (hybDomEq ℓ C encT (idsOf idA idB) o))
        (congrArg (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))) (hybCodEq ℓ C encT (idsOf idA idB) o))
        (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (hybOpMacroExt ℓ C encT o)) =
      hybOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB) o
  | .inl () => castExpr1_via (a₀ := .prod .nat BV256) (b₀ := .prod BV256 BV256)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (chainGenExpr ℓ Pt C encT (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl
  | .inr .enc => castExpr1_via (instDynExpr_aeadREncExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  | .inr .dec => castExpr1_via (instDynExpr_aeadRDecExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  | .inr .saltOf => castExpr1_via (a₀ := slotAdT) (b₀ := .unit) (rfl : (Expr.unit : Expr AOps [slotAdT] .unit) = .unit)
      rfl rfl rfl rfl rfl rfl
  | .inr .eqAD => castExpr1_via (a₀ := .prod fig8PubAdT fig8PubAdT) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqFig8PubAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl
  | .inr .eqM => castExpr1_via (a₀ := .prod PlainT PlainT) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl
  | .inr .eqC => castExpr1_via (a₀ := .prod wireSaltCtT wireSaltCtT) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl
  | .inr .eqSalt => castExpr1_via (a₀ := .prod .unit .unit) (b₀ := .bool)
      (rfl : (Expr.bool true : Expr AOps [.prod .unit .unit] .bool) = .bool true) rfl rfl rfl rfl rfl rfl

@[expose] def prgZeroMacroBundleExt :
    PureMacroBundle (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) AOpsExt
      (Iface.withSamp
        (Iface.withSamp
          (CryptoGames.PRG.Costed.prgIface
            (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
              (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
          (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      (coinOnlyBaseIface ℓ Pt) where
  baseTy := hybBaseTy
  toDen := hybToDen
  opMacro := hybOpMacroExt ℓ C encT
  sampMacro s := liftStaticC ((prgZeroMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s)
  queryMacro g := liftStaticC ((prgZeroMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).queryMacro g)

@[expose] def multiMacroBundleExt :
    PureMacroBundle (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) AOpsExt
      (Iface.withSamp
        (CryptoGames.OTCCA.Costed.otccaIface
          (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
            (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
          (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      (slotOtccaTargetIface ℓ Pt) where
  baseTy := hybBaseTy
  toDen := hybToDen
  opMacro := hybOpMacroExt ℓ C encT
  sampMacro s := liftStaticC ((multiMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s)
  queryMacro g := liftStaticC ((multiMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).queryMacro g)

@[expose] def swOpMacroExt :
    (o : (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op) →
    Expr AOpsExt
      [mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) ((swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).dom o)]
      (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) ((swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).cod o))
  | .inl .enc => aeadKEncExprExt ℓ C encT
  | .inl .dec => aeadKDecExprExt ℓ C encT
  | .inl .saltOf => liftStaticE (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))
  | .inl .eqAD => liftStaticE (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inl .eqM => liftStaticE (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inl .eqC => liftStaticE (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inl .eqSalt => liftStaticE (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inl .enc) => aeadREncExprExt ℓ C encT
  | .inr (.inl .dec) => aeadRDecExprExt ℓ C encT
  | .inr (.inl .saltOf) => liftStaticE (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))
  | .inr (.inl .eqAD) => liftStaticE (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inl .eqM) => liftStaticE (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inl .eqC) => liftStaticE (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inl .eqSalt) => liftStaticE (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inr .idsOf) => dynLIdsExpr (.fst (.fst (.snd (.var .zero))))
  | .inr (.inr .hdrOf) => liftStaticE (lHeaderExpr ℓ Pt C encT (.var .zero))
  | .inr (.inr .eqHdr) => liftStaticE (eqWireSignalHdrExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inr .fitPlainOp) => liftStaticE (fitPlainExpr ℓ Pt C encT (.var .zero))

private theorem instDynExpr_swOpMacroExt_inl (idA idB : IdentityKey) :
    (o : Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) →
    castExpr1
        (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ))) (swDomEq ℓ C encT (idsOf idA idB) (.inl o)))
        (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ))) (swCodEq ℓ C encT (idsOf idA idB) (.inl o)))
        (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (swOpMacroExt ℓ C encT (.inl o))) =
      swOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB) (.inl o)
  | .enc => castExpr1_via (instDynExpr_aeadKEncExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  | .dec => castExpr1_via (instDynExpr_aeadKDecExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  | .saltOf => castExpr1_via (a₀ := slotAdT) (b₀ := BV256)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
      rfl rfl rfl rfl rfl rfl
  | .eqAD => castExpr1_via (a₀ := .prod slotAdT slotAdT) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl
  | .eqM => castExpr1_via (a₀ := .prod PlainT PlainT) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl
  | .eqC => castExpr1_via (a₀ := .prod wireSaltCtT wireSaltCtT) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl
  | .eqSalt => castExpr1_via (a₀ := .prod BV256 BV256) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl

private theorem instDynExpr_swOpMacroExt_inr_inl (idA idB : IdentityKey) :
    (o : Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) →
    castExpr1
        (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)))
          (swDomEq ℓ C encT (idsOf idA idB) (.inr (.inl o))))
        (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)))
          (swCodEq ℓ C encT (idsOf idA idB) (.inr (.inl o))))
        (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (swOpMacroExt ℓ C encT (.inr (.inl o)))) =
      swOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB) (.inr (.inl o))
  | .enc => castExpr1_via (instDynExpr_aeadREncExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  | .dec => castExpr1_via (instDynExpr_aeadRDecExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  | .saltOf => castExpr1_via (a₀ := slotAdT) (b₀ := BV256)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
      rfl rfl rfl rfl rfl rfl
  | .eqAD => castExpr1_via (a₀ := .prod slotAdT slotAdT) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl
  | .eqM => castExpr1_via (a₀ := .prod PlainT PlainT) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl
  | .eqC => castExpr1_via (a₀ := .prod wireSaltCtT wireSaltCtT) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl
  | .eqSalt => castExpr1_via (a₀ := .prod BV256 BV256) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl

private theorem instDynExpr_swOpMacroExt_inr_inr (idA idB : IdentityKey) :
    (o : Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp) →
    castExpr1
        (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)))
          (swDomEq ℓ C encT (idsOf idA idB) (.inr (.inr o))))
        (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)))
          (swCodEq ℓ C encT (idsOf idA idB) (.inr (.inr o))))
        (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (swOpMacroExt ℓ C encT (.inr (.inr o)))) =
      swOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB) (.inr (.inr o))
  | .idsOf => castExpr1_via (a₀ := slotAdT) (b₀ := B 66)
      (rfl : instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (dynLIdsExpr (Γ := [slotAdT]) (.fst (.fst (.snd (.var .zero))))) =
        lIdsExpr ℓ Pt C encT (idsOf idA idB) (.fst (.fst (.snd (.var .zero)))))
      rfl rfl rfl rfl rfl rfl
  | .hdrOf => castExpr1_via (a₀ := slotAdT) (b₀ := wireSignalHdrT)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (lHeaderExpr ℓ Pt C encT (.var .zero)))
      rfl rfl rfl rfl rfl rfl
  | .eqHdr => castExpr1_via (a₀ := .prod wireSignalHdrT wireSignalHdrT) (b₀ := .bool)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (eqWireSignalHdrExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      rfl rfl rfl rfl rfl rfl
  | .fitPlainOp => castExpr1_via (a₀ := B 32) (b₀ := PlainT)
      (instDynExpr_liftStaticE (pureOpLiftFs ℓ Pt C encT) idA idB (fitPlainExpr ℓ Pt C encT (.var .zero)))
      rfl rfl rfl rfl rfl rfl

theorem instDynExpr_swOpMacroExt (idA idB : IdentityKey) :
    ∀ o : (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op,
    castExpr1
        (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ))) (swDomEq ℓ C encT (idsOf idA idB) o))
        (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ))) (swCodEq ℓ C encT (idsOf idA idB) o))
        (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (swOpMacroExt ℓ C encT o)) =
      swOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB) o :=
  @Sum.rec _ _
    (fun o =>
      castExpr1
          (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ))) (swDomEq ℓ C encT (idsOf idA idB) o))
          (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ))) (swCodEq ℓ C encT (idsOf idA idB) o))
          (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (swOpMacroExt ℓ C encT o)) =
        swOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB) o)
    (instDynExpr_swOpMacroExt_inl ℓ C encT idA idB)
    (@Sum.rec _ _
      (fun o =>
        castExpr1
            (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)))
              (swDomEq ℓ C encT (idsOf idA idB) (.inr o)))
            (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)))
              (swCodEq ℓ C encT (idsOf idA idB) (.inr o)))
            (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB (swOpMacroExt ℓ C encT (.inr o))) =
          swOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB) (.inr o))
      (instDynExpr_swOpMacroExt_inr_inl ℓ C encT idA idB)
      (instDynExpr_swOpMacroExt_inr_inr ℓ C encT idA idB))

@[expose] def slotSwMacroBundleExt :
    PureMacroBundle (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) AOpsExt
      (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slotOtccaTargetIface ℓ Pt) where
  baseTy := swBaseTy
  toDen := swToDen
  opMacro := swOpMacroExt ℓ C encT
  sampMacro s := liftStaticC ((slotSwMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s)
  queryMacro g := liftStaticC ((slotSwMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).queryMacro g)

@[expose] def lSaltMacroBundleExt :
    PureMacroBundle (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) AOpsExt
      (CryptoGames.AEAD.Costed.saltRedIface C clampedProtoSignalCodec ℓ encT 1)
      (saltPrfTargetIface ℓ Pt) where
  baseTy := swBaseTy
  toDen := swToDen
  opMacro := swOpMacroExt ℓ C encT
  sampMacro s := liftStaticC ((lSaltMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s)
  queryMacro g := liftStaticC ((lSaltMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).queryMacro g)

@[expose] def lWireMacroBundleExt :
    PureMacroBundle (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) AOpsExt
      (CryptoGames.AEAD.Costed.wireRedIface Pt ℓ)
      (wireOtccaTargetIface ℓ Pt) where
  baseTy := swBaseTy
  toDen := swToDen
  opMacro := swOpMacroExt ℓ C encT
  sampMacro s := liftStaticC ((lWireMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s)
  queryMacro g := liftStaticC ((lWireMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).queryMacro g)

/-! ### Group 4A `...Ext` and `dyn...` Definitions (8 Reductions) -/

@[expose] def fsPrgRedZeroAtomicExt (qR j : ℕ) :
    TwoStageCostedReduction AOpsExt (coinOnlyBaseIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
  compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (prgZeroMacroBundleExt ℓ C encT)
    (CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg
      (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps j)

@[expose] def fsMultiRedAtomicExt (qR : ℕ) (la : Bool) :
    TwoStageCostedReduction AOpsExt (slotOtccaTargetIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
  compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (multiMacroBundleExt ℓ C encT)
    (CryptoGames.FSAEAD.Thm5.Costed.multiRedProg
      (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1
      qR maxForwardJumps (if la then qR + (maxForwardJumps + 1) else qR) la)

@[expose] def fsPrgRedAuthAtomicExt (qR j : ℕ) :
    TwoStageCostedReduction AOpsExt (coinOnlyBaseIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
  compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (prgZeroMacroBundleExt ℓ C encT)
    (CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg
      (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps j)

@[expose] def fsMultiRedAuthAtomicExt (qR : ℕ) (la : Bool) :
    TwoStageCostedReduction AOpsExt (slotOtccaTargetIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
  compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (multiMacroBundleExt ℓ C encT)
    (CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg
      (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1
      qR maxForwardJumps (if la then qR + (maxForwardJumps + 1) else qR) la)

@[expose] def fsSlotSaltRedAtomicExt (qR j : ℕ) :=
  compilePureRed (slotOtccaCodec ℓ Pt) (slotSwMacroBundleExt ℓ C encT)
    (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltRedProg
      C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
      (if CryptoGames.FSAEAD.Thm5.isLookaheadHop j then qR + (maxForwardJumps + 1) else qR)
      (j / 2) qR)

@[expose] def fsLSaltRedAtomicExt :=
  compilePureRed (slotOtccaCodec ℓ Pt) (lSaltMacroBundleExt ℓ C encT)
    (CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg
      C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1)

@[expose] def fsSlotWireRedAtomicExt (qR j : ℕ) :=
  compilePureRed (slotOtccaCodec ℓ Pt) (slotSwMacroBundleExt ℓ C encT)
    (CryptoGames.Ratchet.LibsignalInst.Costed.slotWireRedProg
      C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (j / 2) qR)

@[expose] def fsLWireRedAtomicExt (qR : ℕ) :=
  compilePureRed (slotOtccaCodec ℓ Pt) (lWireMacroBundleExt ℓ C encT)
    (CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg
      C clampedProtoSignalCodec ℓ encT defaultIdOf 1 0 qR)

/-- **1. `dynFsPrgRedZeroExt` & `dynFsPrgRedZero`.** -/
@[expose] def dynFsPrgRedZeroExt (qR j : ℕ) :
    TwoStageCostedReduction AOpsExt (coinOnlyBaseIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
  guardTwoStageRed (ℓ < 10 ^ 6 ∧ j ≤ 2 * (qR + maxForwardJumps + 1))
    (fsPrgRedZeroAtomicExt (Pt := Pt) ℓ C encT qR j) .unit (.inl .none) .unit (.bool false)

@[expose, reducible] def dynFsPrgRedZero (qR j : ℕ) :=
  elimDynRed2 (pureOpLiftFs ℓ Pt C encT) (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR j)

/-- **2. `dynFsMultiRedExt` & `dynFsMultiRed`.** -/
@[expose] def dynFsMultiRedExt (qR : ℕ) (la : Bool) :
    TwoStageCostedReduction AOpsExt (slotOtccaTargetIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
  guardTwoStageRed (ℓ < 10 ^ 6)
    (fsMultiRedAtomicExt (Pt := Pt) ℓ C encT qR la) .unit (.inl .none) .unit (.bool false)

@[expose, reducible] def dynFsMultiRed (qR : ℕ) (la : Bool) :=
  elimDynRed2 (pureOpLiftFs ℓ Pt C encT) (dynFsMultiRedExt (Pt := Pt) ℓ C encT qR la)

/-- **3. `dynFsSlotSaltRedExt` & `dynFsSlotSaltRed`.** -/
@[expose] def dynFsSlotSaltRedExt (qR j : ℕ) :=
  if ℓ < 10 ^ 6 ∧ j ≤ 2 * (qR + maxForwardJumps + 1) then
    fsSlotSaltRedAtomicExt (Pt := Pt) ℓ C encT qR j
  else
    liftStaticRed ((fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).slotSaltRed j)

@[expose, reducible] def dynFsSlotSaltRed (qR j : ℕ) :=
  elimDynRed (pureOpLiftFs ℓ Pt C encT) (dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT qR j)

/-- **4. `dynFsLSaltRedExt` & `dynFsLSaltRed`.** -/
@[expose] def dynFsLSaltRedExt :=
  if ℓ < 10 ^ 6 then
    fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT
  else
    liftStaticRed (fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).lSaltRed

@[expose, reducible] def dynFsLSaltRed :=
  elimDynRed (pureOpLiftFs ℓ Pt C encT) (dynFsLSaltRedExt (Pt := Pt) ℓ C encT)

/-- **5. `dynFsSlotWireRedExt` & `dynFsSlotWireRed`.** -/
@[expose] def dynFsSlotWireRedExt (qR j : ℕ) :=
  if ℓ < 10 ^ 6 ∧ j ≤ 2 * (qR + maxForwardJumps + 1) then
    fsSlotWireRedAtomicExt (Pt := Pt) ℓ C encT qR j
  else
    liftStaticRed ((fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).slotWireRed j)

@[expose, reducible] def dynFsSlotWireRed (qR j : ℕ) :=
  elimDynRed (pureOpLiftFs ℓ Pt C encT) (dynFsSlotWireRedExt (Pt := Pt) ℓ C encT qR j)

/-- **6. `dynFsLWireRedExt` & `dynFsLWireRed`.** -/
@[expose] def dynFsLWireRedExt (qR : ℕ) :=
  if ℓ < 10 ^ 6 then
    fsLWireRedAtomicExt (Pt := Pt) ℓ C encT qR
  else
    liftStaticRed (fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).lWireRed

@[expose, reducible] def dynFsLWireRed (qR : ℕ) :=
  elimDynRed (pureOpLiftFs ℓ Pt C encT) (dynFsLWireRedExt (Pt := Pt) ℓ C encT qR)

/-- **7. `dynFsPrgRedAuthExt` & `dynFsPrgRedAuth`.** -/
@[expose] def dynFsPrgRedAuthExt (qR j : ℕ) :
    TwoStageCostedReduction AOpsExt (coinOnlyBaseIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
  guardTwoStageRed (ℓ < 10 ^ 6 ∧ j ≤ 2 * (qR + maxForwardJumps + 1))
    (fsPrgRedAuthAtomicExt (Pt := Pt) ℓ C encT qR j) .unit (.inl .none) .unit (.bool false)

@[expose, reducible] def dynFsPrgRedAuth (qR j : ℕ) :=
  elimDynRed2 (pureOpLiftFs ℓ Pt C encT) (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR j)

/-- **8. `dynFsMultiRedAuthExt` & `dynFsMultiRedAuth`.** -/
@[expose] def dynFsMultiRedAuthExt (qR : ℕ) (la : Bool) :
    TwoStageCostedReduction AOpsExt (slotOtccaTargetIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
  guardTwoStageRed (ℓ < 10 ^ 6)
    (fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT qR la) .unit (.inl .none) .unit (.bool false)

@[expose, reducible] def dynFsMultiRedAuth (qR : ℕ) (la : Bool) :=
  elimDynRed2 (pureOpLiftFs ℓ Pt C encT) (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qR la)

/-! ### Shallow `castOpsR` / `castOps2R` identities and `...Ext_inst` theorems -/

private theorem castOpsE_op_via {S : Sig} (O₁ O₂ : Ops S)
    {fOp : O₁.Op → O₂.Op} {hDom : ∀ o, O₁.dom o = O₂.dom (fOp o)}
    {hCod : ∀ o, O₁.cod o = O₂.cod (fOp o)}
    {Γ : List (Ty S)} {o : O₁.Op} (a₀ b₀ : Ty S)
    {e₁ : Expr O₁ Γ a₀} {e₂ : Expr O₂ Γ a₀}
    (h : castOpsE fOp hDom hCod e₁ = e₂)
    (ha₁ : O₁.dom o = a₀) (ha₂ : O₂.dom (fOp o) = a₀)
    (hb₁ : O₁.cod o = b₀) (hb₂ : O₂.cod (fOp o) = b₀)
    {x₁ : Expr O₁ Γ b₀} {x₂ : Expr O₂ Γ b₀}
    (hx₁ : hb₁ ▸ Expr.op o (ha₁.symm ▸ e₁) = x₁)
    (hx₂ : hb₂ ▸ Expr.op (fOp o) (ha₂.symm ▸ e₂) = x₂) :
    castOpsE fOp hDom hCod x₁ = x₂ := by
  subst hx₁ hx₂ h
  have hcast : ∀ {a₁ a₂ b₁ b₂ : Ty S} (ha₁ : a₁ = a₀) (ha₂ : a₂ = a₀)
      (hb₁ : b₁ = b₀) (hb₂ : b₂ = b₀) (hd : a₁ = a₂) (hc : b₁ = b₂)
      (op₁ : Expr O₁ Γ a₁ → Expr O₁ Γ b₁) (op₂ : Expr O₂ Γ a₂ → Expr O₂ Γ b₂)
      (f : ∀ {t}, Expr O₁ Γ t → Expr O₂ Γ t)
      (hf : ∀ e, f (op₁ e) = hc.symm ▸ op₂ (hd ▸ f e)),
      f (hb₁ ▸ op₁ (ha₁.symm ▸ e₁)) = hb₂ ▸ op₂ (ha₂.symm ▸ f e₁) := by
    rintro _ _ _ _ rfl rfl rfl rfl hd hc _ _ _ hf
    cases hd; cases hc; exact hf e₁
  exact hcast ha₁ ha₂ hb₁ hb₂ (hDom o) (hCod o) (Expr.op o) (Expr.op (fOp o))
    (castOpsE fOp hDom hCod) (fun _ => rfl)

section CastSwOpsProofs

section CastSwOpsSimp
variable (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
  (idOf₁ idOf₂ : Party → IdentityKey)

local notation "cE" => castOpsE (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
  (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂) swOpMap
  (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)

local notation "SW₁" => CryptoGames.AEAD.Costed.saltWireOps C codec ℓ encT idOf₁ 1
local notation "SW₂" => CryptoGames.AEAD.Costed.saltWireOps C codec ℓ encT idOf₂ 1

private theorem cE_var {Γ t} (v : Var Γ t) : cE (.var v : Expr SW₁ Γ t) = (.var v : Expr SW₂ Γ t) := rfl
private theorem cE_unit {Γ} : cE (.unit : Expr SW₁ Γ .unit) = (.unit : Expr SW₂ Γ .unit) := rfl
private theorem cE_bool {Γ} (b : Bool) : cE (.bool b : Expr SW₁ Γ .bool) = (.bool b : Expr SW₂ Γ .bool) := rfl
private theorem cE_nat {Γ} (n : ℕ) : cE (.nat n : Expr SW₁ Γ .nat) = (.nat n : Expr SW₂ Γ .nat) := rfl
private theorem cE_add {Γ} (a b : Expr SW₁ Γ .nat) : cE (.add a b) = (.add (cE a) (cE b) : Expr SW₂ Γ .nat) := rfl
private theorem cE_sub {Γ} (a b : Expr SW₁ Γ .nat) : cE (.sub a b) = (.sub (cE a) (cE b) : Expr SW₂ Γ .nat) := rfl
private theorem cE_lt {Γ} (a b : Expr SW₁ Γ .nat) : cE (.lt a b) = (.lt (cE a) (cE b) : Expr SW₂ Γ .bool) := rfl
private theorem cE_eqN {Γ} (a b : Expr SW₁ Γ .nat) : cE (.eqN a b) = (.eqN (cE a) (cE b) : Expr SW₂ Γ .bool) := rfl
private theorem cE_not {Γ} (a : Expr SW₁ Γ .bool) : cE (.not a) = (.not (cE a) : Expr SW₂ Γ .bool) := rfl
private theorem cE_and {Γ} (a b : Expr SW₁ Γ .bool) : cE (.and a b) = (.and (cE a) (cE b) : Expr SW₂ Γ .bool) := rfl
private theorem cE_ite {Γ t} (c : Expr SW₁ Γ .bool) (a b : Expr SW₁ Γ t) : cE (.ite c a b) = (.ite (cE c) (cE a) (cE b) : Expr SW₂ Γ t) := rfl
private theorem cE_pair {Γ a b} (x : Expr SW₁ Γ a) (y : Expr SW₁ Γ b) : cE (.pair x y) = (.pair (cE x) (cE y) : Expr SW₂ Γ (.prod a b)) := rfl
private theorem cE_fst {Γ a b} (x : Expr SW₁ Γ (.prod a b)) : cE (.fst x) = (.fst (cE x) : Expr SW₂ Γ a) := rfl
private theorem cE_snd {Γ a b} (x : Expr SW₁ Γ (.prod a b)) : cE (.snd x) = (.snd (cE x) : Expr SW₂ Γ b) := rfl
private theorem cE_inl {Γ a b} (x : Expr SW₁ Γ a) : cE (.inl x : Expr SW₁ Γ (.sum a b)) = (.inl (cE x) : Expr SW₂ Γ (.sum a b)) := rfl
private theorem cE_inr {Γ a b} (x : Expr SW₁ Γ b) : cE (.inr x : Expr SW₁ Γ (.sum a b)) = (.inr (cE x) : Expr SW₂ Γ (.sum a b)) := rfl
private theorem cE_none {Γ a} : cE (.none : Expr SW₁ Γ (.opt a)) = (.none : Expr SW₂ Γ (.opt a)) := rfl
private theorem cE_some {Γ a} (x : Expr SW₁ Γ a) : cE (.some x) = (.some (cE x) : Expr SW₂ Γ (.opt a)) := rfl
private theorem cE_caseOpt {Γ a b} (e : Expr SW₁ Γ (.opt a)) (n : Expr SW₁ Γ b) (s : Expr SW₁ (a :: Γ) b) : cE (.caseOpt e n s) = (.caseOpt (cE e) (cE n) (cE s) : Expr SW₂ Γ b) := rfl
private theorem cE_caseSum {Γ a b c} (e : Expr SW₁ Γ (.sum a b)) (l : Expr SW₁ (a :: Γ) c) (r : Expr SW₁ (b :: Γ) c) : cE (.caseSum e l r) = (.caseSum (cE e) (cE l) (cE r) : Expr SW₂ Γ c) := rfl
private theorem cE_letE {Γ a b} (e : Expr SW₁ Γ a) (body : Expr SW₁ (a :: Γ) b) : cE (.letE e body) = (.letE (cE e) (cE body) : Expr SW₂ Γ b) := rfl
private theorem cE_nil {Γ a} : cE (.nil : Expr SW₁ Γ (.list a)) = (.nil : Expr SW₂ Γ (.list a)) := rfl
private theorem cE_cons {Γ a} (x : Expr SW₁ Γ a) (l : Expr SW₁ Γ (.list a)) : cE (.cons x l) = (.cons (cE x) (cE l) : Expr SW₂ Γ (.list a)) := rfl
private theorem cE_findB {Γ a} (K : ℕ) (l : Expr SW₁ Γ (.list a)) (p : Expr SW₁ (a :: Γ) .bool) : cE (.findB K l p) = (.findB K (cE l) (cE p) : Expr SW₂ Γ (.opt a)) := rfl
private theorem cE_tconst {Γ a} (x : Expr SW₁ Γ a) : cE (.tconst x) = (.tconst (cE x) : Expr SW₂ Γ (.tbl a)) := rfl
private theorem cE_tget {Γ a} (m : Expr SW₁ Γ (.tbl a)) (i : Expr SW₁ Γ .nat) : cE (.tget m i) = (.tget (cE m) (cE i) : Expr SW₂ Γ a) := rfl
private theorem cE_tset {Γ a} (m : Expr SW₁ Γ (.tbl a)) (i : Expr SW₁ Γ .nat) (x : Expr SW₁ Γ a) : cE (.tset m i x) = (.tset (cE m) (cE i) (cE x) : Expr SW₂ Γ (.tbl a)) := rfl
private theorem cE_v0 {Γ a} : cE (Expr.v0 : Expr SW₁ (a :: Γ) a) = (Expr.v0 : Expr SW₂ (a :: Γ) a) := rfl
private theorem cE_v1 {Γ a b} : cE (Expr.v1 : Expr SW₁ (a :: b :: Γ) b) = (Expr.v1 : Expr SW₂ (a :: b :: Γ) b) := rfl
private theorem cE_v2 {Γ a b c} : cE (Expr.v2 : Expr SW₁ (a :: b :: c :: Γ) c) = (Expr.v2 : Expr SW₂ (a :: b :: c :: Γ) c) := rfl
private theorem cE_v3 {Γ a b c d} : cE (Expr.v3 : Expr SW₁ (a :: b :: c :: d :: Γ) d) = (Expr.v3 : Expr SW₂ (a :: b :: c :: d :: Γ) d) := rfl
private theorem cE_v4 {Γ a b c d e} : cE (Expr.v4 : Expr SW₁ (a :: b :: c :: d :: e :: Γ) e) = (Expr.v4 : Expr SW₂ (a :: b :: c :: d :: e :: Γ) e) := rfl

private theorem cE_encKE {Γ} mk a m :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.encKE C codec ℓ encT idOf₁ 1 (Γ := Γ) mk a m) =
      CryptoGames.Ratchet.LibsignalInst.Costed.encKE C codec ℓ encT idOf₂ 1 (cE mk) (cE a) (cE m) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inl .enc)
    (.prod (.base .msgKey) (.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain)))
    (CryptoGames.AEAD.Costed.lctTy Pt ℓ) rfl rfl rfl rfl rfl rfl rfl

private theorem cE_decKE {Γ} mk a e :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.decKE C codec ℓ encT idOf₁ 1 (Γ := Γ) mk a e) =
      CryptoGames.Ratchet.LibsignalInst.Costed.decKE C codec ℓ encT idOf₂ 1 (cE mk) (cE a) (cE e) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inl .dec)
    (.prod (.base .msgKey) (.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ)))
    (.opt (.base .plain)) rfl rfl rfl rfl rfl rfl rfl

private theorem cE_encRE {Γ} s a m :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.encRE C codec ℓ encT idOf₁ 1 (Γ := Γ) s a m) =
      CryptoGames.Ratchet.LibsignalInst.Costed.encRE C codec ℓ encT idOf₂ 1 (cE s) (cE a) (cE m) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inr (Sum.inl .enc))
    (.prod (.base .seed) (.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain)))
    (CryptoGames.AEAD.Costed.lctTy Pt ℓ) rfl rfl rfl rfl rfl rfl rfl

private theorem cE_decRE {Γ} s a e :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.decRE C codec ℓ encT idOf₁ 1 (Γ := Γ) s a e) =
      CryptoGames.Ratchet.LibsignalInst.Costed.decRE C codec ℓ encT idOf₂ 1 (cE s) (cE a) (cE e) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inr (Sum.inl .dec))
    (.prod (.base .seed) (.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ)))
    (.opt (.base .plain)) rfl rfl rfl rfl rfl rfl rfl

private theorem cE_saltOfE {Γ} a :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE C codec ℓ encT idOf₁ 1 (Γ := Γ) a) =
      CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE C codec ℓ encT idOf₂ 1 (cE a) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inl .saltOf) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .salt)
    rfl rfl rfl rfl rfl rfl rfl

private theorem cE_eqADE {Γ} a₁ a₂ :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.eqADE C codec ℓ encT idOf₁ 1 (Γ := Γ) a₁ a₂) =
      CryptoGames.Ratchet.LibsignalInst.Costed.eqADE C codec ℓ encT idOf₂ 1 (cE a₁) (cE a₂) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inl .eqAD)
    (.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)) .bool
    rfl rfl rfl rfl rfl rfl rfl

private theorem cE_eqCE {Γ} e₁ e₂ :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.eqCE C codec ℓ encT idOf₁ 1 (Γ := Γ) e₁ e₂) =
      CryptoGames.Ratchet.LibsignalInst.Costed.eqCE C codec ℓ encT idOf₂ 1 (cE e₁) (cE e₂) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inl .eqC)
    (.prod (CryptoGames.AEAD.Costed.lctTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) .bool
    rfl rfl rfl rfl rfl rfl rfl

private theorem cE_eqSaltE {Γ} s₁ s₂ :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE C codec ℓ encT idOf₁ 1 (Γ := Γ) s₁ s₂) =
      CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE C codec ℓ encT idOf₂ 1 (cE s₁) (cE s₂) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inl .eqSalt) (.prod (.base .salt) (.base .salt)) .bool
    rfl rfl rfl rfl rfl rfl rfl

private theorem cE_idsOfE {Γ} a :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE C codec ℓ encT idOf₁ 1 (Γ := Γ) a) =
      CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE C codec ℓ encT idOf₂ 1 (cE a) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inr (Sum.inr .idsOf)) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .idKeys)
    rfl rfl rfl rfl rfl rfl rfl

private theorem cE_hdrOfE {Γ} a :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE C codec ℓ encT idOf₁ 1 (Γ := Γ) a) =
      CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE C codec ℓ encT idOf₂ 1 (cE a) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inr (Sum.inr .hdrOf)) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .sigHdr)
    rfl rfl rfl rfl rfl rfl rfl

private theorem cE_eqHdrE {Γ} h₁ h₂ :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.eqHdrE C codec ℓ encT idOf₁ 1 (Γ := Γ) h₁ h₂) =
      CryptoGames.Ratchet.LibsignalInst.Costed.eqHdrE C codec ℓ encT idOf₂ 1 (cE h₁) (cE h₂) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inr (Sum.inr .eqHdr)) (.prod (.base .sigHdr) (.base .sigHdr)) .bool
    rfl rfl rfl rfl rfl rfl rfl

private theorem cE_fitPlainE {Γ} m :
    cE (CryptoGames.Ratchet.LibsignalInst.Costed.fitPlainE C codec ℓ encT idOf₁ 1 (Γ := Γ) m) =
      CryptoGames.Ratchet.LibsignalInst.Costed.fitPlainE C codec ℓ encT idOf₂ 1 (cE m) :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
    (o := Sum.inr (Sum.inr .fitPlainOp)) (.base .rawBytes) (.base .plain)
    rfl rfl rfl rfl rfl rfl rfl

end CastSwOpsSimp

local syntax "sw_cast_close" : tactic
local macro_rules
  | `(tactic| sw_cast_close) =>
    `(tactic| (
      dsimp only [
        CryptoGames.Ratchet.LibsignalInst.Costed.otImplEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.otImplDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltInitC,
        CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC,
        CryptoGames.Ratchet.LibsignalInst.Costed.emptySaltSlotStE,
        CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg,
        CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC,
        CryptoGames.Ratchet.LibsignalInst.Costed.lSaltEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.lSaltDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireFinishC,
        CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE,
        CryptoGames.Ratchet.LibsignalInst.Costed.orE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqBoolE,
        CryptoGames.Ratchet.LibsignalInst.Costed.leE,
        CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE,
        CryptoGames.Ratchet.LibsignalInst.Costed.isSlotChalSaltE,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltBoolC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC,
        CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleWireBoolC,
        CryptoGames.Ratchet.LibsignalInst.Costed.queryWireEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.queryWireDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotIdealC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotSeedC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotMsgKeyC,
        CryptoGames.Ratchet.LibsignalInst.Costed.querySlotEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.querySlotDecC,
        castOpsR, castOpsC]
      repeat (first
        | rw [ite_eq_left_of_eq_true (eq_true rfl)]
        | rw [ite_eq_right_of_eq_false (eq_false Bool.false_ne_true)])
      repeat (first
        | rw [cE_encKE] | rw [cE_decKE] | rw [cE_encRE] | rw [cE_decRE]
        | rw [cE_saltOfE] | rw [cE_eqADE] | rw [cE_eqCE] | rw [cE_eqSaltE]
        | rw [cE_idsOfE] | rw [cE_hdrOfE] | rw [cE_eqHdrE] | rw [cE_fitPlainE]
        | rw [cE_pair] | rw [cE_some] | rw [cE_inl] | rw [cE_inr]
        | rw [cE_ite] | rw [cE_and] | rw [cE_not] | rw [cE_caseOpt]
        | rw [cE_caseSum] | rw [cE_letE] | rw [cE_findB] | rw [cE_cons]
        | rw [cE_fst] | rw [cE_snd] | rw [cE_tset] | rw [cE_tget] | rw [cE_tconst])
      exact Eq.refl _))

private theorem castOpsC_otImplEncC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.otImplEncC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 1 (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.otImplEncC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 1 (Γ := Γ) := by
  sw_cast_close

private theorem castOpsC_otImplDecC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.otImplDecC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 1 (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.otImplDecC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 1 (Γ := Γ) := by
  sw_cast_close

private theorem castOpsC_slotSaltEncC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) (b : Bool) (qR : ℕ) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 1 b qR (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 1 b qR (Γ := Γ) := by
  sw_cast_close

private theorem castOpsC_slotSaltDecC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) (nf b : Bool) (qR : ℕ) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 1 nf b qR (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 1 nf b qR (Γ := Γ) := by
  cases nf <;> sw_cast_close

private theorem castOpsC_slotSaltInitC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) (N : ℕ) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltInitC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 1 N (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltInitC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 1 N (Γ := Γ) := by
  sw_cast_close

private theorem castOpsC_slotRedHandleC
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey)
    {slTy srTy : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)} (k : ℕ)
    (encL₁ : ∀ {Γ},
      Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
        (CryptoGames.AEAD.Costed.slotOtccaIface C codec ℓ encT 1)
        (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
        (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) slTy))
    (decL₁ : ∀ {Γ},
      Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
        (CryptoGames.AEAD.Costed.slotOtccaIface C codec ℓ encT 1)
        (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
          (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
        (.prod (.opt (.base .plain)) slTy))
    (encR₁ : ∀ {Γ},
      Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
        (CryptoGames.AEAD.Costed.slotOtccaIface C codec ℓ encT 1)
        (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
        (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) srTy))
    (decR₁ : ∀ {Γ},
      Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
        (CryptoGames.AEAD.Costed.slotOtccaIface C codec ℓ encT 1)
        (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
          (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
        (.prod (.opt (.base .plain)) srTy))
    (encL₂ : ∀ {Γ},
      Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
        (CryptoGames.AEAD.Costed.slotOtccaIface C codec ℓ encT 1)
        (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
        (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) slTy))
    (decL₂ : ∀ {Γ},
      Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
        (CryptoGames.AEAD.Costed.slotOtccaIface C codec ℓ encT 1)
        (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
          (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
        (.prod (.opt (.base .plain)) slTy))
    (encR₂ : ∀ {Γ},
      Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
        (CryptoGames.AEAD.Costed.slotOtccaIface C codec ℓ encT 1)
        (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
        (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) srTy))
    (decR₂ : ∀ {Γ},
      Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
        (CryptoGames.AEAD.Costed.slotOtccaIface C codec ℓ encT 1)
        (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
          (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
        (.prod (.opt (.base .plain)) srTy))
    (hEncL : ∀ {Γ},
      castOpsC swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂)
        (swCodEqGen ℓ C encT codec idOf₁ idOf₂) (encL₁ (Γ := Γ)) = encL₂ (Γ := Γ))
    (hDecL : ∀ {Γ},
      castOpsC swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂)
        (swCodEqGen ℓ C encT codec idOf₁ idOf₂) (decL₁ (Γ := Γ)) = decL₂ (Γ := Γ))
    (hEncR : ∀ {Γ},
      castOpsC swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂)
        (swCodEqGen ℓ C encT codec idOf₁ idOf₂) (encR₁ (Γ := Γ)) = encR₂ (Γ := Γ))
    (hDecR : ∀ {Γ},
      castOpsC swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂)
        (swCodEqGen ℓ C encT codec idOf₁ idOf₂) (decR₁ (Γ := Γ)) = decR₂ (Γ := Γ)) :
    castOpsC swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂)
      (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotRedHandleC
        C codec ℓ encT idOf₁ 1 1 k encL₁ decL₁ encR₁ decR₁) =
      CryptoGames.Ratchet.LibsignalInst.Costed.slotRedHandleC
        C codec ℓ encT idOf₂ 1 1 k encL₂ decL₂ encR₂ decR₂ := by
  dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.slotRedHandleC,
    CryptoGames.Ratchet.LibsignalInst.Costed.slotRedEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.slotRedDecC, castOpsC]
  rw [hEncR, hEncL, hDecR, hDecL]
  exact Eq.refl _

private theorem castOpsR_slotSaltRedProg_gen
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) (N k qR : ℕ) :
    castOpsR (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltRedProg C codec ℓ encT idOf₁ 1 1 N k qR) =
      CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltRedProg C codec ℓ encT idOf₂ 1 1 N k qR := by
  dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltRedProg, castOpsR]
  rw [castOpsC_slotSaltInitC,
    castOpsC_slotRedHandleC ℓ C encT codec idOf₁ idOf₂ k _ _ _ _ _ _ _ _
      (castOpsC_otImplEncC ℓ C encT codec idOf₁ idOf₂)
      (castOpsC_otImplDecC ℓ C encT codec idOf₁ idOf₂)
      (castOpsC_slotSaltEncC ℓ C encT codec idOf₁ idOf₂ false qR)
      (castOpsC_slotSaltDecC ℓ C encT codec idOf₁ idOf₂ false false qR)]
  exact Eq.refl _

private theorem castOpsC_lSaltInitC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 1 (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 1 (Γ := Γ) := by
  sw_cast_close

private theorem castOpsC_lSaltEncC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lSaltEncC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 1 (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.lSaltEncC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 1 (Γ := Γ) := by
  sw_cast_close

private theorem castOpsC_lSaltDecC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lSaltDecC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 1 (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.lSaltDecC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 1 (Γ := Γ) := by
  sw_cast_close

private theorem castOpsC_lSaltFinishC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 1 (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 1 (Γ := Γ) := by
  sw_cast_close

private theorem castOpsR_lSaltRedProg_gen
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (idOf₁ idOf₂ : Party → IdentityKey) :
    castOpsR (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg (Pt := Pt) C codec ℓ encT idOf₁ 1 1) =
      CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg (Pt := Pt) C codec ℓ encT idOf₂ 1 1 :=
  mkCostedReduction_eq
    (castOpsC_lSaltInitC ℓ C encT codec idOf₁ idOf₂)
    (congrArg₂ (Comp.caseSum (.var (.succ .zero)))
      (castOpsC_lSaltEncC ℓ C encT codec idOf₁ idOf₂)
      (castOpsC_lSaltDecC ℓ C encT codec idOf₁ idOf₂))
    (castOpsC_lSaltFinishC ℓ C encT codec idOf₁ idOf₂)

private theorem castOpsR_slotWireRedProg_gen
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (idOf₁ idOf₂ : Party → IdentityKey) (k qR : ℕ) :
    castOpsR (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotWireRedProg C codec ℓ encT idOf₁ 1 1 k qR) =
      CryptoGames.Ratchet.LibsignalInst.Costed.slotWireRedProg C codec ℓ encT idOf₂ 1 1 k qR := by
  dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.slotWireRedProg, castOpsR]
  rw [castOpsC_slotRedHandleC ℓ C encT codec idOf₁ idOf₂ k _ _ _ _ _ _ _ _
    (castOpsC_slotSaltEncC ℓ C encT codec idOf₁ idOf₂ false qR)
    (castOpsC_slotSaltDecC ℓ C encT codec idOf₁ idOf₂ true false qR)
    (castOpsC_slotSaltEncC ℓ C encT codec idOf₁ idOf₂ true qR)
    (castOpsC_slotSaltDecC ℓ C encT codec idOf₁ idOf₂ false true qR)]
  exact Eq.refl _

private theorem castOpsC_lWireEncC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) (j qR : ℕ) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 j qR (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 j qR (Γ := Γ) := by
  sw_cast_close

private theorem castOpsC_lWireDecC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) (j qR : ℕ) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 j qR (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 j qR (Γ := Γ) := by
  sw_cast_close

private theorem castOpsC_lWireFinishC (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) (j : ℕ) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lWireFinishC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 j (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.lWireFinishC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 j (Γ := Γ) := by
  sw_cast_close

private theorem castOpsR_lWireRedProg_gen
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (idOf₁ idOf₂ : Party → IdentityKey) (qR : ℕ) :
    castOpsR (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg (Pt := Pt) C codec ℓ encT idOf₁ 1 0 qR) =
      CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg (Pt := Pt) C codec ℓ encT idOf₂ 1 0 qR := by
  have hInit :
      castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
        (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
        swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
        (CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg (Pt := Pt) C codec ℓ encT idOf₁ 1 0 qR).init =
      (CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg (Pt := Pt) C codec ℓ encT idOf₂ 1 0 qR).init := by
    sw_cast_close
  have hEnc := castOpsC_lWireEncC ℓ C encT codec idOf₁ idOf₂ 0 qR
    (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec Pt ℓ).Q])
  have hDec := castOpsC_lWireDecC ℓ C encT codec idOf₁ idOf₂ 0 qR
    (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec Pt ℓ).Q])
  have hFin := castOpsC_lWireFinishC ℓ C encT codec idOf₁ idOf₂ 0 (Γ := [])
  have hHandle :
      castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
        (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
        swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
        (CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg (Pt := Pt) C codec ℓ encT idOf₁ 1 0 qR).handle =
      (CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg (Pt := Pt) C codec ℓ encT idOf₂ 1 0 qR).handle :=
    congrArg₂ (Comp.caseSum (.var (.succ .zero))) hEnc hDec
  exact mkCostedReduction_eq hInit hHandle hFin

end CastSwOpsProofs

private theorem instDynRed2_hyb_guard {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface _ T} {I₂ : Iface ASig T} {Cd₁ : GameCodec _ _} {rIn₁ : Ty _}
    (idA idB : IdentityKey) (cond : Prop) [Decidable cond]
    (sM : (s : I₁.smp.Samp) → Comp AOps I₂ [mapTy hybBaseTy (I₁.smp.sDom s)] (mapTy hybBaseTy (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) → Comp AOps I₂ [mapTy hybBaseTy (I₁.dom g)] (mapTy hybBaseTy (I₁.cod g)))
    (R₁ : TwoStageCostedReduction (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) I₁ _ Cd₁ rIn₁ .unit .bool .unit .unit .bool)
    (R₂ : TwoStageCostedReduction (hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB)) I₁ _ Cd₁ rIn₁ .unit .bool .unit .unit .bool)
    (hCast : castOps2R hybOpMap (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB)) R₁ = R₂)
    (hQ : mapTy hybBaseTy Cd₁.Q = (fsaeadRatchetCodec ℓ Pt).Q := by rfl)
    (hR : mapTy hybBaseTy Cd₁.R = (fsaeadRatchetCodec ℓ Pt).R := by rfl) :
    instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB
        (guardTwoStageRed cond
          (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
            ⟨hybBaseTy, hybToDen, hybOpMacroExt ℓ C encT, fun s => liftStaticC (sM s), fun g => liftStaticC (qM g)⟩ R₁ hQ hR)
          .unit (.inl .none) .unit (.bool false)) =
      guardTwoStageRed cond
        (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          ⟨hybBaseTy, hybToDen, hybOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB), sM, qM⟩ R₂ hQ hR)
        .unit (.inl .none) .unit (.bool false) :=
  (instDynRed2_guardTwoStageRed (Cd := fsaeadRatchetCodec ℓ Pt) (pureOpLiftFs ℓ Pt C encT) cond idA idB _
      (.unit : Expr AOps [] .unit) (.inl .none : Expr AOps [] (fsaeadRatchetCodec ℓ Pt).R)
      (.unit : Expr AOps [] .unit) (.bool false : Expr AOps [] .bool)).trans
    (congrArg (fun R => guardTwoStageRed cond R .unit (.inl .none) .unit (.bool false))
      ((instDynRed2_compilePureTwoStageRed
        (O₁ := hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) (O₁' := hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
        hybOpMap (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB))
        (pureOpLiftFs ℓ Pt C encT) idA idB (fsaeadRatchetCodec ℓ Pt) hybBaseTy hybToDen _ _ _ _ _ _
        (instDynExpr_hybOpMacroExt ℓ C encT idA idB)
        (fun _ => instDynComp_liftStaticC _ _ _ _) (fun _ => instDynComp_liftStaticC _ _ _ _) R₁ hQ hR).trans
        (congrArg (fun R => compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) _ R hQ hR) hCast)))

private theorem instDynRed_sw_ite {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface _ T} {I₂ : Iface ASig T} {Cd₁ : GameCodec _ _} {rIn₁ : Ty _}
    (idA idB : IdentityKey) (cond : Prop) [Decidable cond]
    (sM : (s : I₁.smp.Samp) → Comp AOps I₂ [mapTy swBaseTy (I₁.smp.sDom s)] (mapTy swBaseTy (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) → Comp AOps I₂ [mapTy swBaseTy (I₁.dom g)] (mapTy swBaseTy (I₁.cod g)))
    (R₁ : CostedReduction (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) I₁ _ Cd₁ rIn₁ .unit .bool .bool)
    (R₂ : CostedReduction (swOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB)) I₁ _ Cd₁ rIn₁ .unit .bool .bool)
    (Rdef : CostedReduction AOps I₂ _ (slotOtccaCodec ℓ Pt) (mapTy swBaseTy rIn₁) .unit .bool .bool)
    (hCast : castOpsR swOpMap (swDomEq ℓ C encT (idsOf idA idB)) (swCodEq ℓ C encT (idsOf idA idB)) R₁ = R₂)
    (hQ : mapTy swBaseTy Cd₁.Q = (slotOtccaCodec ℓ Pt).Q := by rfl)
    (hR : mapTy swBaseTy Cd₁.R = (slotOtccaCodec ℓ Pt).R := by rfl) :
    instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB
        (if cond then compilePureRed (slotOtccaCodec ℓ Pt)
            ⟨swBaseTy, swToDen, swOpMacroExt ℓ C encT, fun s => liftStaticC (sM s), fun g => liftStaticC (qM g)⟩ R₁ hQ hR
          else liftStaticRed Rdef) =
      if cond then compilePureRed (slotOtccaCodec ℓ Pt)
          ⟨swBaseTy, swToDen, swOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB), sM, qM⟩ R₂ hQ hR
        else Rdef := by
  split_ifs
  · exact (instDynRed_compilePureRed
      (O₁ := swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) (O₁' := swOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
      swOpMap (swDomEq ℓ C encT (idsOf idA idB)) (swCodEq ℓ C encT (idsOf idA idB))
      (pureOpLiftFs ℓ Pt C encT) idA idB (slotOtccaCodec ℓ Pt) swBaseTy swToDen _ _ _ _ _ _
      (instDynExpr_swOpMacroExt ℓ C encT idA idB)
      (fun _ => instDynComp_liftStaticC _ _ _ _) (fun _ => instDynComp_liftStaticC _ _ _ _) R₁ hQ hR).trans
      (congrArg (fun R => compilePureRed (slotOtccaCodec ℓ Pt) _ R hQ hR) hCast)
  · exact instDynRed_liftStaticRed _ _ _ _

theorem dynFsPrgRedZeroExt_inst_fs (idA idB : IdentityKey) (qR j : ℕ) :
    instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR j) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).prgRedZero j :=
  instDynRed2_hyb_guard ℓ C encT idA idB _ _ _ _ _
    (castOps2R_prgRedZeroProg_poly (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf)
      (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F)
      (lIdeal C clampedProtoSignalCodec ℓ encT) qR maxForwardJumps j)

theorem dynFsMultiRedExt_inst_fs (idA idB : IdentityKey) (qR : ℕ) (la : Bool) :
    instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB (dynFsMultiRedExt (Pt := Pt) ℓ C encT qR la) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).multiRed la :=
  instDynRed2_hyb_guard ℓ C encT idA idB _ _ _ _ _
    (castOps2R_multiRedProg_poly (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf)
      (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F)
      (lIdeal C clampedProtoSignalCodec ℓ encT) qR maxForwardJumps _ la)

theorem dynFsPrgRedAuthExt_inst_fs (idA idB : IdentityKey) (qR j : ℕ) :
    instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR j) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).prgRedAuth j :=
  instDynRed2_hyb_guard ℓ C encT idA idB _ _ _ _ _
    (castOps2R_prgRedAuthProg_poly (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf)
      (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F)
      (lIdeal C clampedProtoSignalCodec ℓ encT) qR maxForwardJumps j)

theorem dynFsMultiRedAuthExt_inst_fs (idA idB : IdentityKey) (qR : ℕ) (la : Bool) :
    instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qR la) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).multiRedAuth la :=
  instDynRed2_hyb_guard ℓ C encT idA idB _ _ _ _ _
    (castOps2R_multiRedAuthProg_poly (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf)
      (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F)
      (lIdeal C clampedProtoSignalCodec ℓ encT) qR maxForwardJumps _ la)

theorem dynFsSlotSaltRedExt_inst_fs (idA idB : IdentityKey) (qR j : ℕ) :
    instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB (dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT qR j) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).slotSaltRed j :=
  instDynRed_sw_ite ℓ C encT idA idB _ _ _ _ _ _
    (castOpsR_slotSaltRedProg_gen ℓ C encT clampedProtoSignalCodec defaultIdOf (idsOf idA idB) _ (j / 2) qR)

theorem dynFsLSaltRedExt_inst_fs (idA idB : IdentityKey) (qR : ℕ) :
    instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB (dynFsLSaltRedExt (Pt := Pt) ℓ C encT) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).lSaltRed :=
  instDynRed_sw_ite ℓ C encT idA idB _ _ _ _ _ _
    (castOpsR_lSaltRedProg_gen ℓ C encT clampedProtoSignalCodec defaultIdOf (idsOf idA idB))

theorem dynFsSlotWireRedExt_inst_fs (idA idB : IdentityKey) (qR j : ℕ) :
    instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB (dynFsSlotWireRedExt (Pt := Pt) ℓ C encT qR j) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).slotWireRed j :=
  instDynRed_sw_ite ℓ C encT idA idB _ _ _ _ _ _
    (castOpsR_slotWireRedProg_gen ℓ C encT clampedProtoSignalCodec defaultIdOf (idsOf idA idB) (j / 2) qR)

theorem dynFsLWireRedExt_inst_fs (idA idB : IdentityKey) (qR : ℕ) :
    instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB (dynFsLWireRedExt (Pt := Pt) ℓ C encT qR) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).lWireRed :=
  instDynRed_sw_ite ℓ C encT idA idB _ _ _ _ _ _
    (castOpsR_lWireRedProg_gen ℓ C encT clampedProtoSignalCodec defaultIdOf (idsOf idA idB) qR)

end CastInstProofs

end MacroBundles

/-! ### Pre-lift and post-lift `RedOps` / `Red2Ops` for Group 4A (`fsPreOpB`, `fsPreOpB0`, `fsOpB`, `fsOpB0`) -/

private theorem fsPreOpB0_pureLift (p : AtomicPureOp)
    (hp : p = .idKeySerialize ∨ p = .bytesCat 33 33) :
    ExprOps (fsPreOpB0 (ℓ := ℓ) (Pt := Pt) C encT)
      ((pureOpLiftFs ℓ Pt C encT).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩

private theorem fsPreOpB_pureLift (p : AtomicPureOp)
    (hp : p = .idKeySerialize ∨ p = .bytesCat 33 33) :
    ExprOps (fsPreOpB (ℓ := ℓ) (Pt := Pt) C encT)
      ((pureOpLiftFs ℓ Pt C encT).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩

private theorem tblPostOps_fsTblAdv' {ιW : Type} (W : OracleSpec ιW)
    {P : (atomicFsOps ℓ Pt C encT).Op → Prop} : TblPostOps P (fsTblAdv ℓ Pt C encT W) := by
  rintro (o | o | o) h
  · exact nomatch h
  · cases o; trivial
  · cases o <;> trivial

private theorem tblPostOps_fsTblCoin' {P : (atomicFsOps ℓ Pt C encT).Op → Prop} :
    TblPostOps P (fsTblCoin ℓ Pt C encT) := by
  rintro (o | o | o) h
  · exact nomatch h
  · cases o; trivial
  · cases o <;> trivial

private theorem fsPreOpB_to_liftAdv' {ιW : Type} (W : OracleSpec ιW)
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : fsPreOpB C encT o) :
    (fsTblAdv ℓ Pt C encT W o).isSome = true ∨ fsOpB o := by
  rcases o with o₁ | (⟨⟩ | o₃)
  · exact Or.inr h
  · exact Or.inl rfl
  · cases o₃ <;> exact Or.inl rfl

private theorem fsPreOpB0_to_liftAdv' {ιW : Type} (W : OracleSpec ιW)
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : fsPreOpB0 C encT o) :
    (fsTblAdv ℓ Pt C encT W o).isSome = true ∨ fsOpB0 o := by
  rcases o with o₁ | (⟨⟩ | o₃)
  · exact Or.inr h
  · exact Or.inl rfl
  · cases o₃ <;> exact Or.inl rfl

private theorem fsPreOpB_to_liftCoin' (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : fsPreOpB C encT o) :
    (fsTblCoin ℓ Pt C encT o).isSome = true ∨ fsOpB o := by
  rcases o with o₁ | (⟨⟩ | o₃)
  · exact Or.inr h
  · exact Or.inl rfl
  · cases o₃ <;> exact Or.inl rfl

private theorem redOps_lift1Adv_dyn {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {Cd : GameCodec ASig G} {rIn aIn : Ty ASig}
    {J : Iface ASig (unifSpec + W)} (f : SampFn J)
    (R : CostedReduction AOps J G Cd rIn aIn .bool .bool)
    (hR : RedOps (fsPreOpB C encT) R) :
    RedOps fsOpB (fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R)) := by
  have h1 := redOps_reSampR f R hR
  have h2 : RedOps (fun o => (fsTblAdv ℓ Pt C encT W o).isSome = true ∨ fsOpB o) (reSampR f R) :=
    ⟨CompOps.mono (fsPreOpB_to_liftAdv' ℓ C encT W) _ h1.1,
      CompOps.mono (fsPreOpB_to_liftAdv' ℓ C encT W) _ h1.2.1,
      CompOps.mono (fsPreOpB_to_liftAdv' ℓ C encT W) _ h1.2.2⟩
  exact redOps_inlRed _ _ _ (redOps_liftRed (tblPostOps_fsTblAdv' ℓ C encT W) _ h2)

private theorem redOps_lift1Adv0_dyn {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {Cd : GameCodec ASig G} {rIn aIn : Ty ASig}
    {J : Iface ASig (unifSpec + W)} (f : SampFn J)
    (R : CostedReduction AOps J G Cd rIn aIn .bool .bool)
    (hR : RedOps (fsPreOpB0 C encT) R) :
    RedOps fsOpB0 (fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R)) := by
  have h1 := redOps_reSampR f R hR
  have h2 : RedOps (fun o => (fsTblAdv ℓ Pt C encT W o).isSome = true ∨ fsOpB0 o) (reSampR f R) :=
    ⟨CompOps.mono (fsPreOpB0_to_liftAdv' ℓ C encT W) _ h1.1,
      CompOps.mono (fsPreOpB0_to_liftAdv' ℓ C encT W) _ h1.2.1,
      CompOps.mono (fsPreOpB0_to_liftAdv' ℓ C encT W) _ h1.2.2⟩
  exact redOps_inlRed _ _ _ (redOps_liftRed (tblPostOps_fsTblAdv' ℓ C encT W) _ h2)

private theorem red2Ops_lift2Adv_dyn {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {Cd : GameCodec ASig G} {rIn aIn : Ty ASig}
    {J : Iface ASig (unifSpec + W)} (f : SampFn J)
    (R : TwoStageCostedReduction AOps J G Cd rIn aIn .bool .unit .unit .bool)
    (hR : Red2Ops (fsPreOpB C encT) R) :
    Red2Ops fsOpB (fsLiftRest2 ℓ Pt C encT W (reSampI J f) (reSampR2 f R)) := by
  have h1 := red2Ops_reSampR2 f R hR
  have h2 : Red2Ops (fun o => (fsTblAdv ℓ Pt C encT W o).isSome = true ∨ fsOpB o) (reSampR2 f R) :=
    ⟨CompOps.mono (fsPreOpB_to_liftAdv' ℓ C encT W) _ h1.1,
      CompOps.mono (fsPreOpB_to_liftAdv' ℓ C encT W) _ h1.2.1,
      CompOps.mono (fsPreOpB_to_liftAdv' ℓ C encT W) _ h1.2.2.1,
      CompOps.mono (fsPreOpB_to_liftAdv' ℓ C encT W) _ h1.2.2.2.1,
      CompOps.mono (fsPreOpB_to_liftAdv' ℓ C encT W) _ h1.2.2.2.2.1,
      CompOps.mono (fsPreOpB_to_liftAdv' ℓ C encT W) _ h1.2.2.2.2.2⟩
  exact red2Ops_inlRed2 _ _ _ (red2Ops_liftRed2 (tblPostOps_fsTblAdv' ℓ C encT W) _ h2)

private theorem red2Ops_lift2Coin_dyn [BitCodec Pt] {w : ℕ} (hw : 0 < w) {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec ASig G} {rIn aIn : Ty ASig}
    (R : TwoStageCostedReduction AOps (coinOnlyBaseIface ℓ Pt) G Cd rIn aIn .bool .unit .unit .bool)
    (hR : Red2Ops (fsPreOpB C encT) R) :
    Red2Ops fsOpB (fsLiftCoin2R ℓ Pt C encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) R)) := by
  have h1 := red2Ops_reSampR2 (fsSampFn ℓ Pt w hw) R hR
  have h2 : Red2Ops (fun o => (fsTblCoin ℓ Pt C encT o).isSome = true ∨ fsOpB o)
      (reSampR2 (fsSampFn ℓ Pt w hw) R) :=
    ⟨CompOps.mono (fsPreOpB_to_liftCoin' ℓ C encT) _ h1.1,
      CompOps.mono (fsPreOpB_to_liftCoin' ℓ C encT) _ h1.2.1,
      CompOps.mono (fsPreOpB_to_liftCoin' ℓ C encT) _ h1.2.2.1,
      CompOps.mono (fsPreOpB_to_liftCoin' ℓ C encT) _ h1.2.2.2.1,
      CompOps.mono (fsPreOpB_to_liftCoin' ℓ C encT) _ h1.2.2.2.2.1,
      CompOps.mono (fsPreOpB_to_liftCoin' ℓ C encT) _ h1.2.2.2.2.2⟩
  exact red2Ops_inlRed2 _ _ _ (red2Ops_liftRed2 (tblPostOps_fsTblCoin' ℓ C encT) _ h2)

/-! Static pre-lift `fsPreOpB` / `fsPreOpB0` witnesses (recovering `FsExtCode`'s private pre-lift
lemmas via a single `ExprOps` pass on `hybOpMacro` / `swOpMacro`). -/

private theorem fsPreOpB0_imp_fsPreOpB' (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : fsPreOpB0 C encT o) : fsPreOpB C encT o := by
  rcases o with o₁ | _
  · cases o₁ <;> first | rfl | exact h
  · trivial

private theorem exprOps_pkLit' {Γ : List (Ty ASig)} (pk : PublicKey) :
    ExprOps (fsPreOpB0 C encT) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, Computational.Proofs.WordRAM.Compile.CompMFTable.compLitK, vecU8,
    CryptoVerification.E2E.toU8, pk.bytes.toList_length]

private theorem exprOps_idKeyLit' {Γ : List (Ty ASig)} (ik : IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, Computational.Proofs.WordRAM.Compile.CompMFTable.compLitK, vecU8,
    CryptoVerification.E2E.toU8, ik.publicKey.bytes.toList_length]

private theorem exprOps_optBytesEq' {P : (atomicFsOps ℓ Pt C encT).Op → Prop}
    (hp : P (.inl (.bytesEq 32 32)))
    {Γ : List (Ty ASig)} (x y : Expr AOps Γ (.opt (.base (.bytes 32))))
    (hx : ExprOps P x) (hy : ExprOps P y) :
    ExprOps P (Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨hp, trivial, trivial⟩⟩⟩

private theorem exprOps_optPtEq' {Γ : List (Ty ASig)}
    (x y : Expr AOps Γ (.opt (.base .pt)))
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩,
    ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩

private theorem exprOps_eqLpub' {Γ : List (Ty ASig)}
    (x y : Expr AOps Γ ReductionDsl.lpubT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    exprOps_optBytesEq' ℓ C encT (P := fsPreOpB0 C encT) rfl _ _ trivial trivial⟩

private theorem exprOps_eqFig8PubAd' {Γ : List (Ty ASig)}
    (x y : Expr AOps Γ ReductionDsl.fig8PubAdT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqFig8PubAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, exprOps_optPtEq' ℓ C encT _ _ trivial trivial,
    exprOps_eqLpub' ℓ C encT _ _ trivial trivial⟩

private theorem exprOps_eqSlotAd' {Γ : List (Ty ASig)}
    (x y : Expr AOps Γ slotAdT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqSlotAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, exprOps_eqFig8PubAd' ℓ C encT _ _ trivial trivial⟩

private theorem exprOps_eqWireSaltCt' {Γ : List (Ty ASig)}
    (x y : Expr AOps Γ wireSaltCtT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqWireSaltCtExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

private theorem exprOps_chainGen' {Γ : List (Ty ASig)}
    (ck : Expr AOps Γ BV256) (hck : ExprOps (fsPreOpB0 C encT) ck) :
    ExprOps (fsPreOpB0 C encT) (chainGenExpr ℓ Pt C encT ck) := by
  dsimp only [chainGenExpr, opPure, opSym, ExprOps]
  refine ⟨hck, ?_⟩
  repeat' first | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem exprOps_lIds' (idOf : Party → IdentityKey) {Γ : List (Ty ASig)}
    (tE : Expr AOps Γ .nat) (ht : ExprOps (fsPreOpB0 C encT) tE) :
    ExprOps (fsPreOpB0 C encT) (lIdsExpr ℓ Pt C encT idOf tE) := by
  refine ⟨⟨ht, trivial⟩, ⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
  · show compMFOpB (.bytesLit 66 (lIds idOf 1).toList) = true
    simp [compMFOpB, Computational.Proofs.WordRAM.Compile.CompMFTable.compLitK]
  · show compMFOpB (.bytesLit 66 (lIds idOf 0).toList) = true
    simp [compMFOpB, Computational.Proofs.WordRAM.Compile.CompMFTable.compLitK]

private theorem exprOps_lHeader' {Γ : List (Ty ASig)}
    (aE : Expr AOps Γ slotAdT) (ha : ExprOps (fsPreOpB0 C encT) aE) :
    ExprOps (fsPreOpB0 C encT) (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, opPure, opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩
  repeat' first | exact exprOps_pkLit' ℓ C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem exprOps_eqWireSignalHdr' {Γ : List (Ty ASig)}
    (x y : Expr AOps Γ wireSignalHdrT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) :
    ExprOps (fsPreOpB0 C encT) (eqWireSignalHdrExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    exprOps_optBytesEq' ℓ C encT (P := fsPreOpB0 C encT) rfl _ _ trivial trivial⟩

private theorem exprOps_aeadKEnc' (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr, opPure, opSym, opPtEncPk, ExprOps]
  repeat' first
    | exact exprOps_pkLit' ℓ C encT _
    | exact exprOps_idKeyLit' ℓ C encT _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem exprOps_aeadKDec' (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB C encT) (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (exprOps_idKeyLit' ℓ C encT _)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem exprOps_aeadREnc' (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (aeadREncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadREncExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2 (exprOps_aeadKEnc' ℓ C encT idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem exprOps_aeadRDec' (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB C encT) (aeadRDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadRDecExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2 (exprOps_aeadKDec' ℓ C encT idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem exprOps_signalEncodeSerOnly' :
    ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr ℓ Pt C encT) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr, opPure, opSym,
    ExprOps]
  repeat' first | exact exprOps_idKeyLit' ℓ C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem compOps_sampleIdeal' {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (sampU : ∀ {Γ : List (Ty ASig)} (b : AtomicBaseUnif), Comp AOps I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty ASig)} (b : AtomicBaseUnif), CompOps (fsPreOpB0 C encT) (sampU (Γ := Γ) b)) :
    CompOps (fsPreOpB0 C encT) (sampleIdealComp ℓ Pt C encT sampU) := by
  dsimp only [sampleIdealComp, Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp,
    saltOfSlotAdExpr, opPure, CompOps, ExprOps]
  repeat' first
    | exact hU _
    | exact exprOps_lHeader' ℓ C encT _ trivial
    | exact (exprOps_renameM
        (Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr ℓ Pt C encT) _).2
        (exprOps_signalEncodeSerOnly' ℓ C encT)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem compOps_sampleMsgKey' {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)}
    (sampU : ∀ {Δ : List (Ty ASig)} (b : AtomicBaseUnif), Comp AOps I Δ (.base b.sort))
    (hU : ∀ {Δ : List (Ty ASig)} (b : AtomicBaseUnif), CompOps (fsPreOpB0 C encT) (sampU (Δ := Δ) b)) :
    CompOps (fsPreOpB0 C encT) (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) := by
  dsimp only [sampleMsgKeyComp, CompOps, ExprOps]
  repeat' first | exact hU _ | refine ⟨?_, ?_⟩ | trivial

private theorem exprOps_hybOpMacro' [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsPreOpB C encT) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (exprOps_chainGen' ℓ C encT _ trivial)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (exprOps_aeadREnc' ℓ C encT idOf)
  · exact exprOps_aeadRDec' ℓ C encT idOf
  · trivial
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _
      (exprOps_eqFig8PubAd' ℓ C encT _ _ trivial trivial)
  · exact ⟨by show Computational.Proofs.WordRAM.Session.FsExtCode.fsPureOpB .plainEq = true; rfl,
      trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _
      (exprOps_eqWireSaltCt' ℓ C encT _ _ trivial trivial)
  · trivial

private theorem exprOps_swOpMacro' [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsPreOpB C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (exprOps_aeadKEnc' ℓ C encT idOf)
  · exact exprOps_aeadKDec' ℓ C encT idOf
  · trivial
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _
      (exprOps_eqSlotAd' ℓ C encT _ _ trivial trivial)
  · exact ⟨by show Computational.Proofs.WordRAM.Session.FsExtCode.fsPureOpB .plainEq = true; rfl,
      trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _
      (exprOps_eqWireSaltCt' ℓ C encT _ _ trivial trivial)
  · exact ⟨by show Computational.Proofs.WordRAM.Session.FsExtCode.fsPureOpB .bv256Eq = true; rfl,
      trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (exprOps_aeadREnc' ℓ C encT idOf)
  · exact exprOps_aeadRDec' ℓ C encT idOf
  · trivial
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _
      (exprOps_eqSlotAd' ℓ C encT _ _ trivial trivial)
  · exact ⟨by show Computational.Proofs.WordRAM.Session.FsExtCode.fsPureOpB .plainEq = true; rfl,
      trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _
      (exprOps_eqWireSaltCt' ℓ C encT _ _ trivial trivial)
  · exact ⟨by show Computational.Proofs.WordRAM.Session.FsExtCode.fsPureOpB .bv256Eq = true; rfl,
      trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _
      (exprOps_lIds' ℓ C encT idOf _ trivial)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (exprOps_lHeader' ℓ C encT _ trivial)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _
      (exprOps_eqWireSignalHdr' ℓ C encT _ _ trivial trivial)
  · exact ⟨by show Computational.Proofs.WordRAM.Session.FsExtCode.fsPureOpB .fitPlain = true; rfl,
      trivial⟩

private theorem exprOps_swOpMacro0' [DecidableEq Pt] (idOf : Party → IdentityKey) (o)
    (ho : (match o with | .inl .dec | .inr (.inl .dec) => false | _ => true) = true) :
    ExprOps (fsPreOpB0 C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact exprOps_aeadKEnc' ℓ C encT idOf
  · exact nomatch ho
  · trivial
  · exact exprOps_eqSlotAd' ℓ C encT _ _ trivial trivial
  · exact ⟨by show compMFOpB .plainEq = true; rfl, trivial, trivial⟩
  · exact exprOps_eqWireSaltCt' ℓ C encT _ _ trivial trivial
  · exact ⟨by show compMFOpB .bv256Eq = true; rfl, trivial, trivial⟩
  · exact exprOps_aeadREnc' ℓ C encT idOf
  · exact nomatch ho
  · trivial
  · exact exprOps_eqSlotAd' ℓ C encT _ _ trivial trivial
  · exact ⟨by show compMFOpB .plainEq = true; rfl, trivial, trivial⟩
  · exact exprOps_eqWireSaltCt' ℓ C encT _ _ trivial trivial
  · exact ⟨by show compMFOpB .bv256Eq = true; rfl, trivial, trivial⟩
  · exact exprOps_lIds' ℓ C encT idOf _ trivial
  · exact exprOps_lHeader' ℓ C encT _ trivial
  · exact exprOps_eqWireSignalHdr' ℓ C encT _ _ trivial trivial
  · exact ⟨by show compMFOpB .fitPlain = true; rfl, trivial⟩

private theorem red2Ops_guardTwoStageRed' {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {P : O.Op → Prop} (cond : Prop) [Decidable cond]
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (dAIn : Expr O [] aIn) (dR : Expr O [] Cd.R) (dCh : Expr O [] ch) (dOut : Expr O [] out)
    (hR : Red2Ops P R) (hdAIn : ExprOps P dAIn) (hdR : ExprOps P dR)
    (hdCh : ExprOps P dCh) (hdOut : ExprOps P dOut) :
    Red2Ops P (guardTwoStageRed cond R dAIn dR dCh dOut) := by
  unfold guardTwoStageRed
  split_ifs
  · exact hR
  · exact ⟨⟨(exprOps_renameM dAIn _).2 hdAIn, trivial⟩,
      ⟨(exprOps_renameM dR _).2 hdR, trivial⟩,
      (exprOps_renameM dCh _).2 hdCh,
      ⟨(exprOps_renameM dR _).2 hdR, trivial⟩,
      ⟨(exprOps_renameM dR _).2 hdR, trivial⟩,
      (exprOps_renameM dOut _).2 hdOut⟩

section FsRedOps

variable [DecidableEq Pt]

private theorem idsOf_default_eq : idsOf defaultIdKey defaultIdKey = defaultIdOf := by
  funext p; cases p <;> rfl

private theorem prgZero_samp_ops : ∀ s, CompOps (fsPreOpB C encT) ((prgZeroMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s) := fun s => by
  rcases s with (_ | ⟨⟩) | (_ | _ | (_ | _))
  · exact nomatch ‹_›
  · dsimp only [prgZeroMacroBundle]; apply CompOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT); apply compOps_sampleIdeal'; intro _ _; trivial
  all_goals trivial

private theorem multi_samp_ops : ∀ s, CompOps (fsPreOpB C encT) ((multiMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s) := fun s => by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [multiMacroBundle]; apply CompOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT); apply compOps_sampleIdeal'; intro _ _; trivial
  all_goals trivial

private theorem slotSw_samp_ops : ∀ s, CompOps (fsPreOpB C encT) ((slotSwMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s) := fun s => by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [slotSwMacroBundle]; apply CompOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT); apply compOps_sampleIdeal'; intro _ _; trivial
  · trivial
  · trivial
  · dsimp only [slotSwMacroBundle]; apply CompOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT); apply compOps_sampleMsgKey'; intro _ _; trivial
  · trivial

theorem dynFsPrgRedZero_preOps (qR j : ℕ) : Red2Ops (fsPreOpB C encT) (dynFsPrgRedZero (Pt := Pt) ℓ C encT qR j) := by
  refine red2Ops_elimDynRed2_of_inst (pureOpLiftFs ℓ Pt C encT) (fsPreOpB_pureLift ℓ C encT) (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynFsPrgRedZeroExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]
  exact red2Ops_guardTwoStageRed' _ _ _ _ _ _
    (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro' ℓ C encT defaultIdOf) (prgZero_samp_ops ℓ C encT) (fun g => nomatch g))
    trivial trivial trivial trivial

theorem dynFsPrgRedZeroR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR j : ℕ) :
    Red2Ops fsOpB (fsLiftCoin2R ℓ Pt C encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) (dynFsPrgRedZero (Pt := Pt) ℓ C encT qR j))) :=
  red2Ops_lift2Coin_dyn ℓ C encT hw _ (dynFsPrgRedZero_preOps ℓ C encT qR j)

theorem dynFsMultiRed_preOps (qR : ℕ) (la : Bool) : Red2Ops (fsPreOpB C encT) (dynFsMultiRed (Pt := Pt) ℓ C encT qR la) := by
  refine red2Ops_elimDynRed2_of_inst (pureOpLiftFs ℓ Pt C encT) (fsPreOpB_pureLift ℓ C encT) (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynFsMultiRedExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]
  exact red2Ops_guardTwoStageRed' _ _ _ _ _ _
    (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro' ℓ C encT defaultIdOf) (multi_samp_ops ℓ C encT) (fun g => by cases g <;> trivial))
    trivial trivial trivial trivial

theorem dynFsMultiRedR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) (la : Bool) :
    Red2Ops fsOpB (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (dynFsMultiRed (Pt := Pt) ℓ C encT qR la))) :=
  red2Ops_lift2Adv_dyn ℓ C encT (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw) _ (dynFsMultiRed_preOps ℓ C encT qR la)

theorem dynFsSlotSaltRed_preOps (qR j : ℕ) : RedOps (fsPreOpB C encT) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT qR j) := by
  refine redOps_elimDynRed_of_inst (pureOpLiftFs ℓ Pt C encT) (fsPreOpB_pureLift ℓ C encT) (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynFsSlotSaltRedExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]; split_ifs
  · exact redOps_compilePureRed _ _ _ rfl rfl (exprOps_swOpMacro' ℓ C encT defaultIdOf) (slotSw_samp_ops ℓ C encT) (fun g => by cases g <;> trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem dynFsSlotSaltRedR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR j : ℕ) :
    RedOps fsOpB (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT qR j))) :=
  redOps_lift1Adv_dyn ℓ C encT (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw) _ (dynFsSlotSaltRed_preOps ℓ C encT qR j)

theorem dynFsLSaltRed_preOps : RedOps (fsPreOpB C encT) (dynFsLSaltRed (Pt := Pt) ℓ C encT) := by
  refine redOps_elimDynRed_of_inst (pureOpLiftFs ℓ Pt C encT) (fsPreOpB_pureLift ℓ C encT) (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynFsLSaltRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey 0, idsOf_default_eq]; dsimp only [fsCostedRedsInst]; split_ifs
  · exact redOps_compilePureRed _ _ _ rfl rfl (exprOps_swOpMacro' ℓ C encT defaultIdOf)
      (fun s => by
        rcases s with (_ | ⟨⟩) | (_ | _ | _)
        · exact nomatch ‹_›
        · dsimp only [lSaltMacroBundle]; apply CompOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT); apply compOps_sampleIdeal'; intro _ _; trivial
        · trivial
        · trivial
        · exact nomatch ‹_›) (fun _ => trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem dynFsLSaltRedR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) :
    RedOps fsOpB (fsLiftRest1 ℓ Pt C encT SaltPrfG
      (Computational.Proofs.WordRAM.Session.FsReSamp.saltPrfTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsLSaltRed (Pt := Pt) ℓ C encT))) :=
  redOps_lift1Adv_dyn ℓ C encT SaltPrfG (fsSampFn ℓ Pt w hw) _ (dynFsLSaltRed_preOps ℓ C encT)

theorem dynFsSlotWireRed_preOps (qR j : ℕ) : RedOps (fsPreOpB C encT) (dynFsSlotWireRed (Pt := Pt) ℓ C encT qR j) := by
  refine redOps_elimDynRed_of_inst (pureOpLiftFs ℓ Pt C encT) (fsPreOpB_pureLift ℓ C encT) (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynFsSlotWireRedExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]; split_ifs
  · exact redOps_compilePureRed _ _ _ rfl rfl (exprOps_swOpMacro' ℓ C encT defaultIdOf) (slotSw_samp_ops ℓ C encT) (fun g => by cases g <;> trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem dynFsSlotWireRedR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR j : ℕ) :
    RedOps fsOpB (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsSlotWireRed (Pt := Pt) ℓ C encT qR j))) :=
  redOps_lift1Adv_dyn ℓ C encT (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw) _ (dynFsSlotWireRed_preOps ℓ C encT qR j)

/-- **`.signalMsgParse`-free pre-lift `RedOps (fsPreOpB0 C encT)` for `dynFsLWireRed`.** -/
theorem dynFsLWireRed_preOps0 (qR : ℕ) : RedOps (fsPreOpB0 C encT) (dynFsLWireRed (Pt := Pt) ℓ C encT qR) := by
  refine redOps_elimDynRed_of_inst (pureOpLiftFs ℓ Pt C encT) (fsPreOpB0_pureLift ℓ C encT) (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynFsLWireRedExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]; split_ifs
  · refine redOps_compilePureRed_on _ _ _ rfl rfl (redOps_of_redOpsB _ _ rfl) (exprOps_swOpMacro0' ℓ C encT defaultIdOf)
      (fun s => by rcases s with e0 | (_ | _ | e0) <;> first | exact nomatch e0 | trivial) (fun g => by cases g <;> trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

/-- **`.signalMsgParse`-free post-lift `RedOps fsOpB0` for `dynFsLWireRed`.** -/
theorem dynFsLWireRedR_ops0 [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) :
    RedOps fsOpB0 (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsLWireRed (Pt := Pt) ℓ C encT qR))) :=
  redOps_lift1Adv0_dyn ℓ C encT (WireG ℓ) (fsSampFn ℓ Pt w hw) _ (dynFsLWireRed_preOps0 ℓ C encT qR)

theorem dynFsPrgRedAuth_preOps (qR j : ℕ) : Red2Ops (fsPreOpB C encT) (dynFsPrgRedAuth (Pt := Pt) ℓ C encT qR j) := by
  refine red2Ops_elimDynRed2_of_inst (pureOpLiftFs ℓ Pt C encT) (fsPreOpB_pureLift ℓ C encT) (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynFsPrgRedAuthExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]
  exact red2Ops_guardTwoStageRed' _ _ _ _ _ _
    (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro' ℓ C encT defaultIdOf) (prgZero_samp_ops ℓ C encT) (fun g => nomatch g))
    trivial trivial trivial trivial

theorem dynFsPrgRedAuthR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR j : ℕ) :
    Red2Ops fsOpB (fsLiftCoin2R ℓ Pt C encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) (dynFsPrgRedAuth (Pt := Pt) ℓ C encT qR j))) :=
  red2Ops_lift2Coin_dyn ℓ C encT hw _ (dynFsPrgRedAuth_preOps ℓ C encT qR j)

theorem dynFsMultiRedAuth_preOps (qR : ℕ) (la : Bool) : Red2Ops (fsPreOpB C encT) (dynFsMultiRedAuth (Pt := Pt) ℓ C encT qR la) := by
  refine red2Ops_elimDynRed2_of_inst (pureOpLiftFs ℓ Pt C encT) (fsPreOpB_pureLift ℓ C encT) (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynFsMultiRedAuthExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]
  exact red2Ops_guardTwoStageRed' _ _ _ _ _ _
    (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro' ℓ C encT defaultIdOf) (multi_samp_ops ℓ C encT) (fun g => by cases g <;> trivial))
    trivial trivial trivial trivial

theorem dynFsMultiRedAuthR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) (la : Bool) :
    Red2Ops fsOpB (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (dynFsMultiRedAuth (Pt := Pt) ℓ C encT qR la))) :=
  red2Ops_lift2Adv_dyn ℓ C encT (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw) _ (dynFsMultiRedAuth_preOps ℓ C encT qR la)

end FsRedOps

/-! ### `dynFsLWireRed` 66-byte `lIds` retract (`lWireAd66`) and closed `RedGenOK1 35` -/

section DynLWireRetract

variable [DecidableEq Pt] [BitCodec Pt]

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem liftE_eq_ret_of_qFree' {S' : Sig} {O' : Ops S'} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I' : Iface S' T₁) (Emb : TEmbed T₁ T₂)
    (tbl : OpQTbl O' T₂) (stbl : SampQTbl I' T₂) :
    ∀ {Γ : List (Ty S')} {t : Ty S'} (e : Expr O' Γ t),
      qFree tbl e = true → liftE I' Emb tbl stbl e = .ret e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o _, hq => by
    have h1 : (tbl o).isSome = false := by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
    simp only [liftE, h1, Bool.false_eq_true, ↓reduceDIte, guardQ, hq, ↓reduceIte]
  | _, _, .mulK _ _, hq | _, _, .divK _ _, hq | _, _, .modK _ _, hq | _, _, .not _, hq
  | _, _, .fst _, hq | _, _, .snd _, hq | _, _, .inl _, hq | _, _, .inr _, hq
  | _, _, .some _, hq | _, _, .len _, hq | _, _, .tconst _, hq
  | _, _, .add _ _, hq | _, _, .sub _ _, hq | _, _, .lt _ _, hq | _, _, .eqN _ _, hq
  | _, _, .and _ _, hq | _, _, .pair _ _, hq | _, _, .cons _ _, hq | _, _, .take _ _, hq
  | _, _, .appendL _ _ _, hq | _, _, .findB _ _ _, hq | _, _, .anyB _ _ _, hq
  | _, _, .mapB _ _ _, hq | _, _, .tget _ _, hq | _, _, .letE _ _, hq
  | _, _, .ite _ _ _, hq | _, _, .caseOpt _ _ _, hq | _, _, .caseSum _ _ _, hq
  | _, _, .foldrB _ _ _ _, hq | _, _, .tset _ _ _, hq => by
    simp only [liftE, guardQ, hq, ↓reduceIte]

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem mem_gsupp_bind_elim' {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S' T'} {A : AnsPred I'} {Γ : List (Ty S')} {t u : Ty S'}
    {c : Comp O' I' Γ t} {k : Comp O' I' (t :: Γ) u} {ρ : Env Γ} {v : u.denote}
    (hv : v ∈ gsupp I' A (wireEval (Comp.bind c k) ρ)) :
    ∃ x ∈ gsupp I' A (wireEval c ρ), v ∈ gsupp I' A (wireEval k (.cons x ρ)) := by
  change some v ∈ support (wireEvalA I' A (Comp.bind c k) ρ) at hv
  rw [wireEvalA_bind] at hv
  obtain ⟨x, hx, hvk⟩ := mem_support_obind hv
  exact ⟨x, hx, hvk⟩

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem gsupp_inlR_liftE_pair_fst' {S' : Sig} {O' : Ops S'} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I' : Iface S' T₁) (Emb : TEmbed T₁ T₂)
    (tbl : OpQTbl O' T₂) (stbl : SampQTbl I' T₂) (Rt : RestQ S' T₂)
    (A : AnsPred (Iface.addRest (withOpQ I' Emb tbl stbl) Rt))
    {Γ : List (Ty S')} {t₁ t₂ : Ty S'} (e₁ : Expr O' Γ t₁) (e₂ : Expr O' Γ t₂)
    (hq₁ : qFree tbl e₁ = true) (ρ : Env Γ) (x : (Ty.prod t₁ t₂).denote)
    (hx : x ∈ gsupp (Iface.addRest (withOpQ I' Emb tbl stbl) Rt) A
      (wireEval (Comp.inlR _ Rt (liftE I' Emb tbl stbl (.pair e₁ e₂))) ρ)) :
    x.1 = e₁.eval ρ := by
  have hp : liftE I' Emb tbl stbl (.pair e₁ e₂) =
      guardQ tbl (.pair e₁ e₂)
        (.bind (liftE I' Emb tbl stbl e₁)
          (.bind ((liftE I' Emb tbl stbl e₂).renameM (fun _ v => .succ v))
            (.ret (.pair (.var (.succ .zero)) (.var .zero))))) := rfl
  rw [hp] at hx
  unfold guardQ at hx
  split_ifs at hx with hqp
  · dsimp only [Comp.inlR] at hx
    have h := eq_of_mem_gsupp_ret hx
    simpa [Expr.eval] using congrArg Prod.fst h
  · rw [liftE_eq_ret_of_qFree' I' Emb tbl stbl e₁ hq₁] at hx
    dsimp only [Comp.inlR] at hx
    obtain ⟨v₁, hv₁, hx'⟩ := mem_gsupp_bind_elim' hx
    obtain rfl := eq_of_mem_gsupp_ret hv₁
    obtain ⟨_, _, hx''⟩ := mem_gsupp_bind_elim' hx'
    obtain rfl := eq_of_mem_gsupp_ret hx''
    rfl

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem qFree_fsTblAdv_of_isInl' {ιW : Type} (W : OracleSpec ιW)
    {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t) (h : ExprOps IsInlOp e) :
    qFree (fsTblAdv ℓ Pt C encT W) e = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    rcases o with o₁ | o₂
    · simp only [qFree, Bool.and_eq_true, Bool.not_eq_true', ih h.2, and_true]; rfl
    · exact nomatch h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp | tget _ _ iha ihb
  | letE _ _ iha ihb =>
    first
      | simp only [qFree, iha h.1, ihb h.2, Bool.and_self]
      | simp only [qFree, ihl h.1, ihp h.2, Bool.and_self]
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp only [qFree, ihc h.1, iha h.2.1, ihb h.2.2, Bool.and_self]

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem queriesIn_inlR_aux' {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'}
    (I' : Iface S' T') (Rt : RestQ S' T') {U : (Iface.addRest I' Rt).Tag → Prop}
    {Γ : List (Ty S')} {t : Ty S'} (c : Comp O' I' Γ t)
    (hc : QueriesIn (fun g => U (.inl g)) c) :
    QueriesIn U (Comp.inlR I' Rt c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1 hc.1, ih2 hc.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem exprOps_tbl_true' {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O' T') {P : {o : O'.Op // (tbl o).isSome = true} → Prop} (hP : ∀ x, P x)
    {Γ : List (Ty S')} {t : Ty S'} (e : Expr O' Γ t) :
    ExprOps (fun o => ∀ (h : (tbl o).isSome = true), P ⟨o, h⟩) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact ⟨fun h => hP ⟨o, h⟩, ih⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb => exact ⟨iha, ihb⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem compOps_tbl_true' {S' : Sig} {O' : Ops S'} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I' : Iface S' T₁}
    (tbl : OpQTbl O' T₂) {P : {o : O'.Op // (tbl o).isSome = true} → Prop} (hP : ∀ x, P x)
    {Γ : List (Ty S')} {t : Ty S'} (c : Comp O' I' Γ t) :
    CompOps (fun o => ∀ (h : (tbl o).isSome = true), P ⟨o, h⟩) c := by
  induction c with
  | ret e | sample _ e | query _ e => exact exprOps_tbl_true' tbl hP e
  | bind _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    exact ⟨exprOps_tbl_true' tbl hP b, ih1, ih2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    exact ⟨exprOps_tbl_true' tbl hP e, ih⟩
  | consumeFirstM _ l _ mk ih =>
    exact ⟨exprOps_tbl_true' tbl hP l, ih, exprOps_tbl_true' tbl hP mk⟩
  | foldM _ l z _ ih =>
    exact ⟨exprOps_tbl_true' tbl hP l, exprOps_tbl_true' tbl hP z, ih⟩

omit [DecidableEq Pt] in
private theorem compSafeAt_inlR_liftE_lWire' {w : ℕ} {hw : 0 < w}
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t) :
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
        (liftE (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw)) e)) := by
  refine compSafeAt_of_queriesIn
    (U₀ := fun g : (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)).Tag =>
      match g with | .inl (.inr (.inr _)) => False | _ => True)
    (fun g _ hg => ?_) _
    (queriesIn_inlR_aux' _ (padRestL ℓ Pt (WireG ℓ) fsCov) _
      (queriesIn_liftE e (exprOps_tbl_true' (fsTblAdv ℓ Pt C encT (WireG ℓ)) (fun _ => trivial) e)))
  rcases g with (o | ⟨_, hs⟩ | _) | r
  · trivial
  · exact nomatch hs
  · exact hg.elim
  · trivial

omit [DecidableEq Pt] in
private theorem compSafeAt_of_queriesIn_false_lWire {w : ℕ} {hw : 0 < w}
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    {Γ : List (Ty ASig)} {t : Ty ASig}
    (c : Comp AOps (wireOtccaTargetIface ℓ Pt) Γ t)
    (hc : QueriesIn (fun _ => False) c) :
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
        (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
          (reSampC (fsSampFn ℓ Pt w hw) c))) := by
  have hrc : QueriesIn (fun _ => False) (reSampC (fsSampFn ℓ Pt w hw) c) := by
    induction c with
    | ret _ | sample _ _ => trivial
    | query _ _ => exact hc
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 hc.1, ih2 hc.2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc
  refine compSafeAt_of_queriesIn
    (U₀ := fun g : (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)).Tag =>
      match g with | .inl (.inr (.inr _)) => False | _ => True)
    (fun g _ hg => by
      rcases g with (o | ⟨_, hs⟩ | _) | r <;> [trivial; exact nomatch hs; exact hg.elim; trivial])
    _ (queriesIn_inlR_aux' _ (padRestL ℓ Pt (WireG ℓ) fsCov) _
      (queriesIn_liftC (fun _ hs => nomatch hs) _
        (compOps_tbl_true' (fsTblAdv ℓ Pt C encT (WireG ℓ)) (fun _ => trivial) _) hrc))

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem exprOps_isInl_elimDynExpr
    {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOpsExt Γ t)
    (he : ExprOps (Sum.elim IsInlOp (fun _ => True)) e) :
    ExprOps IsInlOp (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o a ih =>
    rcases o with o₁ | (isB | odd)
    · exact ⟨he.1, ih he.2⟩
    · refine ⟨ih he.2, ?_⟩
      cases isB <;> trivial
    · refine ⟨ih he.2, ?_⟩
      cases odd <;> exact ⟨rfl, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩

omit [BitCodec Pt] in
private def swCondOpB0 :
    (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1).Op → Bool
  | .inl .saltOf | .inl .eqSalt | .inr (.inl .saltOf) | .inr (.inl .eqSalt) => true
  | _ => false

omit [BitCodec Pt] in
private theorem exprOps_swCond_inl_ext
    (o : (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1).Op)
    (ho : swCondOpB0 ℓ C encT o = true) :
    ExprOps (Sum.elim IsInlOp (fun _ => True)) ((lWireMacroBundleExt ℓ C encT).opMacro o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  all_goals first
    | exact absurd ho Bool.false_ne_true
    | exact ⟨rfl, trivial, trivial⟩
    | exact trivial

omit [BitCodec Pt] in
private theorem qFree_elimDynExpr_compilePureExpr_of_swCond
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)}
    {Δ : List (Ty ASig)} (ξ : ∀ ⦃u⦄, Var (mapPureCtx swBaseTy Γ ++ [IdsT ℓ Pt]) u → Var Δ u)
    (e : Expr (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) Γ t)
    (he : exprOpsB (swCondOpB0 ℓ C encT) e = true) :
    qFree (fsTblAdv ℓ Pt C encT (WireG ℓ))
      (Expr.renameM ξ
        (elimDynExpr (pureOpLiftFs ℓ Pt C encT)
          (compilePureExpr (lWireMacroBundleExt ℓ C encT) e))) = true :=
  qFree_fsTblAdv_of_isInl' ℓ C encT (WireG ℓ) _
    ((exprOps_renameM _ ξ).2
      (exprOps_isInl_elimDynExpr ℓ C encT _
        (exprOps_compilePureExpr_on (lWireMacroBundleExt ℓ C encT)
          (exprOps_swCond_inl_ext ℓ C encT) e (exprOps_of_exprOpsB _ e he))))

omit [BitCodec Pt] in
private def isIdsOp0 :
    (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1).Op → Bool
  | .inr (.inr .idsOf) => true
  | _ => false

omit [BitCodec Pt] in
private def isIdsHeadB0 :
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} →
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)} →
    Expr (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) Γ t → Bool
  | _, _, .op o aE => isIdsOp0 ℓ C encT o && exprOpsB (swCondOpB0 ℓ C encT) aE
  | _, _, _ => false

omit [BitCodec Pt] in
private def isIdsPairB0 :
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} →
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)} →
    Expr (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) Γ t → Bool
  | _, _, .pair e₁ _ => isIdsHeadB0 ℓ C encT e₁
  | _, _, _ => false

omit [DecidableEq Pt] [BitCodec Pt] in
private def IsCompiledDynIds
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} :
    (t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)) →
    Expr AOpsExt (mapPureCtx swBaseTy Γ) (mapTy swBaseTy t) → Prop
  | .base .idKeys, e₁' =>
    ∃ aE : Expr AOpsExt (mapPureCtx swBaseTy Γ) slotAdT,
      ExprOps (Sum.elim IsInlOp (fun _ => True)) aE ∧
      e₁' = .letE aE (Expr.wkTop1 (dynLIdsExpr (.fst (.fst (.snd (.var .zero))))))
  | _, _ => False

omit [BitCodec Pt] in
private theorem isIdsHeadB0_sound
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)}
    (e₁ : Expr (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) Γ t)
    (h : isIdsHeadB0 ℓ C encT e₁ = true) :
    IsCompiledDynIds ℓ C encT t (compilePureExpr (lWireMacroBundleExt ℓ C encT) e₁) := by
  cases e₁ with
  | op o aE =>
    simp only [isIdsHeadB0, Bool.and_eq_true] at h
    rcases o with _ | (_ | (_ | _ | _ | _))
    · exact nomatch h.1
    · exact nomatch h.1
    · exact ⟨compilePureExpr (lWireMacroBundleExt ℓ C encT) aE,
        exprOps_compilePureExpr_on (lWireMacroBundleExt ℓ C encT)
          (exprOps_swCond_inl_ext ℓ C encT) aE (exprOps_of_exprOpsB _ aE h.2), rfl⟩
    · exact nomatch h.1
    · exact nomatch h.1
    · exact nomatch h.1
  | _ => exact nomatch h

omit [DecidableEq Pt] [BitCodec Pt] in
private def IsCompiledDynIdsPair
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} :
    (t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)) →
    Expr AOpsExt (mapPureCtx swBaseTy Γ) (mapTy swBaseTy t) → Prop
  | .prod (.base .idKeys) t₂, e' =>
    ∃ (aE : Expr AOpsExt (mapPureCtx swBaseTy Γ) slotAdT)
      (e₂' : Expr AOpsExt (mapPureCtx swBaseTy Γ) (mapTy swBaseTy t₂)),
      ExprOps (Sum.elim IsInlOp (fun _ => True)) aE ∧
      e' = .pair (.letE aE (Expr.wkTop1 (dynLIdsExpr (.fst (.fst (.snd (.var .zero))))))) e₂'
  | _, _ => False

omit [BitCodec Pt] in
private theorem isIdsPairB0_sound
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)}
    (e : Expr (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) Γ t)
    (h : isIdsPairB0 ℓ C encT e = true) :
    IsCompiledDynIdsPair ℓ C encT t (compilePureExpr (lWireMacroBundleExt ℓ C encT) e) := by
  cases e with
  | @pair _ t₁ t₂ e₁ e₂ =>
    simp only [isIdsPairB0] at h
    have h₁ := isIdsHeadB0_sound ℓ C encT e₁ h
    rcases t₁ with b | _ | _ | _ | _ | _ | _ | _ <;> try exact h₁.elim
    cases b <;> try exact h₁.elim
    obtain ⟨aE, haE, heq⟩ := h₁
    exact ⟨aE, compilePureExpr (lWireMacroBundleExt ℓ C encT) e₂, haE,
      congrArg (fun x => Expr.pair x _) heq⟩
  | _ => exact nomatch h

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem dynLIdsExpr_elim_eval_length {Γ Δ : List (Ty ASig)}
    (ξ : ∀ ⦃u⦄, Var (Γ ++ [IdsT ℓ Pt]) u → Var Δ u)
    (tE : Expr AOpsExt Γ .nat) (ρ : Env Δ) :
    ((Expr.renameM ξ
      (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (dynLIdsExpr tE))).eval ρ).length = 66 := by
  have hk : ∀ (k₁ k₂ : IdentityKey),
      ((atomicFsOps ℓ Pt C encT).eval (Sum.inl (.bytesCat 33 33))
        ((atomicFsOps ℓ Pt C encT).eval (Sum.inl .idKeySerialize) k₁,
         (atomicFsOps ℓ Pt C encT).eval (Sum.inl .idKeySerialize) k₂)).length = 66 := fun k₁ k₂ => by
    change ((lIds (idsOf k₁ k₂) 1).toList).length = 66
    exact (lIds (idsOf k₁ k₂) 1).toList_length
  have hite : ∀ (c : Prop) [Decidable c] (a b : List (BitVec 8)),
      a.length = 66 → b.length = 66 → (if c then a else b).length = 66 := by
    intro c _ a b ha hb; split_ifs <;> assumption
  dsimp only [dynLIdsExpr, dynLIds66E, elimDynExpr, pureOpLiftFs, Expr.renameM, Expr.eval]
  exact hite _ _ _ (hk _ _) (hk _ _)

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem wkTop1_dynLIdsExpr_eq {Γ : List (Ty ASig)} :
    Expr.wkTop1 (Γ := Γ)
      (dynLIdsExpr (O := AOps) (Γ := [slotAdT])
        (.fst (.fst (.snd (.var (.zero : Var [slotAdT] slotAdT)))))) =
    dynLIdsExpr (O := AOps) (Γ := slotAdT :: Γ)
      (.fst (.fst (.snd (.var (.zero : Var (slotAdT :: Γ) slotAdT))))) := rfl

omit [DecidableEq Pt] in
private theorem dynLWireQuery_safeAt {w : ℕ} {hw : 0 < w}
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    (g : OTCCATag) {Γ Δ : List (Ty ASig)} (ξ : ∀ ⦃u⦄, Var (Γ ++ [IdsT ℓ Pt]) u → Var Δ u)
    (aE : Expr AOpsExt Γ slotAdT) (haE : ExprOps (Sum.elim IsInlOp (fun _ => True)) aE)
    {t₂ : Ty ASig} (ht : Ty.prod (B 66) t₂ = (wireOtccaTargetIfaceR ℓ Pt w hw).dom g)
    (e₂ : Expr AOpsExt Γ t₂) :
    let e₁ : Expr AOps Δ (B 66) :=
      Expr.renameM ξ (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (.letE aE (Expr.wkTop1 (dynLIdsExpr (.fst (.fst (.snd (.var .zero))))))))
    let e₂' : Expr AOps Δ t₂ := Expr.renameM ξ (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e₂)
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
        (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
          (.bind (.ret (ht ▸ Expr.pair e₁ e₂'))
            (Comp.query (I := wireOtccaTargetIfaceR ℓ Pt w hw) g (.var .zero))))) := by
  intro e₁ e₂'
  have he₁_inl : ExprOps IsInlOp e₁ :=
    (exprOps_renameM _ ξ).2 (exprOps_isInl_elimDynExpr ℓ C encT _
      ⟨haE, (exprOps_renameM _ _).2 ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩)
  have hq₁ : qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) e₁ = true := qFree_fsTblAdv_of_isInl' ℓ C encT (WireG ℓ) e₁ he₁_inl
  have he₁_len : ∀ ρ : Env Δ, (e₁.eval ρ).length = 66 := fun ρ => by
    dsimp only [e₁]; rw [wkTop1_dynLIdsExpr_eq ℓ C encT]; dsimp only [elimDynExpr, Expr.renameM, Expr.eval]
    exact dynLIdsExpr_elim_eval_length ℓ C encT (Γ := slotAdT :: Γ) (liftRen ξ) _ _
  have hAd66 : ∀ (ρ : Env Δ) (x : (Ty.prod (B 66) t₂).denote),
      x ∈ gsupp (Iface.addRest (withOpQ (wireOtccaTargetIfaceR ℓ Pt w hw)
          (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
          (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))) (padRestL ℓ Pt (WireG ℓ) fsCov)) A
        (wireEval (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
          (liftE (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
            (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
            (.pair e₁ e₂'))) ρ) → x.1.length = 66 := fun ρ x hx => by
    have hfst := gsupp_inlR_liftE_pair_fst' (wireOtccaTargetIfaceR ℓ Pt w hw)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
      (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw)) (padRestL ℓ Pt (WireG ℓ) fsCov) A e₁ e₂' hq₁ ρ x hx
    rw [hfst]; exact he₁_len ρ
  cases g with
  | enc =>
    cases ht
    exact ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A (.pair e₁ e₂'),
      Or.inr (BindQueryVar0.mk (I := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))
        (.inl (.inr (.inr .enc))) _ fun ρ x hx => hAd66 ρ x hx)⟩
  | dec =>
    cases ht
    exact ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A (.pair e₁ e₂'),
      Or.inr (BindQueryVar0.mk (I := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))
        (.inl (.inr (.inr .dec))) _ fun ρ x hx => hAd66 ρ x hx)⟩

omit [BitCodec Pt] in
private def lWireCompSafeB0 :
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} →
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)} →
    Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
      (CryptoGames.AEAD.Costed.wireRedIface Pt ℓ) Γ t → Bool
  | _, _, .ret _ => true
  | _, _, .sample _ _ => true
  | _, _, .bind c k => lWireCompSafeB0 c && lWireCompSafeB0 k
  | _, _, .ite b c d =>
    exprOpsB (swCondOpB0 ℓ C encT) b && (lWireCompSafeB0 c && lWireCompSafeB0 d)
  | _, _, .caseOpt e n s =>
    exprOpsB (swCondOpB0 ℓ C encT) e && (lWireCompSafeB0 n && lWireCompSafeB0 s)
  | _, _, .caseSum e l r =>
    exprOpsB (swCondOpB0 ℓ C encT) e && (lWireCompSafeB0 l && lWireCompSafeB0 r)
  | _, _, .query _ e => isIdsPairB0 ℓ C encT e
  | _, _, _ => false

private theorem compSafeAt_dynLWireComp {w : ℕ} (hw : 0 < w)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    {t : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)}
    (c : Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
      (CryptoGames.AEAD.Costed.wireRedIface Pt ℓ) Γ t)
    (hc : lWireCompSafeB0 ℓ C encT c = true)
    {Δ : List (Ty ASig)} (ξ : ∀ ⦃u⦄, Var (mapPureCtx swBaseTy Γ ++ [IdsT ℓ Pt]) u → Var Δ u) :
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
        (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
          (reSampC (fsSampFn ℓ Pt w hw)
            (Comp.renameM ξ
              (elimDynComp (pureOpLiftFs ℓ Pt C encT)
                (compilePureComp (lWireMacroBundleExt ℓ C encT) c)))))) := by
  induction c generalizing Δ with
  | ret _ => exact compSafeAt_inlR_liftE_lWire' ℓ C encT A _
  | sample s _ =>
    refine compSafeAt_of_queriesIn_false_lWire ℓ C encT A _ ⟨trivial, ?_⟩
    rcases s with e0 | (_ | _ | e0)
    · exact nomatch e0
    · trivial
    · trivial
    · exact nomatch e0
  | bind _ _ ihc ihk =>
    simp only [lWireCompSafeB0, Bool.and_eq_true] at hc
    exact ⟨ihc hc.1 ξ, Or.inl (ihk hc.2 (liftRen ξ))⟩
  | ite b _ _ ihc ihd =>
    simp only [lWireCompSafeB0, Bool.and_eq_true] at hc
    have hq := qFree_elimDynExpr_compilePureExpr_of_swCond ℓ C encT ξ b hc.1
    simp only [compilePureComp, elimDynComp, Comp.renameM, reSampC, liftC, hq, ↓reduceIte, Comp.inlR]
    exact ⟨ihc hc.2.1 ξ, ihd hc.2.2 ξ⟩
  | caseOpt e _ _ ihn ihs =>
    simp only [lWireCompSafeB0, Bool.and_eq_true] at hc
    have hq := qFree_elimDynExpr_compilePureExpr_of_swCond ℓ C encT ξ e hc.1
    simp only [compilePureComp, elimDynComp, Comp.renameM, reSampC, liftC, hq, ↓reduceIte, Comp.inlR]
    exact ⟨ihn hc.2.1 ξ, ihs hc.2.2 (liftRen ξ)⟩
  | caseSum e _ _ ihl ihr =>
    simp only [lWireCompSafeB0, Bool.and_eq_true] at hc
    have hq := qFree_elimDynExpr_compilePureExpr_of_swCond ℓ C encT ξ e hc.1
    simp only [compilePureComp, elimDynComp, Comp.renameM, reSampC, liftC, hq, ↓reduceIte, Comp.inlR]
    exact ⟨ihl hc.2.1 (liftRen ξ), ihr hc.2.2 (liftRen ξ)⟩
  | query g e =>
    simp only [lWireCompSafeB0] at hc
    have hp := isIdsPairB0_sound ℓ C encT e hc
    cases g with
    | enc =>
      obtain ⟨aE, e₂', haE, heq⟩ := hp
      change CompSafeAt A (lWireAd66 (C := C) (encT := encT))
        (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
          (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
            (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
            (.bind (.ret (Expr.renameM ξ
                (elimDynExpr (pureOpLiftFs ℓ Pt C encT)
                  (compilePureExpr (lWireMacroBundleExt ℓ C encT) e))))
              (Comp.query (I := wireOtccaTargetIfaceR ℓ Pt w hw) .enc (.var .zero)))))
      rw [heq]
      exact dynLWireQuery_safeAt ℓ C encT A .enc ξ aE haE rfl e₂'
    | dec =>
      obtain ⟨aE, e₂', haE, heq⟩ := hp
      change CompSafeAt A (lWireAd66 (C := C) (encT := encT))
        (Comp.inlR _ (padRestL ℓ Pt (WireG ℓ) fsCov)
          (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
            (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
            (.bind (.ret (Expr.renameM ξ
                (elimDynExpr (pureOpLiftFs ℓ Pt C encT)
                  (compilePureExpr (lWireMacroBundleExt ℓ C encT) e))))
              (Comp.query (I := wireOtccaTargetIfaceR ℓ Pt w hw) .dec (.var .zero)))))
      rw [heq]
      exact dynLWireQuery_safeAt ℓ C encT A .dec ξ aE haE rfl e₂'
  | _ => exact nomatch hc

private theorem compSafeAt_compilePureRed_lWire {w : ℕ} (hw : 0 < w)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    (R₀ : CostedReduction
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.saltWireOps
        C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.wireRedIface Pt ℓ)
      (CryptoGames.AEADScheme.otccaSpec
        (ℕ × Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
        (Plain ℓ) CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec Pt ℓ)
      .unit .unit .bool .bool)
    (hi : lWireCompSafeB0 ℓ C encT R₀.init = true)
    (hh : lWireCompSafeB0 ℓ C encT R₀.handle = true)
    (hf : lWireCompSafeB0 ℓ C encT R₀.finish = true) :
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw)
        (elimDynRed (pureOpLiftFs ℓ Pt C encT)
          (compilePureRed (slotOtccaCodec ℓ Pt) (lWireMacroBundleExt ℓ C encT) R₀)))
    CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.init ∧
      CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.handle ∧
      CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.finish := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A _,
      Or.inl ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A _,
        Or.inl ⟨compSafeAt_dynLWireComp ℓ C encT hw A R₀.init hi ren2,
          Or.inl (compSafeAt_inlR_liftE_lWire' ℓ C encT A _)⟩⟩⟩
  · exact ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A _,
      Or.inl ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A _,
        Or.inl ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A _,
          Or.inl ⟨compSafeAt_dynLWireComp ℓ C encT hw A R₀.handle hh ren3,
            Or.inl (compSafeAt_inlR_liftE_lWire' ℓ C encT A _)⟩⟩⟩⟩
  · exact ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A _,
      Or.inl ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A _,
        Or.inl ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A _,
          Or.inl (compSafeAt_dynLWireComp ℓ C encT hw A R₀.finish hf ren3)⟩⟩⟩

private theorem compSafeAt_dynFsLWireRedExt {w qR : ℕ} (hw : 0 < w)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    (X : CostedReduction AOpsExt (wireOtccaTargetIface ℓ Pt) _ (slotOtccaCodec ℓ Pt)
      .unit .unit .bool .bool)
    (hX : X = fsLWireRedAtomicExt (Pt := Pt) ℓ C encT qR ∨
      X = liftStaticRed
        (fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).lWireRed) :
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (elimDynRed (pureOpLiftFs ℓ Pt C encT) X))
    CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.init ∧
      CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.handle ∧
      CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.finish := by
  intro R
  rcases hX with rfl | rfl
  · dsimp only [fsLWireRedAtomicExt]
    exact compSafeAt_compilePureRed_lWire ℓ C encT hw A
      (CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg
        C clampedProtoSignalCodec ℓ encT defaultIdOf 1 0 qR) rfl rfl rfl
  · have hQ : RedQueriesIn (fun _ => False)
        (elimDynRed (pureOpLiftFs ℓ Pt C encT)
          (liftStaticRed
            (fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).lWireRed)) :=
      redQueriesIn_elimDynRed (pureOpLiftFs ℓ Pt C encT) ⟨trivial, trivial, trivial⟩
    exact ⟨compSafeAt_of_queriesIn_false_lWire ℓ C encT A _ hQ.init,
      compSafeAt_of_queriesIn_false_lWire ℓ C encT A _ hQ.handle,
      compSafeAt_of_queriesIn_false_lWire ℓ C encT A _ hQ.finish⟩

/-- **Unconditional `CompSafeAt` on all three phases of lifted re-sampled `dynFsLWireRed`.** -/
theorem dynFsLWireRedR_safeAt {w : ℕ} (hw : 0 < w) (qR : ℕ)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))) :
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsLWireRed (Pt := Pt) ℓ C encT qR))
    CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.init ∧
      CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.handle ∧
      CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.finish :=
  compSafeAt_dynFsLWireRedExt ℓ C encT hw A (dynFsLWireRedExt (Pt := Pt) ℓ C encT qR)
    (by dsimp only [dynFsLWireRedExt]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl])


end DynLWireRetract

/-! ### `isLeft ∧ lWireAd66` Companion for `dynFsLWireRed` -/

section DynLWireIsLeft

variable {Pt : Type} [DecidableEq Pt] (ℓ : ℕ) (C : Crypto) (encT : Pt → PublicKey)

private theorem compSafeAt_and_queriesIn {S' : Sig} {O' : Ops S'} {ι' : Type}
    {T' : OracleSpec ι'} {I' : Iface S' T'}
    {A : AnsPred I'} {U₀ : I'.Tag → Prop} {U : (g : I'.Tag) → (I'.dom g).denote → Prop} :
    ∀ {Γ : List (Ty S')} {t : Ty S'} (c : Comp O' I' Γ t),
      CompSafeAt A U c → QueriesIn U₀ c → CompSafeAt A (fun g x => U₀ g ∧ U g x) c
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, hs, hq => fun ρ => ⟨hq, hs ρ⟩
  | _, _, .bind c k, hs, hq =>
    ⟨compSafeAt_and_queriesIn c hs.1 hq.1,
      match hs.2 with
      | Or.inl hsk => Or.inl (compSafeAt_and_queriesIn k hsk hq.2)
      | Or.inr ⟨g, c₀, hsupp⟩ => Or.inr ⟨g, c₀, fun ρ x hx => ⟨hq.2, hsupp ρ x hx⟩⟩⟩
  | _, _, .ite _ c d, hs, hq =>
    ⟨compSafeAt_and_queriesIn c hs.1 hq.1, compSafeAt_and_queriesIn d hs.2 hq.2⟩
  | _, _, .caseOpt _ n s, hs, hq =>
    ⟨compSafeAt_and_queriesIn n hs.1 hq.1, compSafeAt_and_queriesIn s hs.2 hq.2⟩
  | _, _, .caseSum _ l r, hs, hq =>
    ⟨compSafeAt_and_queriesIn l hs.1 hq.1, compSafeAt_and_queriesIn r hs.2 hq.2⟩
  | _, _, .iter _ _ body, hs, hq => compSafeAt_and_queriesIn body hs hq
  | _, _, .findM _ _ p, hs, hq => compSafeAt_and_queriesIn p hs hq
  | _, _, .anyM _ _ p, hs, hq => compSafeAt_and_queriesIn p hs hq
  | _, _, .mapM _ _ f, hs, hq => compSafeAt_and_queriesIn f hs hq
  | _, _, .consumeFirstM _ _ p _, hs, hq => compSafeAt_and_queriesIn p hs hq
  | _, _, .foldM _ _ _ f, hs, hq => compSafeAt_and_queriesIn f hs hq

private theorem queriesIn_inlR_isLeft {S' : Sig} {O' : Ops S'} {ι' : Type}
    {T' : OracleSpec ι'} (I' : Iface S' T') (Rt : RestQ S' T') :
    ∀ {Γ : List (Ty S')} {t : Ty S'} (c : Comp O' I' Γ t),
      QueriesIn (fun g : (Iface.addRest I' Rt).Tag => g.isLeft = true) (Comp.inlR I' Rt c)
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    ⟨queriesIn_inlR_isLeft I' Rt c, queriesIn_inlR_isLeft I' Rt k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
    queriesIn_inlR_isLeft I' Rt b

/-- **Unconditional `g.isLeft = true ∧ lWireAd66` `CompSafeAt` on all three phases of lifted
re-sampled `dynFsLWireRed`** (directly matching `FsSimBase.wireOtccaQC_okAt`). -/
theorem dynFsLWireRedR_safeAt_isLeft [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))) :
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsLWireRed (Pt := Pt) ℓ C encT qR))
    CompSafeAt A (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x) R.init ∧
      CompSafeAt A (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x) R.handle ∧
      CompSafeAt A (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x) R.finish := by
  obtain ⟨hI, hH, hF⟩ := dynFsLWireRedR_safeAt (Pt := Pt) ℓ C encT hw qR A
  exact ⟨compSafeAt_and_queriesIn _ hI (queriesIn_inlR_isLeft _ _ _),
    compSafeAt_and_queriesIn _ hH (queriesIn_inlR_isLeft _ _ _),
    compSafeAt_and_queriesIn _ hF (queriesIn_inlR_isLeft _ _ _)⟩


end DynLWireIsLeft

end Group4AFs

/-! ## 3. Group 4B: MultiFS Router & 3 Stage-2 Reductions (`9–11/13`) -/

section RouterExt

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (lam : Pt)

local notation "SigA" => (atomicSig ℓ Pt)
local notation "OpsFsExt" => dynExtOps (atomicFsOps ℓ Pt C encT)
local notation "OpsF" => (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "OpsFExt" => dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "IfaceF" => (fsaeadHeaderIface ℓ Pt)

@[expose] def liftFsExprExt {Γ : List (Ty SigA)} {t : Ty SigA} :
    Expr OpsFsExt Γ t → Expr OpsFExt Γ t
  | .var v => .var v
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .add a b => .add (liftFsExprExt a) (liftFsExprExt b)
  | .sub a b => .sub (liftFsExprExt a) (liftFsExprExt b)
  | .mulK k a => .mulK k (liftFsExprExt a)
  | .divK k a => .divK k (liftFsExprExt a)
  | .modK k a => .modK k (liftFsExprExt a)
  | .lt a b => .lt (liftFsExprExt a) (liftFsExprExt b)
  | .eqN a b => .eqN (liftFsExprExt a) (liftFsExprExt b)
  | .not a => .not (liftFsExprExt a)
  | .and a b => .and (liftFsExprExt a) (liftFsExprExt b)
  | .ite c a b => .ite (liftFsExprExt c) (liftFsExprExt a) (liftFsExprExt b)
  | .pair a b => .pair (liftFsExprExt a) (liftFsExprExt b)
  | .fst a => .fst (liftFsExprExt a)
  | .snd a => .snd (liftFsExprExt a)
  | .inl a => .inl (liftFsExprExt a)
  | .inr a => .inr (liftFsExprExt a)
  | .none => .none
  | .some a => .some (liftFsExprExt a)
  | .caseOpt e n s => .caseOpt (liftFsExprExt e) (liftFsExprExt n) (liftFsExprExt s)
  | .caseSum e l r => .caseSum (liftFsExprExt e) (liftFsExprExt l) (liftFsExprExt r)
  | .letE e b => .letE (liftFsExprExt e) (liftFsExprExt b)
  | .op (Sum.inl o) a =>
    @Expr.op SigA OpsFExt _ (Sum.inl (Sum.inl o)) (liftFsExprExt a)
  | .op (Sum.inr (.idKey isB)) a =>
    @Expr.op SigA OpsFExt _ (Sum.inr (.idKey isB)) (liftFsExprExt a)
  | .op (Sum.inr (.lIds66 odd)) a =>
    @Expr.op SigA OpsFExt _ (Sum.inr (.lIds66 odd)) (liftFsExprExt a)
  | .nil => .nil
  | .cons x l => .cons (liftFsExprExt x) (liftFsExprExt l)
  | .len l => .len (liftFsExprExt l)
  | .take n l => .take (liftFsExprExt n) (liftFsExprExt l)
  | .appendL K a b => .appendL K (liftFsExprExt a) (liftFsExprExt b)
  | .findB K l p => .findB K (liftFsExprExt l) (liftFsExprExt p)
  | .anyB K l p => .anyB K (liftFsExprExt l) (liftFsExprExt p)
  | .mapB K l f => .mapB K (liftFsExprExt l) (liftFsExprExt f)
  | .foldrB K l z f => .foldrB K (liftFsExprExt l) (liftFsExprExt z) (liftFsExprExt f)
  | .tconst a => .tconst (liftFsExprExt a)
  | .tget m i => .tget (liftFsExprExt m) (liftFsExprExt i)
  | .tset m i a => .tset (liftFsExprExt m) (liftFsExprExt i) (liftFsExprExt a)

@[expose] def liftBaseSampExt {Γ : List (Ty SigA)}
    (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr OpsFExt Γ ((atomicBaseSamplers ℓ Pt).sDom s)) :
    Comp OpsFExt IfaceF Γ ((atomicBaseSamplers ℓ Pt).sTy s) :=
  match s with
  | .bool => Comp.sample (O := OpsFExt) (I := IfaceF) .bool e
  | .index N => Comp.sample (O := OpsFExt) (I := IfaceF) (.index N) e
  | .base .bv128 => Comp.sample (O := OpsFExt) (I := IfaceF) (.base .bv128) e
  | .base .bv256 => Comp.sample (O := OpsFExt) (I := IfaceF) (.base .bv256) e
  | .base .bv512 => Comp.sample (O := OpsFExt) (I := IfaceF) (.base .bv512) e

@[expose] def liftFsCoinCompExt {Γ : List (Ty SigA)} {t : Ty SigA} :
    Comp OpsFsExt (coinOnlyBaseIface ℓ Pt) Γ t → Comp OpsFExt IfaceF Γ t
  | .ret e => .ret (liftFsExprExt ℓ Pt C Dh encPt encT lam e)
  | .bind c k => .bind (liftFsCoinCompExt c) (liftFsCoinCompExt k)
  | .ite b c d =>
    .ite (liftFsExprExt ℓ Pt C Dh encPt encT lam b) (liftFsCoinCompExt c) (liftFsCoinCompExt d)
  | .caseOpt e n s =>
    .caseOpt (liftFsExprExt ℓ Pt C Dh encPt encT lam e) (liftFsCoinCompExt n) (liftFsCoinCompExt s)
  | .caseSum e l r =>
    .caseSum (liftFsExprExt ℓ Pt C Dh encPt encT lam e) (liftFsCoinCompExt l) (liftFsCoinCompExt r)
  | .sample s e =>
    liftBaseSampExt ℓ Pt C Dh encPt encT lam s (liftFsExprExt ℓ Pt C Dh encPt encT lam e)
  | .query g _ => nomatch g
  | .iter n e body =>
    .iter n (liftFsExprExt ℓ Pt C Dh encPt encT lam e) (liftFsCoinCompExt body)
  | .findM K l p =>
    .findM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l) (liftFsCoinCompExt p)
  | .anyM K l p =>
    .anyM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l) (liftFsCoinCompExt p)
  | .mapM K l f =>
    .mapM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l) (liftFsCoinCompExt f)
  | .consumeFirstM K l p mk =>
    .consumeFirstM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l) (liftFsCoinCompExt p)
      (liftFsExprExt ℓ Pt C Dh encPt encT lam mk)
  | .foldM K l z f =>
    .foldM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l)
      (liftFsExprExt ℓ Pt C Dh encPt encT lam z) (liftFsCoinCompExt f)

@[expose] def liftFsSlotCompExt {Γ : List (Ty SigA)} {t : Ty SigA} :
    Comp OpsFsExt (slotOtccaTargetIface ℓ Pt) Γ t →
      Comp OpsFExt (slotOtccaTargetIface ℓ Pt) Γ t
  | .ret e => .ret (liftFsExprExt ℓ Pt C Dh encPt encT lam e)
  | .bind c k => .bind (liftFsSlotCompExt c) (liftFsSlotCompExt k)
  | .ite b c d =>
    .ite (liftFsExprExt ℓ Pt C Dh encPt encT lam b) (liftFsSlotCompExt c) (liftFsSlotCompExt d)
  | .caseOpt e n s =>
    .caseOpt (liftFsExprExt ℓ Pt C Dh encPt encT lam e) (liftFsSlotCompExt n) (liftFsSlotCompExt s)
  | .caseSum e l r =>
    .caseSum (liftFsExprExt ℓ Pt C Dh encPt encT lam e) (liftFsSlotCompExt l) (liftFsSlotCompExt r)
  | .sample s e =>
    Comp.sample (O := OpsFExt) (I := slotOtccaTargetIface ℓ Pt) s
      (liftFsExprExt ℓ Pt C Dh encPt encT lam e)
  | .query g e =>
    Comp.query (O := OpsFExt) (I := slotOtccaTargetIface ℓ Pt) g
      (liftFsExprExt ℓ Pt C Dh encPt encT lam e)
  | .iter n e body =>
    .iter n (liftFsExprExt ℓ Pt C Dh encPt encT lam e) (liftFsSlotCompExt body)
  | .findM K l p =>
    .findM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l) (liftFsSlotCompExt p)
  | .anyM K l p =>
    .anyM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l) (liftFsSlotCompExt p)
  | .mapM K l f =>
    .mapM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l) (liftFsSlotCompExt f)
  | .consumeFirstM K l p mk =>
    .consumeFirstM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l) (liftFsSlotCompExt p)
      (liftFsExprExt ℓ Pt C Dh encPt encT lam mk)
  | .foldM K l z f =>
    .foldM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l)
      (liftFsExprExt ℓ Pt C Dh encPt encT lam z) (liftFsSlotCompExt f)

@[expose] def liftNoQuerySlotCompExt {Γ : List (Ty SigA)} {t : Ty SigA}
    (dflt : Expr OpsFExt [] (.opt wireSaltCtT))
    (dfltM : Expr OpsFExt [] (.opt PlainT)) :
    Comp OpsFsExt (slotOtccaTargetIface ℓ Pt) Γ t → Comp OpsFExt IfaceF Γ t
  | .ret e => .ret (liftFsExprExt ℓ Pt C Dh encPt encT lam e)
  | .bind c k => .bind (liftNoQuerySlotCompExt dflt dfltM c) (liftNoQuerySlotCompExt dflt dfltM k)
  | .ite b c d =>
    .ite (liftFsExprExt ℓ Pt C Dh encPt encT lam b)
      (liftNoQuerySlotCompExt dflt dfltM c) (liftNoQuerySlotCompExt dflt dfltM d)
  | .caseOpt e n s =>
    .caseOpt (liftFsExprExt ℓ Pt C Dh encPt encT lam e)
      (liftNoQuerySlotCompExt dflt dfltM n) (liftNoQuerySlotCompExt dflt dfltM s)
  | .caseSum e l r =>
    .caseSum (liftFsExprExt ℓ Pt C Dh encPt encT lam e)
      (liftNoQuerySlotCompExt dflt dfltM l) (liftNoQuerySlotCompExt dflt dfltM r)
  | .sample s e =>
    liftBaseSampExt ℓ Pt C Dh encPt encT lam s (liftFsExprExt ℓ Pt C Dh encPt encT lam e)
  | .query OTCCATag.enc _ => .ret (dflt.renameM renEmpty)
  | .query OTCCATag.dec _ => .ret (dfltM.renameM renEmpty)
  | .iter n e body =>
    .iter n (liftFsExprExt ℓ Pt C Dh encPt encT lam e) (liftNoQuerySlotCompExt dflt dfltM body)
  | .findM K l p =>
    .findM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l) (liftNoQuerySlotCompExt dflt dfltM p)
  | .anyM K l p =>
    .anyM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l) (liftNoQuerySlotCompExt dflt dfltM p)
  | .mapM K l f =>
    .mapM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l) (liftNoQuerySlotCompExt dflt dfltM f)
  | .consumeFirstM K l p mk =>
    .consumeFirstM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l)
      (liftNoQuerySlotCompExt dflt dfltM p) (liftFsExprExt ℓ Pt C Dh encPt encT lam mk)
  | .foldM K l z f =>
    .foldM K (liftFsExprExt ℓ Pt C Dh encPt encT lam l)
      (liftFsExprExt ℓ Pt C Dh encPt encT lam z) (liftNoQuerySlotCompExt dflt dfltM f)

omit [SampleableType Pt] in
private theorem instDynExpr_liftFsExprExt (idA idB : IdentityKey) {Γ : List (Ty SigA)} {t : Ty SigA}
    (e : Expr OpsFsExt Γ t) :
    instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      liftFsExpr (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB e) := by
  induction e with
  | op o a ih =>
    rcases o with o | (isB | odd)
    · exact congrArg (@Expr.op SigA OpsF _ (Sum.inl o)) ih
    · exact congrArg (@Expr.op SigA OpsF _ (Sum.inl (Sum.inl .idKeyOfPbytes)))
        (congrArg (@Expr.op SigA OpsF _ (Sum.inl (Sum.inl
          (.pbytesLit 32 (CryptoVerification.E2E.vecU8 (if isB then idB else idA).publicKey.bytes)))))
          ih)
    · exact congrArg (@Expr.op SigA OpsF _ (Sum.inl (Sum.inl
        (.bytesLit 66 (CryptoGames.Ratchet.LibsignalInst.lIds (idsOf idA idB)
          (if odd then 1 else 0)).toList)))) ih
  | _ => simp only [liftFsExprExt, instDynExpr, liftFsExpr, *]

private theorem instDynComp_liftBaseSampExt (idA idB : IdentityKey) {Γ : List (Ty SigA)}
    (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr OpsFExt Γ ((atomicBaseSamplers ℓ Pt).sDom s)) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (liftBaseSampExt ℓ Pt C Dh encPt encT lam s e) =
      liftBaseSamp s (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e) := by
  rcases s with _ | _ | (_ | _ | _) <;> rfl

private theorem instDynComp_liftFsCoinCompExt (idA idB : IdentityKey)
    {Γ : List (Ty SigA)} {t : Ty SigA} (c : Comp OpsFsExt (coinOnlyBaseIface ℓ Pt) Γ t) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) =
      liftFsCoinComp (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c) := by
  induction c with
  | query g _ => exact nomatch g
  | sample s e =>
    simp only [liftFsCoinCompExt, liftFsCoinComp, instDynComp,
      instDynComp_liftBaseSampExt, instDynExpr_liftFsExprExt]
  | _ =>
    simp only [liftFsCoinCompExt, liftFsCoinComp, instDynComp, instDynExpr_liftFsExprExt, *]

private theorem instDynComp_liftFsSlotCompExt (idA idB : IdentityKey)
    {Γ : List (Ty SigA)} {t : Ty SigA} (c : Comp OpsFsExt (slotOtccaTargetIface ℓ Pt) Γ t) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
      liftFsSlotComp (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c) := by
  induction c <;>
    simp only [liftFsSlotCompExt, liftFsSlotComp, instDynComp, instDynExpr_liftFsExprExt, *]

private theorem instDynComp_liftNoQuerySlotCompExt (idA idB : IdentityKey)
    {Γ : List (Ty SigA)} {t : Ty SigA}
    (c : Comp OpsFsExt (slotOtccaTargetIface ℓ Pt) Γ t) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) =
      liftNoQuerySlotComp .none .none
        (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c) := by
  induction c with
  | query g _ =>
    cases g <;> simp only [liftNoQuerySlotCompExt, liftNoQuerySlotComp, instDynComp,
      instDynExpr_renameM, instDynExpr]
  | sample s e =>
    simp only [liftNoQuerySlotCompExt, liftNoQuerySlotComp, instDynComp,
      instDynComp_liftBaseSampExt, instDynExpr_liftFsExprExt]
  | _ =>
    simp only [liftNoQuerySlotCompExt, liftNoQuerySlotComp, instDynComp,
      instDynExpr_liftFsExprExt, *]

@[expose] def initHybSessStExprExt : Expr OpsFExt [.bool] (hybSessStTy ℓ Pt) :=
  liftFsExprExt ℓ Pt C Dh encPt encT lam
    (compilePureExpr (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (Γ := [.bool])
      (.pair
        (CryptoGames.FSAEAD.Thm5.Costed.initHSE
          (CK := BitVec 256) (MK := BitVec 256)
          (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt) (.var .zero))
        (.inl .unit)))

@[expose] def realTrStepExt (jPos mSlot : ℕ) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT PlainT, hybSessStTy ℓ Pt]
      (.prod (.opt lctT) (hybSessStTy ℓ Pt)) :=
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
  let G := lChainPRG C.F
  let ideal := lIdeal C clampedProtoSignalCodec ℓ encT
  let I₀ := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface
      (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
    (CryptoGames.OTCCA.Costed.idealSamplers
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ct) ideal 1)
  let sIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
    Comp.sample (I := I₀.withSamp _) (Sum.inl (Sum.inr ())) a
  let src : Comp _ (I₀.withSamp _)
      [.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg),
       CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (CryptoGames.FSAEAD.Thm5.Costed.transmitBody ae G 1 1
        maxForwardJumps jPos mSlot sIdeal (some (fun x => sIdeal (.fst x))))
  liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def realChStepExt (jPos mSlot : ℕ) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT (.prod PlainT PlainT), hybSessStTy ℓ Pt]
      (.prod (.opt lctT) (hybSessStTy ℓ Pt)) :=
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
  let G := lChainPRG C.F
  let ideal := lIdeal C clampedProtoSignalCodec ℓ encT
  let I₀ := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface
      (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
    (CryptoGames.OTCCA.Costed.idealSamplers
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ct) ideal 1)
  let sIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
    Comp.sample (I := I₀.withSamp _) (Sum.inl (Sum.inr ())) a
  let src : Comp _ (I₀.withSamp _)
      [.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)),
       CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (CryptoGames.FSAEAD.Thm5.Costed.challengeBody ae G 1 1
        maxForwardJumps jPos mSlot sIdeal (some (fun x => sIdeal (.fst x))))
  liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def realCsStepExt (qSim : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.unit, hybSessStTy ℓ Pt]
      (.prod (.opt fsSendStT) (hybSessStTy ℓ Pt)) :=
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
  let G := lChainPRG C.F
  let ideal := lIdeal C clampedProtoSignalCodec ℓ encT
  let I₀ := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface
      (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
    (CryptoGames.OTCCA.Costed.idealSamplers
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ct) ideal 1)
  let src : Comp _ (I₀.withSamp _)
      [.unit, CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt CryptoGames.FSAEAD.Costed.rssTy) CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
    .bind (.ret (.var (.succ .zero)))
      (CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (I₀ := I₀) ae G 1 1 qSim la)
  liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def realDlStepExt (qSim jPos mSlot : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, hybSessStTy ℓ Pt]
      (.prod (.opt (fsRrT PlainT)) (hybSessStTy ℓ Pt)) :=
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
  let G := lChainPRG C.F
  let ideal := lIdeal C clampedProtoSignalCodec ℓ encT
  let I₀ := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface
      (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
    (CryptoGames.OTCCA.Costed.idealSamplers
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ct) ideal 1)
  let src : Comp _ (I₀.withSamp _)
      [.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)),
       CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) ae G 1 1
        maxForwardJumps qSim jPos mSlot la (some (fun _ => .ret .none)))
  liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def realIjStepExt (qSim jPos mSlot : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, hybSessStTy ℓ Pt]
      (.prod (.opt (fsRrT PlainT)) (hybSessStTy ℓ Pt)) :=
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
  let G := lChainPRG C.F
  let ideal := lIdeal C clampedProtoSignalCodec ℓ encT
  let I₀ := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface
      (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
    (CryptoGames.OTCCA.Costed.idealSamplers
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ct) ideal 1)
  let src : Comp _ (I₀.withSamp _)
      [.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)),
       CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) ae G 1 1
        maxForwardJumps qSim jPos mSlot la (some (fun _ => .ret .none)))
  liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def slotOtccaImplExt (nf : Bool) (qSim : ℕ) :
    (g : OTCCATag) →
      Comp OpsFExt IfaceF
        [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
        (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt)))
  | .enc =>
    let encStep := liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
          C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim))
    .bind (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero)))))
      (.bind
        (encStep.renameM renId2)
        (.ret (.pair (.fst (.var .zero))
          (.tset (.var (.succ (.succ (.succ .zero))))
            (.fst (.fst (.var (.succ (.succ .zero)))))
            (.snd (.var .zero))))))
  | .dec =>
    let decStep := liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
          C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim))
    .bind (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero)))))
      (.bind
        (decStep.renameM renId2)
        (.ret (.pair (.fst (.var .zero))
          (.tset (.var (.succ (.succ (.succ .zero))))
            (.fst (.fst (.var (.succ (.succ .zero)))))
            (.snd (.var .zero))))))

@[expose] def liftSlotHybStepExt {qTy rTy : Ty SigA} (nf : Bool) (qSim : ℕ)
    (c : Comp OpsFsExt (slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt))) :
    Comp OpsFExt IfaceF [qTy, slotSessStTy ℓ Pt] (.prod rTy (slotSessStTy ℓ Pt)) :=
  .bind
    (substQueryComp
      (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := IfaceF)
      (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim)
      envSwapFst2
      (.snd (.var (.succ .zero)))
      (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c))
    (.ret (.pair (.fst (.fst (.var .zero)))
      (.pair (.snd (.fst (.var .zero))) (.snd (.var .zero)))))

@[expose] def slotTrStepExt (nf : Bool) (qSim N : ℕ) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT PlainT, slotSessStTy ℓ Pt]
      (.prod (.opt lctT) (slotSessStTy ℓ Pt)) :=
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
  let G := lChainPRG C.F
  let ideal := lIdeal C clampedProtoSignalCodec ℓ encT
  let I₀ := CryptoGames.OTCCA.Costed.otccaIface
    (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
    (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
    (CryptoGames.FSAEAD.Costed.bt .msg)
    (CryptoGames.FSAEAD.Costed.bt .ct) ideal 1
  let sIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
    Comp.sample (I := I₀.withSamp _) (Sum.inl ()) a
  let sEnc : ∀ {Δ},
      Expr _ Δ (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
        (CryptoGames.FSAEAD.Costed.bt .msg)) →
      Comp _ (I₀.withSamp _) Δ (CryptoGames.FSAEAD.Costed.bt .ct) := fun iam =>
    .bind (Comp.query (I := I₀.withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
      (.caseOpt (.var .zero) (sIdeal (.fst (exprWk1 iam))) (.ret (.var .zero)))
  let src : Comp _ (I₀.withSamp _)
      [.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg),
       CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (CryptoGames.FSAEAD.Thm5.Costed.transmitBody ae G 1 1
        maxForwardJumps N N sIdeal (some sEnc))
  liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim
    (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def slotChStepExt (nf : Bool) (qSim N : ℕ) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT (.prod PlainT PlainT), slotSessStTy ℓ Pt]
      (.prod (.opt lctT) (slotSessStTy ℓ Pt)) :=
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
  let G := lChainPRG C.F
  let ideal := lIdeal C clampedProtoSignalCodec ℓ encT
  let I₀ := CryptoGames.OTCCA.Costed.otccaIface
    (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
    (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
    (CryptoGames.FSAEAD.Costed.bt .msg)
    (CryptoGames.FSAEAD.Costed.bt .ct) ideal 1
  let sIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
    Comp.sample (I := I₀.withSamp _) (Sum.inl ()) a
  let sEnc : ∀ {Δ},
      Expr _ Δ (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
        (CryptoGames.FSAEAD.Costed.bt .msg)) →
      Comp _ (I₀.withSamp _) Δ (CryptoGames.FSAEAD.Costed.bt .ct) := fun iam =>
    .bind (Comp.query (I := I₀.withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
      (.caseOpt (.var .zero) (sIdeal (.fst (exprWk1 iam))) (.ret (.var .zero)))
  let src : Comp _ (I₀.withSamp _)
      [.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)),
       CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (CryptoGames.FSAEAD.Thm5.Costed.challengeBody ae G 1 1
        maxForwardJumps N N sIdeal (some sEnc))
  liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim
    (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def slotCsStepExt (qSim : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.unit, slotSessStTy ℓ Pt]
      (.prod (.opt fsSendStT) (slotSessStTy ℓ Pt)) :=
  .bind (.ret (.fst (.var (.succ .zero))))
    (.bind
      ((realCsStepExt ℓ Pt C Dh encPt encT lam qSim la).renameM renSwap2)
      (.ret (.pair (.fst (.var .zero))
        (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero)))))))))

@[expose] def slotDlStepExt (nf : Bool) (qSim N : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, slotSessStTy ℓ Pt]
      (.prod (.opt (fsRrT PlainT)) (slotSessStTy ℓ Pt)) :=
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
  let G := lChainPRG C.F
  let ideal := lIdeal C clampedProtoSignalCodec ℓ encT
  let I₀ := CryptoGames.OTCCA.Costed.otccaIface
    (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
    (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
    (CryptoGames.FSAEAD.Costed.bt .msg)
    (CryptoGames.FSAEAD.Costed.bt .ct) ideal 1
  let sDec : ∀ {Δ},
      Expr _ Δ (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
        (CryptoGames.FSAEAD.Costed.bt .ct)) →
      Comp _ (I₀.withSamp _) Δ (.opt (CryptoGames.FSAEAD.Costed.bt .msg)) := fun iae =>
    Comp.query (I := I₀.withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
  let src : Comp _ (I₀.withSamp _)
      [.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)),
       CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) ae G 1 1
        maxForwardJumps qSim N N la (some sDec))
  liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim
    (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def slotIjStepExt (nf : Bool) (qSim N : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, slotSessStTy ℓ Pt]
      (.prod (.opt (fsRrT PlainT)) (slotSessStTy ℓ Pt)) :=
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
  let G := lChainPRG C.F
  let ideal := lIdeal C clampedProtoSignalCodec ℓ encT
  let I₀ := CryptoGames.OTCCA.Costed.otccaIface
    (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
    (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
    (CryptoGames.FSAEAD.Costed.bt .msg)
    (CryptoGames.FSAEAD.Costed.bt .ct) ideal 1
  let sDec : ∀ {Δ},
      Expr _ Δ (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
        (CryptoGames.FSAEAD.Costed.bt .ct)) →
      Comp _ (I₀.withSamp _) Δ (.opt (CryptoGames.FSAEAD.Costed.bt .msg)) := fun iae =>
    Comp.query (I := I₀.withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
  let src : Comp _ (I₀.withSamp _)
      [.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)),
       CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) ae G 1 1
        maxForwardJumps qSim N N la (some sDec))
  liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim
    (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def ensureSessInitExt {sTy : Ty SigA} (mkInit : Comp OpsFExt IfaceF [] sTy) :
    Comp OpsFExt IfaceF [.opt sTy] sTy :=
  .caseOpt (.var .zero) (mkInit.renameM renEmpty) (.ret (.var .zero))

@[expose] def initRealSessCompExt : Comp OpsFExt IfaceF [] (hybSessStTy ℓ Pt) :=
  .bind (Comp.sample (O := OpsFExt) (I := IfaceF) UniformSamplerTag.bool .unit)
    (.ret (initHybSessStExprExt ℓ Pt C Dh encPt encT lam))

@[expose] def initSlotSessCompExt : Comp OpsFExt IfaceF [] (slotSessStTy ℓ Pt) :=
  .bind (Comp.sample (O := OpsFExt) (I := IfaceF) UniformSamplerTag.bool .unit)
    (.ret (.pair (initHybSessStExprExt ℓ Pt C Dh encPt encT lam)
      (.tconst (liftStaticE (emptySaltSlotAtomExpr ℓ Pt C Dh encPt encT lam)))))

@[expose] def runLazyPubSessExt {sTy : Ty SigA}
    (mkInit : Comp OpsFExt IfaceF [] sTy)
    (trS : Comp OpsFExt IfaceF [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy))
    (chS : Comp OpsFExt IfaceF [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy))
    (csS : Comp OpsFExt IfaceF [.unit, sTy] (.prod (.opt fsSendStT) sTy))
    (crS : Comp OpsFExt IfaceF [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy))
    (dlS : Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy))
    (ijS : Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy)) :
    (g : FSAEADTag) →
      Comp OpsFExt IfaceF
        [(IfaceF).dom g, .prod .bool (.opt sTy)]
        (.prod ((IfaceF).cod g) (.prod .bool (.opt sTy)))
  | .tr =>
    .bind (.ret (.snd (.var (.succ .zero))))
      (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
        (.bind (.ret (.pair (.pair (.fst (.var (.succ (.succ .zero))))
            (.fst (.snd (.var (.succ (.succ .zero))))))
            (.snd (.snd (.var (.succ (.succ .zero)))))))
          (.bind
            (trS.renameM renId2)
            (.ret (.pair (.fst (.var .zero))
              (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
                (.some (.snd (.var .zero)))))))))
  | .ch =>
    .bind (.ret (.snd (.var (.succ .zero))))
      (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
        (.bind (.ret (.pair (.pair (.fst (.var (.succ (.succ .zero))))
            (.fst (.fst (.snd (.var (.succ (.succ .zero)))))))
            (.pair (.snd (.fst (.snd (.var (.succ (.succ .zero))))))
              (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))))
          (.bind
            (chS.renameM renId2)
            (.ret (.pair (.fst (.var .zero))
              (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
                (.some (.snd (.var .zero)))))))))
  | .cs =>
    .bind (.ret (.snd (.var (.succ .zero))))
      (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
        (.bind
          (csS.renameM renUnit2)
          (.ret (.pair (.fst (.var .zero))
            (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
              (.some (.snd (.var .zero))))))))
  | .cr =>
    .bind (.ret (.snd (.var (.succ .zero))))
      (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
        (.bind
          (crS.renameM renUnit2)
          (.ret (.pair (.fst (.var .zero))
            (.pair
              (.caseOpt (.fst (.var .zero))
                (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
                (.bool true))
              (.some (.snd (.var .zero))))))))
  | .dl =>
    let pubOptE : Expr OpsFExt [(IfaceF).dom .dl, .prod .bool (.opt sTy)] (.opt lpubT) :=
      liftStaticE (liftFsExpr (lPubOfExpr ℓ Pt C encT (.snd (.snd (.var .zero)))))
    .caseOpt pubOptE
      (.ret (.pair .none (.var (.succ .zero))))
      (.bind (.ret (.snd (.var (.succ (.succ .zero)))))
        (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
          (.bind (.ret (.pair (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ (.succ .zero)))))))
            (.bind
              (dlS.renameM renId2)
              (.bind (.ret (.fst (.var .zero)))
                (.ret (.pair
                  (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam
                    (.var .zero)
                    (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
                  (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                    (.some (.snd (.var (.succ .zero))))))))))))
  | .ij =>
    let pubOptE : Expr OpsFExt [(IfaceF).dom .ij, .prod .bool (.opt sTy)] (.opt lpubT) :=
      liftStaticE (liftFsExpr (lPubOfExpr ℓ Pt C encT (.snd (.snd (.var .zero)))))
    .caseOpt pubOptE
      (.ret (.pair
        (.ite (.fst (.var (.succ .zero))) .none (.some (.inl .unit)))
        (.var (.succ .zero))))
      (.bind (.ret (.snd (.var (.succ (.succ .zero)))))
        (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
          (.bind (.ret (.pair (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ (.succ .zero)))))))
            (.bind
              (ijS.renameM renId2)
              (.bind (.ret (.fst (.var .zero)))
                (.ret (.pair
                  (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam
                    (.var .zero)
                    (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
                  (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                    (.some (.snd (.var (.succ .zero))))))))))))

/-- **Dynamic-identity router query macro (`routerQueryMacroExt`)** over `dynExtOps OpsF`. -/
@[expose] def routerQueryMacroExt (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    Comp OpsFExt IfaceF [.prod .nat ((IfaceF).dom (toFsTag g)), routerStTy ℓ Pt]
      (.prod ((IfaceF).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
  let N := authHopCutoff maxForwardJumps qR la
  let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0
  let mSlotR := if stage then N else 0
  let realStep := runLazyPubSessExt ℓ Pt C Dh encPt encT lam
    (initRealSessCompExt ℓ Pt C Dh encPt encT lam)
    (realTrStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR)
    (realChStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR)
    (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la)
    (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam))
    (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la)
    (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la)
    (toFsTag g)
  let slotStep := runLazyPubSessExt ℓ Pt C Dh encPt encT lam
    (initSlotSessCompExt ℓ Pt C Dh encPt encT lam)
    (slotTrStepExt ℓ Pt C Dh encPt encT lam stage qSim N)
    (slotChStepExt ℓ Pt C Dh encPt encT lam stage qSim N)
    (slotCsStepExt ℓ Pt C Dh encPt encT lam qSim la)
    (liftStaticC (slotCrStep ℓ Pt C Dh encPt encT lam))
    (slotDlStepExt ℓ Pt C Dh encPt encT lam stage qSim N la)
    (slotIjStepExt ℓ Pt C Dh encPt encT lam stage qSim N la)
    (toFsTag g)
  let runRealBranch :
      Comp OpsFExt IfaceF [.prod .nat ((IfaceF).dom (toFsTag g)), routerStTy ℓ Pt]
        (.prod ((IfaceF).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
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
  let runSlotBranch :
      Comp OpsFExt IfaceF [.prod .nat ((IfaceF).dom (toFsTag g)), routerStTy ℓ Pt]
        (.prod ((IfaceF).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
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
  .ite (.eqN (.fst (.var .zero)) (.nat j))
    (.bind (Comp.query (O := OpsFExt) (I := IfaceF) (toFsTag g) (.snd (.var .zero)))
      (.ret (.pair (.var .zero) (.var (.succ (.succ .zero))))))
    (.ite (.lt (.fst (.var .zero)) (.nat j))
      (if stage then runRealBranch else runSlotBranch)
      (if stage then runSlotBranch else runRealBranch))

section RouterCastIrred

attribute [local irreducible]
  CryptoGames.Ratchet.LibsignalInst.lIds
  CryptoGames.AEAD.Costed.libsignalAeadKeyIndexedAd
  CryptoGames.Ratchet.LibsignalInst.lAeadK
  CryptoGames.Ratchet.LibsignalInst.lAeadR
  Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec
  Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf

omit [Zero Pt] [SampleableType Pt] in
private theorem castOpsC_slotSaltEncC_poly
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) (b : Bool) (qR : ℕ) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 1 b qR (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 1 b qR (Γ := Γ) :=
  castOpsC_slotSaltEncC ℓ C encT codec idOf₁ idOf₂ b qR

omit [Zero Pt] [SampleableType Pt] in
private theorem castOpsC_slotSaltDecC_poly
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) (nf b : Bool) (qR : ℕ) {Γ} :
    castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
      (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂)
      swOpMap (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC
        (Pt := Pt) C codec ℓ encT idOf₁ 1 1 nf b qR (Γ := Γ)) =
      CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC
        (Pt := Pt) C codec ℓ encT idOf₂ 1 1 nf b qR (Γ := Γ) :=
  castOpsC_slotSaltDecC ℓ C encT codec idOf₁ idOf₂ nf b qR

end RouterCastIrred

omit [Zero Pt] [SampleableType Pt] in
private theorem instDynExpr_prgZeroMacroBundleExt (idA idB : IdentityKey) {Γ t}
    (e : Expr (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) Γ t) :
    instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB
        (compilePureExpr (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) e) =
      compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
        (castOpsE hybOpMap (hybDomEq (Pt := Pt) ℓ C encT (idsOf idA idB))
          (hybCodEq (Pt := Pt) ℓ C encT (idsOf idA idB)) e) := by
  dsimp only [prgZeroMacroBundleExt, prgZeroMacroBundle]
  exact instDynExpr_compilePureExpr
    (O₁ := hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
    (O₁' := hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
    hybOpMap (hybDomEq (Pt := Pt) ℓ C encT (idsOf idA idB))
    (hybCodEq (Pt := Pt) ℓ C encT (idsOf idA idB))
    (pureOpLiftFs ℓ Pt C encT) idA idB hybBaseTy hybToDen _ _ _ _ _ _
    (instDynExpr_hybOpMacroExt ℓ C encT idA idB) e

omit [Zero Pt] [SampleableType Pt] in
private theorem instDynComp_prgZeroMacroBundleExt (idA idB : IdentityKey) {Γ t}
    (c : Comp (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) _ Γ t) :
    instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB
        (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) =
      compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
        (castOpsC hybOpMap (hybDomEq (Pt := Pt) ℓ C encT (idsOf idA idB))
          (hybCodEq (Pt := Pt) ℓ C encT (idsOf idA idB)) c) := by
  dsimp only [prgZeroMacroBundleExt, prgZeroMacroBundle]
  exact instDynComp_compilePureComp
    (O₁ := hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
    (O₁' := hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
    hybOpMap (hybDomEq (Pt := Pt) ℓ C encT (idsOf idA idB))
    (hybCodEq (Pt := Pt) ℓ C encT (idsOf idA idB))
    (pureOpLiftFs ℓ Pt C encT) idA idB hybBaseTy hybToDen _ _ _ _ _ _
    (instDynExpr_hybOpMacroExt ℓ C encT idA idB)
    (fun _ => instDynComp_liftStaticC (pureOpLiftFs ℓ Pt C encT) idA idB _)
    (fun _ => instDynComp_liftStaticC (pureOpLiftFs ℓ Pt C encT) idA idB _) c

omit [Zero Pt] [SampleableType Pt] in
private theorem instDynComp_multiMacroBundleExt (idA idB : IdentityKey) {Γ t}
    (c : Comp (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) _ Γ t) :
    instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB
        (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) =
      compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
        (castOpsC hybOpMap (hybDomEq (Pt := Pt) ℓ C encT (idsOf idA idB))
          (hybCodEq (Pt := Pt) ℓ C encT (idsOf idA idB)) c) := by
  dsimp only [multiMacroBundleExt, multiMacroBundle]
  exact instDynComp_compilePureComp
    (O₁ := hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
    (O₁' := hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
    hybOpMap (hybDomEq (Pt := Pt) ℓ C encT (idsOf idA idB))
    (hybCodEq (Pt := Pt) ℓ C encT (idsOf idA idB))
    (pureOpLiftFs ℓ Pt C encT) idA idB hybBaseTy hybToDen _ _ _ _ _ _
    (instDynExpr_hybOpMacroExt ℓ C encT idA idB)
    (fun _ => instDynComp_liftStaticC (pureOpLiftFs ℓ Pt C encT) idA idB _)
    (fun _ => instDynComp_liftStaticC (pureOpLiftFs ℓ Pt C encT) idA idB _) c

omit [Zero Pt] [SampleableType Pt] in
private theorem instDynComp_slotSwMacroBundleExt (idA idB : IdentityKey) {Γ t}
    (c : Comp (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) _ Γ t) :
    instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c) =
      compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
        (castOpsC swOpMap (swDomEq (Pt := Pt) ℓ C encT (idsOf idA idB))
          (swCodEq (Pt := Pt) ℓ C encT (idsOf idA idB)) c) := by
  dsimp only [slotSwMacroBundleExt, slotSwMacroBundle]
  exact instDynComp_compilePureComp
    (O₁ := swOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
    (O₁' := swOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
    swOpMap (swDomEq (Pt := Pt) ℓ C encT (idsOf idA idB))
    (swCodEq (Pt := Pt) ℓ C encT (idsOf idA idB))
    (pureOpLiftFs ℓ Pt C encT) idA idB swBaseTy swToDen _ _ _ _ _ _
    (instDynExpr_swOpMacroExt ℓ C encT idA idB)
    (fun _ => instDynComp_liftStaticC (pureOpLiftFs ℓ Pt C encT) idA idB _)
    (fun _ => instDynComp_liftStaticC (pureOpLiftFs ℓ Pt C encT) idA idB _) c

omit [SampleableType Pt] in
private theorem instDynExpr_initHybSessStExprExt (idA idB : IdentityKey) :
    instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (initHybSessStExprExt ℓ Pt C Dh encPt encT lam) =
      initHybSessStExpr ℓ Pt C Dh encPt encT (idsOf idA idB) lam :=
  (instDynExpr_liftFsExprExt ℓ Pt C Dh encPt encT lam idA idB _).trans
    (congrArg liftFsExpr
      ((instDynExpr_prgZeroMacroBundleExt ℓ Pt C encT idA idB _).trans
        (congrArg (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))) rfl)))

private theorem instDynComp_realStep_of_cast {Γ : List (Ty _)} {t : Ty _} (idA idB : IdentityKey) (c₁ c₂)
    (h : castOpsC hybOpMap (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB)) c₁ = c₂) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) (Γ := Γ) (t := t) c₁)) =
      liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)) c₂) :=
  (instDynComp_liftFsCoinCompExt ℓ Pt C Dh encPt encT lam idA idB _).trans
    (congrArg liftFsCoinComp ((instDynComp_prgZeroMacroBundleExt ℓ Pt C encT idA idB _).trans
      (congrArg (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))) h)))

private theorem instDynComp_realTrStepExt (idA idB : IdentityKey) (jPos mSlot : ℕ) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (realTrStepExt ℓ Pt C Dh encPt encT lam jPos mSlot) =
      realTrStep ℓ Pt C Dh encPt encT (idsOf idA idB) lam jPos mSlot :=
  instDynComp_realStep_of_cast ℓ Pt C Dh encPt encT lam idA idB _ _
    (castOpsC_realTrSrc_poly _ _ (lChainPRG C.F) (lIdeal C clampedProtoSignalCodec ℓ encT) maxForwardJumps jPos mSlot)

private theorem instDynComp_realChStepExt (idA idB : IdentityKey) (jPos mSlot : ℕ) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (realChStepExt ℓ Pt C Dh encPt encT lam jPos mSlot) =
      realChStep ℓ Pt C Dh encPt encT (idsOf idA idB) lam jPos mSlot :=
  instDynComp_realStep_of_cast ℓ Pt C Dh encPt encT lam idA idB _ _
    (castOpsC_realChSrc_poly _ _ (lChainPRG C.F) (lIdeal C clampedProtoSignalCodec ℓ encT) maxForwardJumps jPos mSlot)

private theorem instDynComp_realCsStepExt (idA idB : IdentityKey) (qSim : ℕ) (la : Bool) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la) =
      realCsStep ℓ Pt C Dh encPt encT (idsOf idA idB) lam qSim la :=
  instDynComp_realStep_of_cast ℓ Pt C Dh encPt encT lam idA idB _ _
    (castOpsC_realCsSrc_poly _ _ (lChainPRG C.F) qSim la)

private theorem instDynComp_realDlStepExt (idA idB : IdentityKey) (qSim jPos mSlot : ℕ) (la : Bool) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPos mSlot la) =
      realDlStep ℓ Pt C Dh encPt encT (idsOf idA idB) lam qSim jPos mSlot la :=
  instDynComp_realStep_of_cast ℓ Pt C Dh encPt encT lam idA idB _ _
    (castOpsC_realDlSrc_poly _ _ (lChainPRG C.F) maxForwardJumps qSim jPos mSlot la)

private theorem instDynComp_realIjStepExt (idA idB : IdentityKey) (qSim jPos mSlot : ℕ) (la : Bool) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPos mSlot la) =
      realIjStep ℓ Pt C Dh encPt encT (idsOf idA idB) lam qSim jPos mSlot la :=
  instDynComp_realStep_of_cast ℓ Pt C Dh encPt encT lam idA idB _ _
    (castOpsC_realIjSrc_poly _ _ (lChainPRG C.F) maxForwardJumps qSim jPos mSlot la)

private theorem instDynComp_slotOtccaImplExt (idA idB : IdentityKey) (nf : Bool) (qSim : ℕ)
    (g : OTCCATag) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim g) =
      slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim g := by
  cases g with
  | enc =>
    exact congrArg
        (Comp.bind (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero))))))
      (congrArg
        (fun x => Comp.bind x
          (.ret (.pair (.fst (.var .zero))
            (.tset (.var (.succ (.succ (.succ .zero))))
              (.fst (.fst (.var (.succ (.succ .zero)))))
              (.snd (.var .zero))))))
        ((instDynComp_renameM (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB renId2 _).trans
          (congrArg (fun c => Comp.renameM renId2 c)
            ((instDynComp_liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam idA idB _).trans
              (congrArg (liftNoQuerySlotComp .none .none)
                ((instDynComp_slotSwMacroBundleExt ℓ Pt C encT idA idB _).trans
                (congrArg (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)))
                  (castOpsC_slotSaltEncC_poly ℓ Pt C encT clampedProtoSignalCodec
                    defaultIdOf (idsOf idA idB) false qSim))))))))
  | dec =>
    exact congrArg
        (Comp.bind (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero))))))
      (congrArg
        (fun x => Comp.bind x
          (.ret (.pair (.fst (.var .zero))
            (.tset (.var (.succ (.succ (.succ .zero))))
              (.fst (.fst (.var (.succ (.succ .zero)))))
              (.snd (.var .zero))))))
        ((instDynComp_renameM (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB renId2 _).trans
          (congrArg (fun c => Comp.renameM renId2 c)
            ((instDynComp_liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam idA idB _).trans
              (congrArg (liftNoQuerySlotComp .none .none)
                ((instDynComp_slotSwMacroBundleExt ℓ Pt C encT idA idB _).trans
                (congrArg (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)))
                  (castOpsC_slotSaltDecC_poly ℓ Pt C encT clampedProtoSignalCodec
                    defaultIdOf (idsOf idA idB) nf false qSim))))))))

private theorem instDynComp_liftSlotHybStepExt {qTy rTy : Ty SigA} (idA idB : IdentityKey)
    (nf : Bool) (qSim : ℕ)
    (c : Comp OpsFsExt (slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt))) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim c) =
      liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim
        (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c) := by
  have henv : ∀ ⦃u⦄ (v : Var [qTy, hybSessStTy ℓ Pt] u),
      instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (envSwapFst2 (r := .tbl (saltSlotStAtomTy ℓ Pt)) v) = envSwapFst2 v := by
    intro _ v; cases v with
    | zero => rfl
    | succ w => cases w with
      | zero => rfl
      | succ z => exact nomatch z
  exact congrArg
      (fun x => Comp.bind x
        (.ret (.pair (.fst (.fst (.var .zero)))
          (.pair (.snd (.fst (.var .zero))) (.snd (.var .zero))))))
    ((instDynComp_substQueryComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) (fun _ _ _ => rfl) idA idB
      (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
      (fun s {_} e => liftBaseSamp s e)
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim)
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim)
      (fun s {_} e => instDynComp_liftBaseSampExt ℓ Pt C Dh encPt encT lam idA idB s e)
      (instDynComp_slotOtccaImplExt ℓ Pt C Dh encPt encT lam idA idB nf qSim)
      henv rfl (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c)).trans
      (congrArg
        (substQueryComp (fun s {_} e => liftBaseSamp s e)
          (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim)
          envSwapFst2 (.snd (.var (.succ .zero))))
        (instDynComp_liftFsSlotCompExt ℓ Pt C Dh encPt encT lam idA idB c)))

private theorem instDynComp_slotStep_of_cast {qTy rTy} (idA idB : IdentityKey) (nf : Bool) (qSim : ℕ) (c₁ c₂)
    (h : castOpsC hybOpMap (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB)) c₁ = c₂) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim
          (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) (Γ := [qTy, _]) (t := .prod rTy _) c₁)) =
      liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)) c₂) :=
  (instDynComp_liftSlotHybStepExt ℓ Pt C Dh encPt encT lam idA idB nf qSim _).trans
    (congrArg (liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim)
      ((instDynComp_multiMacroBundleExt ℓ Pt C encT idA idB _).trans
        (congrArg (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))) h)))

private theorem instDynComp_slotTrStepExt (idA idB : IdentityKey) (nf : Bool) (qSim N : ℕ) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (slotTrStepExt ℓ Pt C Dh encPt encT lam nf qSim N) =
      slotTrStep ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim N :=
  instDynComp_slotStep_of_cast ℓ Pt C Dh encPt encT lam idA idB nf qSim _ _
    (castOpsC_slotTrSrc_poly _ _ (lChainPRG C.F) (lIdeal C clampedProtoSignalCodec ℓ encT) maxForwardJumps N)

private theorem instDynComp_slotChStepExt (idA idB : IdentityKey) (nf : Bool) (qSim N : ℕ) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (slotChStepExt ℓ Pt C Dh encPt encT lam nf qSim N) =
      slotChStep ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim N :=
  instDynComp_slotStep_of_cast ℓ Pt C Dh encPt encT lam idA idB nf qSim _ _
    (castOpsC_slotChSrc_poly _ _ (lChainPRG C.F) (lIdeal C clampedProtoSignalCodec ℓ encT) maxForwardJumps N)

private theorem instDynComp_slotCsStepExt (idA idB : IdentityKey) (qSim : ℕ) (la : Bool) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (slotCsStepExt ℓ Pt C Dh encPt encT lam qSim la) =
      slotCsStep ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) qSim la := by
  dsimp only [slotCsStepExt, slotCsStep, instDynComp, instDynExpr]; rw [instDynComp_renameM, instDynComp_realCsStepExt]

private theorem instDynComp_slotDlStepExt (idA idB : IdentityKey) (nf : Bool) (qSim N : ℕ) (la : Bool) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (slotDlStepExt ℓ Pt C Dh encPt encT lam nf qSim N la) =
      slotDlStep ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim N la :=
  instDynComp_slotStep_of_cast ℓ Pt C Dh encPt encT lam idA idB nf qSim _ _
    (castOpsC_slotDlSrc_poly _ _ (lChainPRG C.F) (lIdeal C clampedProtoSignalCodec ℓ encT) maxForwardJumps qSim N la)

private theorem instDynComp_slotIjStepExt (idA idB : IdentityKey) (nf : Bool) (qSim N : ℕ) (la : Bool) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (slotIjStepExt ℓ Pt C Dh encPt encT lam nf qSim N la) =
      slotIjStep ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim N la :=
  instDynComp_slotStep_of_cast ℓ Pt C Dh encPt encT lam idA idB nf qSim _ _
    (castOpsC_slotIjSrc_poly _ _ (lChainPRG C.F) (lIdeal C clampedProtoSignalCodec ℓ encT) maxForwardJumps qSim N la)

private theorem instDynComp_runLazyPubSessExt {sTy : Ty SigA} (idA idB : IdentityKey)
    (mkInitE : Comp OpsFExt IfaceF [] sTy) (mkInit : Comp OpsF IfaceF [] sTy)
    {trSE trS chSE chS csSE csS crSE crS dlSE dlS ijSE ijS}
    (hInit : instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB mkInitE = mkInit)
    (hTr : instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB trSE = trS)
    (hCh : instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB chSE = chS)
    (hCs : instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB csSE = csS)
    (hCr : instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB crSE = crS)
    (hDl : instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB dlSE = dlS)
    (hIj : instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB ijSE = ijS)
    (g : FSAEADTag) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (runLazyPubSessExt ℓ Pt C Dh encPt encT lam mkInitE trSE chSE csSE crSE dlSE ijSE g) =
      runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g := by
  have hens : instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
      (ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInitE) =
      ensureSessInit ℓ Pt C Dh encPt encT lam mkInit := by
    simp only [ensureSessInitExt, ensureSessInit, instDynComp, instDynExpr,
      instDynComp_renameM, hInit]
  cases g <;>
    simp only [runLazyPubSessExt, runLazyPubSess, instDynComp, instDynExpr,
      instDynComp_renameM, instDynExpr_liftStaticE, hens, hTr, hCh, hCs, hCr, hDl, hIj]

/-- **Instantiation theorem for `routerQueryMacroExt`.** -/
theorem instDynComp_routerQueryMacroExt (idA idB : IdentityKey)
    (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) =
      routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) stage la j qR g := by
  have hInitR : instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
      (initRealSessCompExt ℓ Pt C Dh encPt encT lam) =
      initRealSessComp ℓ Pt C Dh encPt encT (idsOf idA idB) lam := by
    simp only [initRealSessCompExt, initRealSessComp, instDynComp, instDynExpr,
      instDynExpr_initHybSessStExprExt]
  have hInitS : instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
      (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) =
      initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) := by
    simp only [initSlotSessCompExt, initSlotSessComp, instDynComp, instDynExpr,
      instDynExpr_initHybSessStExprExt, instDynExpr_liftStaticE]
  have hReal := fun (jP mS : ℕ) => instDynComp_runLazyPubSessExt ℓ Pt C Dh encPt encT lam idA idB
    (initRealSessCompExt ℓ Pt C Dh encPt encT lam)
    (initRealSessComp ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
    hInitR
    (instDynComp_realTrStepExt ℓ Pt C Dh encPt encT lam idA idB jP mS)
    (instDynComp_realChStepExt ℓ Pt C Dh encPt encT lam idA idB jP mS)
    (instDynComp_realCsStepExt ℓ Pt C Dh encPt encT lam idA idB (2 * qR + 4) la)
    (instDynComp_liftStaticC (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
      (realCrStep ℓ Pt C Dh encPt encT lam))
    (instDynComp_realDlStepExt ℓ Pt C Dh encPt encT lam idA idB (2 * qR + 4) jP mS la)
    (instDynComp_realIjStepExt ℓ Pt C Dh encPt encT lam idA idB (2 * qR + 4) jP mS la)
    (toFsTag g)
  have hSlot := fun (st : Bool) => instDynComp_runLazyPubSessExt ℓ Pt C Dh encPt encT lam idA idB
    (initSlotSessCompExt ℓ Pt C Dh encPt encT lam)
    (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam))
    hInitS
    (instDynComp_slotTrStepExt ℓ Pt C Dh encPt encT lam idA idB st (2 * qR + 4)
      (authHopCutoff maxForwardJumps qR la))
    (instDynComp_slotChStepExt ℓ Pt C Dh encPt encT lam idA idB st (2 * qR + 4)
      (authHopCutoff maxForwardJumps qR la))
    (instDynComp_slotCsStepExt ℓ Pt C Dh encPt encT lam idA idB (2 * qR + 4) la)
    (instDynComp_liftStaticC (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
      (slotCrStep ℓ Pt C Dh encPt encT lam))
    (instDynComp_slotDlStepExt ℓ Pt C Dh encPt encT lam idA idB st (2 * qR + 4)
      (authHopCutoff maxForwardJumps qR la) la)
    (instDynComp_slotIjStepExt ℓ Pt C Dh encPt encT lam idA idB st (2 * qR + 4)
      (authHopCutoff maxForwardJumps qR la) la)
    (toFsTag g)
  cases stage
  · simp only [routerQueryMacroExt, routerQueryMacro, Bool.false_eq_true, ↓reduceIte,
      instDynComp, instDynExpr, instDynComp_renameM, hReal 0 0, hSlot false]
  · simp only [routerQueryMacroExt, routerQueryMacro, ↓reduceIte,
      instDynComp, instDynExpr, instDynComp_renameM,
      hReal (authHopCutoff maxForwardJumps qR la) (authHopCutoff maxForwardJumps qR la),
      hSlot true]

end RouterExt

/-! ## Part C: Zero-Cast `castCkaOps` & `compileFsMulti{,DF}AtomicExt` -/

section MultiFsCompilers

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (lam : Pt)

local notation "SigA" => (atomicSig ℓ Pt)
local notation "OpsF" => (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "OpsFExt" => dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "SigCKA" =>
  CryptoGames.CKA.ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "IfaceMultiCKA" =>
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "IfaceSingleCKA" =>
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))


@[expose, reducible] def castCkaOpsC {idOf₁ idOf₂ : Party → IdentityKey} {B0 : ℕ}
    {ι : Type} {T : OracleSpec ι} {I : Iface SigCKA T}
    {Γ : List (Ty SigCKA)} {t : Ty SigCKA}
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf₁ lam B0) I Γ t) :
    Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf₂ lam B0) I Γ t :=
  castCkaC c

@[expose, reducible] def castCkaOpsR {idOf₁ idOf₂ : Party → IdentityKey} {B0 : ℕ}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface SigCKA T}
    {G : OracleSpec κ} {Cd : GameCodec SigCKA G}
    {rIn aIn aOut out : Ty SigCKA}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf₁ lam B0) I G Cd
      rIn aIn aOut out) :
    CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf₂ lam B0) I G Cd
      rIn aIn aOut out :=
  castCkaR R

omit [SampleableType Pt] in
private theorem ckaOpMacro_id_indep (idOf₁ idOf₂ : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    ckaOpMacro ℓ Pt C Dh encPt encT idOf₁ lam B0 o =
      ckaOpMacro ℓ Pt C Dh encPt encT idOf₂ lam B0 o := by
  cases o <;> rfl

private theorem compilePureAuxComp_fsMulti_castCkaOpsC
    (idOf : Party → IdentityKey) (qep qR B0 : ℕ)
    {Γ : List (Ty SigCKA)} {t : Ty SigCKA}
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) IfaceMultiCKA Γ t) :
    compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
        (castCkaOpsC ℓ Pt C Dh encPt encT lam c) =
      compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256)))
        c := by
  dsimp only [fsMultiPureAuxBundle, castCkaOpsC]
  exact compilePureAuxComp_castCkaC (fSortCKA ℓ Pt)
    (ckaOpMacro ℓ Pt C Dh encPt encT defaultIdOf lam B0)
    (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0)
    (ckaOpMacro_id_indep ℓ Pt C Dh encPt encT lam idOf defaultIdOf B0)
    (fsMultiSampMacro ℓ Pt C Dh encPt encT lam qep qR B0 ($ᵗ (BitVec 256)))
    _ c

@[expose] def fig8SplitInExt : Expr OpsFExt [.unit] (.prod .unit (.prod IdKey IdKey)) :=
  .pair .unit (.pair (dynPartyIdKeyE .A) (dynPartyIdKeyE .B))

omit [SampleableType Pt] in
private theorem instDynExpr_fig8SplitInExt (idA idB : IdentityKey) :
    instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (fig8SplitInExt ℓ Pt C Dh encPt encT lam) =
      fig8SplitIn ℓ Pt C Dh encPt encT (idsOf idA idB) lam :=
  rfl

@[expose, reducible] def ckaToFig8AdaptersExt :
    PureAuxAdapters (S₁ := SigCKA) (fSortCKA ℓ Pt) OpsFExt
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      (fig8SmCodec ℓ Pt) (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool where
  splitIn := fig8SplitInExt ℓ Pt C Dh encPt encT lam
  adaptAIn := .unit
  adaptQ := liftStaticE (fig8AdaptQ ℓ Pt C Dh encPt encT lam)
  adaptR := liftStaticE (fig8AdaptR ℓ Pt C Dh encPt encT lam)
  adaptAOut := .var .zero
  adaptOut := .var .zero

@[expose, reducible] def ckaDFToFig8AdaptersExt :
    PureAuxAdapters (S₁ := SigCKA) (fSortCKA ℓ Pt) OpsFExt
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      (fig8SmCodecDF ℓ Pt) (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool where
  splitIn := fig8SplitInExt ℓ Pt C Dh encPt encT lam
  adaptAIn := .unit
  adaptQ := liftStaticE (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)
  adaptR := liftStaticE (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)
  adaptAOut := .var .zero
  adaptOut := .var .zero

omit [SampleableType Pt] in
private theorem instDynExpr_wkTop1_liftStaticE (idA idB : IdentityKey)
    {Γ : List (Ty SigA)} {a b : Ty SigA} (e : Expr OpsF [a] b) :
    instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
      (Expr.wkTop1 (Γ := Γ) (liftStaticE e)) = Expr.wkTop1 e := by
  dsimp only [Expr.wkTop1]
  rw [instDynExpr_renameM, instDynExpr_liftStaticE]

omit [SampleableType Pt] in
private theorem instDynExpr_callAdaptR_liftStaticE (idA idB : IdentityKey)
    {r₁T q₂T r₂T a b c d e : Ty SigA} (adR : Expr OpsF [r₁T, q₂T] r₂T) :
    instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
      (callAdaptR (a := a) (b := b) (c := c) (d := d) (e := e) (liftStaticE adR)) =
      callAdaptR (a := a) (b := b) (c := c) (d := d) (e := e) adR := by
  dsimp only [callAdaptR]
  rw [instDynExpr_renameM, instDynExpr_liftStaticE]

omit [SampleableType Pt] in
private theorem instDynComp_wkTop2_liftStaticC {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface SigA T₂}
    (idA idB : IdentityKey) {Γ : List (Ty SigA)} {a b t : Ty SigA} (c : Comp OpsF I₂ [a, b] t) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
      (Comp.wkTop2 (Γ := Γ) (liftStaticC c)) = Comp.wkTop2 c := by
  dsimp only [Comp.wkTop2]
  rw [instDynComp_renameM, instDynComp_liftStaticC]

omit [SampleableType Pt] in
private theorem instDynComp_wkTop3_liftStaticC {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface SigA T₂}
    (idA idB : IdentityKey) {Γ : List (Ty SigA)} {a b d t : Ty SigA} (c : Comp OpsF I₂ [a, b, d] t) :
    instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
      (Comp.wkTop3 (Γ := Γ) (liftStaticC c)) = Comp.wkTop3 c := by
  dsimp only [Comp.wkTop3]
  rw [instDynComp_renameM, instDynComp_liftStaticC]

@[expose] def compilePureAuxRedLift {ι₂ κ : Type}
    {T₂ : OracleSpec ι₂} {I₂ : Iface SigA T₂}
    {G : OracleSpec κ}
    {C₁ : GameCodec SigCKA G} {C₂ : GameCodec SigA G}
    (fSort : CKASort → Ty SigA)
    (A : PureAuxAdapters (S₁ := SigCKA) fSort OpsFExt C₁ C₂ (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool)
    (σ₀ : Ty SigCKA)
    (cInit : Comp OpsF I₂ (mapCtx (S₁ := SigCKA) fSort (.prod IdKey IdKey) [.unit])
      (mapTy (S₁ := SigCKA) fSort (.prod .unit σ₀)))
    (cHdl : Comp OpsF I₂ (mapCtx (S₁ := SigCKA) fSort (.prod IdKey IdKey) [σ₀, C₁.Q])
      (mapTy (S₁ := SigCKA) fSort (.prod C₁.R σ₀)))
    (cFin : Comp OpsF I₂ (mapCtx (S₁ := SigCKA) fSort (.prod IdKey IdKey) [σ₀, .bool])
      (mapTy (S₁ := SigCKA) fSort .bool)) :
    CostedReduction OpsFExt I₂ G C₂ .unit .unit .bool .bool where
  σ := .prod (mapTy (S₁ := SigCKA) fSort σ₀) (.prod IdKey IdKey)
  init :=
    .bind (.ret A.splitIn)
      (.bind (.ret (.snd (.var .zero)))
        (.bind (.ret (.fst (.var (.succ .zero))))
          (.bind
            (Comp.wkTop2 (liftStaticC cInit))
            (.ret
              (.pair
                (.letE (.fst (.var .zero)) (Expr.wkTop1 A.adaptAIn))
                (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero)))))))))
  handle :=
    .bind (.ret (.snd (.var .zero)))
      (.bind
        (.ret (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 A.adaptQ)))
        (.bind (.ret (.fst (.var (.succ (.succ .zero)))))
          (.bind
            (Comp.wkTop3 (liftStaticC cHdl))
            (.ret
              (.pair
                (.letE (.fst (.var .zero)) (callAdaptR A.adaptR))
                (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))))))
  finish :=
    .bind (.ret (.snd (.var .zero)))
      (.bind
        (.ret (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 A.adaptAOut)))
        (.bind (.ret (.fst (.var (.succ (.succ .zero)))))
          (.bind
            (Comp.wkTop3 (liftStaticC cFin))
            (.ret
              (.letE (.var .zero) (Expr.wkTop1 A.adaptOut))))))

omit [SampleableType Pt] in
private theorem instDynRed_compilePureAuxRedLift
    {O₁' : Ops SigCKA} {ι κ : Type}
    {T : OracleSpec ι} {I₁ : Iface SigCKA T} {I₂ : Iface SigA T}
    {G : OracleSpec κ}
    {C₁ : GameCodec SigCKA G} {C₂ : GameCodec SigA G}
    (idA idB : IdentityKey)
    (M : PureAuxBundle SigCKA SigA O₁' OpsF I₁ I₂ (.prod IdKey IdKey))
    (A : PureAuxAdapters M.fSort OpsF C₁ C₂ (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool)
    (R : CostedReduction O₁' I₁ G C₁ .unit .unit .bool .bool)
    (qAd : Expr OpsF [C₂.Q] (mapTy M.fSort C₁.Q))
    (rAd : Expr OpsF [mapTy M.fSort C₁.R, C₂.Q] C₂.R)
    (hA : A =
      { splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf idA idB) lam
        adaptAIn := .unit
        adaptQ := qAd
        adaptR := rAd
        adaptAOut := .var .zero
        adaptOut := .var .zero })
    (cInit : Comp OpsF I₂ (mapCtx M.fSort (.prod IdKey IdKey) [.unit])
      (mapTy M.fSort (.prod .unit R.σ)))
    (cHdl : Comp OpsF I₂ (mapCtx M.fSort (.prod IdKey IdKey) [R.σ, C₁.Q])
      (mapTy M.fSort (.prod C₁.R R.σ)))
    (cFin : Comp OpsF I₂ (mapCtx M.fSort (.prod IdKey IdKey) [R.σ, .bool])
      (mapTy M.fSort .bool))
    (hInit : cInit = compilePureAuxComp M R.init)
    (hHdl : cHdl = compilePureAuxComp M R.handle)
    (hFin : cFin = compilePureAuxComp M R.finish) :
    instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
      (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam M.fSort
        { splitIn := fig8SplitInExt ℓ Pt C Dh encPt encT lam
          adaptAIn := .unit
          adaptQ := liftStaticE qAd
          adaptR := liftStaticE rAd
          adaptAOut := .var .zero
          adaptOut := .var .zero }
        R.σ cInit cHdl cFin) =
      compilePureAuxRed M A R := by
  subst hA hInit hHdl hFin
  refine mkCostedReduction_eq ?_ ?_ ?_
  · dsimp only [compilePureAuxRedLift, compilePureAuxRed, mapCtx,
      instDynRed, instDynComp, instDynExpr]
    rw [instDynExpr_fig8SplitInExt, instDynComp_wkTop2_liftStaticC]
    rfl
  · dsimp only [compilePureAuxRedLift, compilePureAuxRed, mapCtx,
      instDynRed, instDynComp, instDynExpr]
    rw [instDynExpr_wkTop1_liftStaticE, instDynExpr_callAdaptR_liftStaticE,
      instDynComp_wkTop3_liftStaticC]
  · dsimp only [compilePureAuxRedLift, compilePureAuxRed, mapCtx,
      instDynRed, instDynComp, instDynExpr]
    rw [instDynComp_wkTop3_liftStaticC]
    rfl

/-- **Dynamic-identity multi-session `SM.spec` FS-AEAD compiler (`compileFsMultiAtomicExt`).** -/
@[expose] def compileFsMultiAtomicExt (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      IfaceMultiCKA
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
  if ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0 then
    substQueryRed
      (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (I₂ := fsaeadHeaderIface ℓ Pt)
      (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
      (fun s {_} e => Comp.sample (O := OpsFExt) (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
      (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam M₀.fSort
        (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
        (compilePureAuxComp M₀ R₀.init)
        (compilePureAuxComp M₀ R₀.handle)
        (compilePureAuxComp M₀ R₀.finish))
  else
    { σ := .unit
      init := .ret (.pair .unit .unit)
      handle := .ret (.pair (.inl .none) .unit)
      finish := .ret (.bool false) }

/-- **Dynamic-identity multi-session `SM.specDF` FS-AEAD compiler (`compileFsMultiDFAtomicExt`).** -/
@[expose] def compileFsMultiDFAtomicExt (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      IfaceMultiCKA
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
  if ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0 then
    substQueryRed
      (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (I₂ := fsaeadHeaderIface ℓ Pt)
      (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
      (fun s {_} e => Comp.sample (O := OpsFExt) (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
      (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam M₀.fSort
        (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
        (compilePureAuxComp M₀ R₀.init)
        (compilePureAuxComp M₀ R₀.handle)
        (compilePureAuxComp M₀ R₀.finish))
  else
    { σ := .unit
      init := .ret (.pair .unit .unit)
      handle := .ret (.pair (.inl .none) .unit)
      finish := .ret (.bool false) }

/-- **Instantiation theorem for `compileFsMultiAtomicExt`.** -/
theorem instDynRed_compileFsMultiAtomicExt (idA idB : IdentityKey)
    (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      IfaceMultiCKA
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
      IfaceMultiCKA
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hR : castCkaOpsR ℓ Pt C Dh encPt encT lam R₀ = R) :
    instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀) =
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compileFsMultiAtomic
        ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j qep qR B0 R := by
  subst hR
  dsimp only [compileFsMultiAtomicExt,
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compileFsMultiAtomic]
  split_ifs
  · refine (instDynRed_substQueryRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (fun _ _ _ => rfl) idA idB _ _
      (instDynExpr_liftStaticE (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB _)
      _ _ _ _ (fun _ {_} _ => rfl)
      (instDynComp_routerQueryMacroExt ℓ Pt C Dh encPt encT lam idA idB stage la j qR) _).trans ?_
    exact congrArg (substQueryRed _ _ _)
      (instDynRed_compilePureAuxRedLift ℓ Pt C Dh encPt encT lam idA idB
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam qep qR B0 ($ᵗ (BitVec 256)))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
        (castCkaOpsR ℓ Pt C Dh encPt encT lam R₀)
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam)
        (fig8AdaptR ℓ Pt C Dh encPt encT lam)
        rfl _ _ _
        (compilePureAuxComp_fsMulti_castCkaOpsC ℓ Pt C Dh encPt encT lam (idsOf idA idB) qep qR B0 R₀.init).symm
        (compilePureAuxComp_fsMulti_castCkaOpsC ℓ Pt C Dh encPt encT lam (idsOf idA idB) qep qR B0 R₀.handle).symm
        (compilePureAuxComp_fsMulti_castCkaOpsC ℓ Pt C Dh encPt encT lam (idsOf idA idB) qep qR B0 R₀.finish).symm)
  · rfl

/-- **Instantiation theorem for `compileFsMultiDFAtomicExt`.** -/
theorem instDynRed_compileFsMultiDFAtomicExt (idA idB : IdentityKey)
    (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      IfaceMultiCKA
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
      IfaceMultiCKA
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hR : castCkaOpsR ℓ Pt C Dh encPt encT lam R₀ = R) :
    instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀) =
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compileFsMultiDFAtomic
        ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j qep qR B0 R := by
  subst hR
  dsimp only [compileFsMultiDFAtomicExt,
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compileFsMultiDFAtomic]
  split_ifs
  · refine (instDynRed_substQueryRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (fun _ _ _ => rfl) idA idB _ _
      (instDynExpr_liftStaticE (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB _)
      _ _ _ _ (fun _ {_} _ => rfl)
      (instDynComp_routerQueryMacroExt ℓ Pt C Dh encPt encT lam idA idB stage la j qR) _).trans ?_
    exact congrArg (substQueryRed _ _ _)
      (instDynRed_compilePureAuxRedLift ℓ Pt C Dh encPt encT lam idA idB
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam qep qR B0 ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
        (castCkaOpsR ℓ Pt C Dh encPt encT lam R₀)
        (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)
        (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)
        rfl _ _ _
        (compilePureAuxComp_fsMulti_castCkaOpsC ℓ Pt C Dh encPt encT lam (idsOf idA idB) qep qR B0 R₀.init).symm
        (compilePureAuxComp_fsMulti_castCkaOpsC ℓ Pt C Dh encPt encT lam (idsOf idA idB) qep qR B0 R₀.handle).symm
        (compilePureAuxComp_fsMulti_castCkaOpsC ℓ Pt C Dh encPt encT lam (idsOf idA idB) qep qR B0 R₀.finish).symm)
  · rfl

end MultiFsCompilers

/-! ## Part D: Group 4B Concrete Reductions (`9–11/13`: `dynFig8RedFSAuth`, `dynBFs`, `dynBFsU`) -/

section Group4BConcrete

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

local notation "SigA" => (atomicSig ℓ Pt)
local notation "OpsF" => (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "OpsFExt" => dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "LiftF" => (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
local notation "SigCKA" =>
  CryptoGames.CKA.ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "IfaceMultiCKA" =>
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

section ShallowCastProofs

private theorem castCkaOpsR_redFSAuthMultiBucket (idOf : Party → IdentityKey)
    (L B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    let _ : Inhabited Pt := ⟨0⟩
    castCkaOpsR ℓ Pt C Dh encPt encT lam
        (redFSAuthMultiBucketProg L B0 1 qep maxForwardJumps gMain la tL par :
          CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
            IfaceMultiCKA _ _ .unit .unit .bool .bool) =
      (redFSAuthMultiBucketProg L B0 1 qep maxForwardJumps gMain la tL par :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          IfaceMultiCKA _ _ .unit .unit .bool .bool) :=
  by intro _; exact castCkaR_redFSAuthMultiBucket L B0 1 qep maxForwardJumps gMain la tL par

omit [Zero Pt] in
private theorem castCkaOpsR_redFSAuthDFPaperMulti (idOf : Party → IdentityKey)
    (L B0 qep : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) :
    castCkaOpsR ℓ Pt C Dh encPt encT lam
        (redFSAuthDFPaperMultiProg L B0 1 qep maxForwardJumps la tL t :
          CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
            IfaceMultiCKA _ _ .unit .unit .bool .bool) =
      (redFSAuthDFPaperMultiProg L B0 1 qep maxForwardJumps la tL t :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          IfaceMultiCKA _ _ .unit .unit .bool .bool) :=
  castCkaR_redFSAuthDFPaperMulti L B0 1 qep maxForwardJumps la tL t

omit [Zero Pt] in
private theorem castCkaOpsR_redFSAuthDFShiftedGen (idOf : Party → IdentityKey)
    (L B0 Δcka qep l tStar : ℕ) (authH la : Bool) :
    castCkaOpsR ℓ Pt C Dh encPt encT lam
        (redFSAuthDFShiftedPaperMultiGenProg L B0 Δcka qep maxForwardJumps l tStar authH la :
          CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
            IfaceMultiCKA _ _ .unit .unit .bool .bool) =
      (redFSAuthDFShiftedPaperMultiGenProg L B0 Δcka qep maxForwardJumps l tStar authH la :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          IfaceMultiCKA _ _ .unit .unit .bool .bool) :=
  castCkaR_redFSAuthDFShiftedGen L B0 Δcka qep maxForwardJumps l tStar authH la

omit [Zero Pt] in
private theorem castCkaOpsR_redFSAuthDFPaperMultiBucketMode (idOf : Party → IdentityKey)
    (L B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    castCkaOpsR ℓ Pt C Dh encPt encT lam
        (redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qep maxForwardJumps gMain la tL par :
          CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
            IfaceMultiCKA _ _ .unit .unit .bool .bool) =
      (redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qep maxForwardJumps gMain la tL par :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          IfaceMultiCKA _ _ .unit .unit .bool .bool) :=
  castCkaR_redFSAuthDFPaperMultiBucketMode L B0 1 4 qep maxForwardJumps gMain la tL par

end ShallowCastProofs

private theorem castCkaOpsR_ckaCoinBranchDFRed (idOf : Party → IdentityKey) (B0 : ℕ)
    (R₁ R₂ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      IfaceMultiCKA _ _ .unit .unit .bool .bool)
    (R₁' R₂' : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      IfaceMultiCKA _ _ .unit .unit .bool .bool)
    (h₁ : castCkaOpsR ℓ Pt C Dh encPt encT lam R₁ = R₁')
    (h₂ : castCkaOpsR ℓ Pt C Dh encPt encT lam R₂ = R₂') :
    castCkaOpsR ℓ Pt C Dh encPt encT lam
        (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT defaultIdOf lam B0 R₁ R₂) =
      ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 R₁' R₂' := by
  subst h₁; subst h₂
  exact castCkaR_coinBranchRed _ _ (Eq.refl _) R₁ R₂

@[expose] def dummyFsStage2AtomicProgExt :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam
      (C₁ := prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
      { splitIn := fig8SplitInExt ℓ Pt C Dh encPt encT lam
        adaptAIn := .unit
        adaptQ := liftStaticE (Computational.Proofs.SessionCostedFig8.Bundles.fig8AdaptQDF ℓ Pt C Dh encPt encT lam)
        adaptR := liftStaticE (Computational.Proofs.SessionCostedFig8.Bundles.fig8AdaptRDF ℓ Pt C Dh encPt encT lam)
        adaptAOut := .var .zero
        adaptOut := .var .zero }
      .unit
      (.ret (.pair .unit .unit))
      (.caseSum (.var (.succ .zero))
        (.caseSum (.var .zero)
          (.caseSum (.var .zero)
            (.caseSum (.var .zero)
              (.caseSum (.var .zero)
                (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) .unit))
                (.ret (.pair (.inl (.inl (.inl (.inl (.inr .none))))) .unit)))
              (.ret (.pair (.inl (.inl (.inl (.inr .none)))) .unit)))
            (.ret (.pair (.inl (.inl (.inr .none))) .unit)))
          (.ret (.pair (.inl (.inr .none)) .unit)))
        (.ret (.pair (.inr .none) .unit)))
      (.ret (.bool false)))
    .unit (.inl .none) (.bool false)

private theorem instDynRed_dummyFsStage2AtomicProgExt (idA idB : IdentityKey) :
    instDynRed LiftF idA idB (dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam) =
      dummyFsStage2AtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam := by
  dsimp only [dummyFsStage2AtomicProgExt, dummyFsStage2AtomicProg, compileFsDFAtomic, guardRed]
  split_ifs
  · exact instDynRed_compilePureAuxRedLift ℓ Pt C Dh encPt encT lam idA idB
      (Computational.Proofs.SessionCostedFig8.Bundles.fsPureAuxBundle
        ℓ Pt C Dh encPt encT (idsOf idA idB) lam 0 ($ᵗ (BitVec 256)))
      (Computational.Proofs.SessionCostedFig8.Bundles.ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
      (dummyFsDFShallowProg Dh encPt C ℓ encT (idsOf idA idB) lam)
      (Computational.Proofs.SessionCostedFig8.Bundles.fig8AdaptQDF ℓ Pt C Dh encPt encT lam)
      (Computational.Proofs.SessionCostedFig8.Bundles.fig8AdaptRDF ℓ Pt C Dh encPt encT lam)
      rfl _ _ _ rfl rfl rfl
  · rfl

omit [SampleableType Pt] in
private theorem fig8UnliftedOpB_mkPure_dynIds :
    ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps (fun o => fig8UnliftedOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) o = true)
        ((LiftF).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  intro p hp
  rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩

/-- Raw (unclamped) `fig8.redFSAuth` over `dynExtOps OpsF` at epoch parameter `qepR`. -/
@[expose] def fig8RedFSAuthRawExt (qepR q : ℕ) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  let _ : Inhabited Pt := ⟨0⟩
  let B0 := (q + 1) * (maxForwardJumps + 1)
  compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la
    ((q + 1) * (t - healEpoch tL) + j) qepR (min (2 * q) (q + 2)) B0
    (redFSAuthMultiBucketProg (q + 1) B0 1 qepR maxForwardJumps (decide (j = 0)) la tL
      (decide (Party.senderOf t == .A)))

private theorem instDynRed_fig8RedFSAuthRawExt (idA idB : IdentityKey)
    (qepR q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    instDynRed LiftF idA idB (fig8RedFSAuthRawExt ℓ C Dh encPt encT lam qepR q stage la j tL t) =
      (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam qepR q).redFSAuth
        stage la j tL t := by
  let _ : Inhabited Pt := ⟨0⟩
  exact instDynRed_compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam idA idB stage la _ qepR _ _ _ _
    (castCkaOpsR_redFSAuthMultiBucket ℓ C Dh encPt encT lam (idsOf idA idB)
      (q + 1) ((q + 1) * (maxForwardJumps + 1)) qepR (decide (j = 0)) la tL
      (decide (Party.senderOf t == .A)))

/-- **9. `dynFig8RedFSAuthExt` & `dynFig8RedFSAuth`** (`.fig8.redFSAuth stage la j tL t`). -/
@[expose] def dynFig8RedFSAuthExt (qep q : ℕ) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  if qep ≤ q + 4 then
    fig8RedFSAuthRawExt ℓ C Dh encPt encT lam (qep + 1) q stage la j tL t
  else if tL ∈ admissibleLastLeakGuesses (2 + 1) ((q + 4 + 1) + 1) ∧
      t ∈ Finset.Ico (healEpoch tL) ((q + 4 + 1) + 2) then
    fig8RedFSAuthRawExt ℓ C Dh encPt encT lam (q + 4 + 1) q stage la j tL t
  else
    liftStaticRed (dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))

@[expose, reducible] def dynFig8RedFSAuth (qep q : ℕ) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (t : ℕ) :=
  elimDynRed LiftF (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)

theorem dynFig8RedFSAuthExt_inst (K : MlKem) (idA idB : IdentityKey)
    (decT : PublicKey → Option Pt) (qep q : ℕ) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (t : ℕ) :
    instDynRed LiftF idA idB
        (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t := by
  rw [v1SessionRedsHaltedClamped_eq]
  dsimp only [dynFig8RedFSAuthExt, clampSessionCostedReductionFamily]
  split_ifs with hqep hcl
  · rw [v1SessionRedsHaltedRaw_fig8]
    exact instDynRed_fig8RedFSAuthRawExt ℓ C Dh encPt encT lam idA idB (qep + 1) q stage la j tL t
  · dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    simp only [hcl, v1SessionRedsHaltedRaw_fig8]
    exact instDynRed_fig8RedFSAuthRawExt ℓ C Dh encPt encT lam idA idB (q + 4 + 1) q stage la j tL t
  · dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    simp only [hcl, ↓reduceIte, instDynRed_liftStaticRed]

theorem dynFig8RedFSAuth_eval (K : MlKem) (idA idB : IdentityKey)
    (decT : PublicKey → Option Pt) (qep q : ℕ) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (t : ℕ) (A) :
    (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).eval A
        ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t).eval A () := by
  rw [elimDynRed_eval, dynFig8RedFSAuthExt_inst (K := K) (decT := decT)]


theorem liftRed_dynFig8RedFSAuth_totalQueries_eq (K : MlKem) (idA idB : IdentityKey)
    (decT : PublicKey → Option Pt) (qep q : ℕ) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (t : ℕ)
    {ι' : Type} {T' : OracleSpec ι'} (Emb : TEmbed _ T')
    (tbl : OpQTbl OpsF T') (stbl : SampQTbl (fsaeadHeaderIface ℓ Pt) T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl ((LiftF).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (wQ : _ → ℕ) (wsQ : _ → ℕ) (qRun : ℕ) :
    (liftRed (T' := T') (fsaeadHeaderIface ℓ Pt) Emb tbl stbl
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)).totalQueries
        wQ wsQ qRun =
    (liftRed (T' := T') (fsaeadHeaderIface ℓ Pt) Emb tbl stbl
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t)).totalQueries wQ wsQ qRun := by
  rw [← dynFig8RedFSAuthExt_inst (K := K) (idA := idA) (idB := idB) (decT := decT)]
  exact liftRed_elimDynRed_totalQueries_eq LiftF (fsaeadHeaderIface ℓ Pt) Emb tbl stbl hPure idA idB
    wQ wsQ _ qRun

theorem dynFig8RedFSAuth_redOps [Inhabited MlKem] (qep q : ℕ) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  refine redOps_elimDynRed_of_inst LiftF
    (fig8UnliftedOpB_mkPure_dynIds ℓ C Dh encPt encT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynFig8RedFSAuthExt_inst (K := default) (decT := fun _ => none)]
  exact clamped_fig8_redFSAuth_redOps ℓ C default defaultIdKey defaultIdKey
    Dh encPt encT (fun _ => none) lam qep q stage la j tL t

/-- Raw case-splitting `B_fs` over `dynExtOps OpsF` at epoch parameter `qepR`. -/
@[expose] def redFSAuthDFCasePaperMultiAtomicProgExt
    (stage la : Bool) (j qR q qepR : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let L := q + 1
  let B0 := (q + 1) * (maxForwardJumps + 1)
  if 2 ≤ t ∧ tL = some (t - 2) then
    if t ≤ qepR + 3 ∧ qR ≤ 2 * q + 2 then
      compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qepR qR B0
        (redFSAuthDFShiftedDir2PaperMultiProg L B0 qepR maxForwardJumps (t - 1) t la)
    else
      dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam
  else if 3 ≤ t ∧ tL = some (t - 3) then
    if t ≤ qepR + 3 ∧ qR ≤ 2 * q + 2 then
      compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qepR qR B0
        (redFSAuthDFShiftedPaperMultiProg L B0 1 qepR maxForwardJumps (t - 2) t la)
    else
      dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam
  else
    if t ≤ qepR + 3 ∧ (∀ x, tL = some x → x ≤ qepR + 3) ∧ qR ≤ 2 * q + 2 then
      compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qepR qR B0
        (redFSAuthDFPaperMultiProg L B0 1 qepR maxForwardJumps la tL t)
    else
      dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam

private theorem instDynRed_redFSAuthDFCasePaperMultiAtomicProgExt (idA idB : IdentityKey)
    (stage la : Bool) (j qR q qepR : ℕ) (tL : Option ℕ) (t : ℕ) :
    instDynRed LiftF idA idB
        (redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam stage la j qR q qepR tL t) =
      redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
        stage la j qR q qepR tL t := by
  dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt, redFSAuthDFCasePaperMultiAtomicProg,
    redFSAuthDFShiftedDir2PaperMultiAtomicProg, redFSAuthDFShiftedPaperMultiAtomicProg,
    redFSAuthDFPaperMultiAtomicProg]
  split_ifs
  · exact instDynRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam idA idB
      stage la j qepR qR _ _ _
      (castCkaOpsR_redFSAuthDFShiftedGen ℓ C Dh encPt encT lam (idsOf idA idB)
        (q + 1) ((q + 1) * (maxForwardJumps + 1)) 0 qepR (t - 1) t false la)
  · exact instDynRed_dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam idA idB
  · exact instDynRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam idA idB
      stage la j qepR qR _ _ _
      (castCkaOpsR_redFSAuthDFShiftedGen ℓ C Dh encPt encT lam (idsOf idA idB)
        (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qepR (t - 2) t true la)
  · exact instDynRed_dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam idA idB
  · exact instDynRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam idA idB
      stage la j qepR qR _ _ _
      (castCkaOpsR_redFSAuthDFPaperMulti ℓ C Dh encPt encT lam (idsOf idA idB)
        (q + 1) ((q + 1) * (maxForwardJumps + 1)) qepR la tL t)
  · exact instDynRed_dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam idA idB

/-- **10. `dynBFsExt` & `dynBFs`** (`.B_fs stage la j tL t`). -/
@[expose] def dynBFsExt (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  if qep ≤ q + 4 then
    redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam
      stage la j (min (2 * q) (q + 2)) q (qep + 1) tL t
  else if t < (q + 4 + 1) + 2 then
    redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam
      stage la j (min (2 * q) (q + 2)) q (q + 4 + 1) tL t
  else
    liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))

@[expose, reducible] def dynBFs (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :=
  elimDynRed LiftF (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)

theorem dynBFsExt_inst (K : MlKem) (idA idB : IdentityKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    instDynRed LiftF idA idB
        (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j tL t := by
  rw [v1SessionRedsHaltedClamped_eq]
  dsimp only [dynBFsExt, clampSessionCostedReductionFamily]
  split_ifs with hqep hlt
  · rw [v1SessionRedsHaltedRaw_eq]
    exact instDynRed_redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam idA idB
      stage la j _ q (qep + 1) tL t
  · dsimp only [clampSessionCostedReductions, clampDFFsRed]
    simp only [hlt, ↓reduceIte, v1SessionRedsHaltedRaw_eq]
    exact instDynRed_redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam idA idB
      stage la j _ q (q + 4 + 1) tL t
  · dsimp only [clampSessionCostedReductions, clampDFFsRed]
    simp only [hlt, ↓reduceIte, instDynRed_liftStaticRed]

theorem dynBFs_eval (K : MlKem) (idA idB : IdentityKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) (A) :
    (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).eval A ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j tL t).eval A () := by
  rw [elimDynRed_eval, dynBFsExt_inst (K := K) (decT := decT)]


theorem dynBFs_redOps [Inhabited MlKem] (qep q : ℕ) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  refine redOps_elimDynRed_of_inst LiftF
    (fig8UnliftedOpB_mkPure_dynIds ℓ C Dh encPt encT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynBFsExt_inst (K := default) (decT := fun _ => none)]
  exact v1SessionRedsHaltedClamped_B_fs_redOps C default defaultIdKey defaultIdKey
    Dh encPt encT (fun _ => none) lam qep q stage la j tL t

/-- Raw bucketed `B_fs_u` over `dynExtOps OpsF` at epoch parameter `qepR`. -/
@[expose] def bFsURawExt (qepR q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let L := q + 1
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let qepC := min qepR (q + 11)
  let qR := min (2 * q) (q + 2)
  if healEpoch tL ≤ t ∧ t ≤ qepC + 3 ∧ j < q then
    if (∀ x, tL = some x → x ≤ qepC + 3) ∧ qR ≤ 2 * q + 2 then
      compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la
        (q * (t - healEpoch tL) + j) qepC qR B0
        (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT defaultIdOf lam B0
          (redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qepC maxForwardJumps true la tL par)
          (redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qepC maxForwardJumps false la tL par))
    else
      dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam
  else
    dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam

private theorem instDynRed_bFsURawExt (K : MlKem) (idA idB : IdentityKey)
    (decT : PublicKey → Option Pt) (qep₀ q : ℕ) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (par : Bool) (t : ℕ) :
    instDynRed LiftF idA idB (bFsURawExt ℓ C Dh encPt encT lam (qep₀ + 1) q stage la j tL par t) =
      (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep₀ q).B_fs_u
        stage la j tL par t := by
  rw [v1SessionRedsHaltedRaw_eq]
  dsimp only [bFsURawExt, v1SessionRedsPaper, redFSAuthDFPaperMultiBucketAtomicProg]
  split_ifs
  · exact instDynRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam idA idB stage la
      _ _ _ _ _ _
      (castCkaOpsR_ckaCoinBranchDFRed ℓ C Dh encPt encT lam (idsOf idA idB) _ _ _ _ _
        (castCkaOpsR_redFSAuthDFPaperMultiBucketMode ℓ C Dh encPt encT lam (idsOf idA idB)
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) (min (qep₀ + 1) (q + 11)) true la tL par)
        (castCkaOpsR_redFSAuthDFPaperMultiBucketMode ℓ C Dh encPt encT lam (idsOf idA idB)
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) (min (qep₀ + 1) (q + 11)) false la tL par))
  · exact instDynRed_dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam idA idB
  · exact instDynRed_dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam idA idB

/-- **11. `dynBFsUExt` & `dynBFsU`** (`.B_fs_u stage la j tL par t`). -/
@[expose] def dynBFsUExt (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  if qep ≤ q + 4 then
    bFsURawExt ℓ C Dh encPt encT lam (qep + 1) q stage la j tL par t
  else if tL ∈ admissibleLastLeakGuesses 4 ((q + 4 + 1) + 1) ∧
      t ∈ Finset.Ico (healEpoch tL) ((q + 4 + 1) + 2) then
    bFsURawExt ℓ C Dh encPt encT lam (q + 4 + 1) q stage la j tL par t
  else
    liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))

@[expose, reducible] def dynBFsU (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) :=
  elimDynRed LiftF (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)

theorem dynBFsUExt_inst (K : MlKem) (idA idB : IdentityKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    instDynRed LiftF idA idB
        (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t := by
  rw [v1SessionRedsHaltedClamped_eq]
  dsimp only [dynBFsUExt, clampSessionCostedReductionFamily]
  split_ifs with hqep hcl
  · exact instDynRed_bFsURawExt ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t
  · dsimp only [clampSessionCostedReductions]
    simp only [hcl]
    exact instDynRed_bFsURawExt ℓ C Dh encPt encT lam K idA idB decT (q + 4) q stage la j tL par t
  · dsimp only [clampSessionCostedReductions]
    simp only [hcl, ↓reduceIte, instDynRed_liftStaticRed]

theorem dynBFsU_eval (K : MlKem) (idA idB : IdentityKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) (A) :
    (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).eval A ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t).eval A () := by
  rw [elimDynRed_eval, dynBFsUExt_inst (K := K) (decT := decT)]


theorem dynBFsU_redOps [Inhabited MlKem] (qep q : ℕ) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
  refine redOps_elimDynRed_of_inst LiftF
    (fig8UnliftedOpB_mkPure_dynIds ℓ C Dh encPt encT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynBFsUExt_inst (K := default) (decT := fun _ => none)]
  exact v1SessionRedsHaltedClamped_B_fs_u_redOps C default defaultIdKey defaultIdKey
    Dh encPt encT (fun _ => none) lam qep q stage la j tL par t


end Group4BConcrete

/-! ## 4. Group 5: Outer Session Simulators (`12–13/13`) -/


@[expose] def sOpPureExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ (o.dom ℓ Pt)) :
    Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ (o.cod ℓ Pt) :=
  @Expr.op (atomicSig ℓ Pt) (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl o))))) a

@[expose] def sOpSymExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicSymOp)
    (a : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ (o.dom ℓ Pt)) :
    Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ (o.cod ℓ Pt) :=
  @Expr.op (atomicSig ℓ Pt) (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))))) a

section Group5OuterSims

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "SOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SOpsExt" => dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
local notation "SL" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
local notation "FIface" => fig8SmIface ℓ Pt
local notation "DFIface" => fig8SmIfaceDF ℓ Pt

/-! ### 3 Dynamic-Identity Leaf Expressions (`toGhostEExt`, `runFig8WithIdsExt`, `kDecryptAtomicEExt`) -/

/-- Dynamic-identity counterpart of `SimFig8State.toGhostE`. -/
@[expose] def toGhostEExt (B_skip : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr SOpsExt Γ (simBaseT ℓ Pt)) (qE : Expr SOpsExt Γ .bool)
    (stE : Expr SOpsExt Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    Expr SOpsExt Γ GhostStT :=
  .letE (.pair sE (.pair qE stE))
    (let s0 : Expr SOpsExt _ (simBaseT ℓ Pt) := .fst .v0
     let q0 : Expr SOpsExt _ .bool := .fst (.snd .v0)
     let pn0 := pGet (.fst (.snd (.snd s0))) q0
     let rk0 := Expr.fst (.snd (.snd (.snd .v0)))
     let idLoc := Expr.ite q0 (dynIdKeyE true) (dynIdKeyE false)
     let idRem := Expr.some (.ite q0 (dynIdKeyE false) (dynIdKeyE true))
     let verE := sOpPureExt (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) .unit
     let tailE := liftStaticE
       (toGhostTailE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
         (decT := decT) (lam := lam) B_skip (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
     sOpPureExt .ghostStateJoin
       (.pair q0 (.pair verE (.pair idLoc (.pair idRem (.pair rk0 (.pair pn0 tailE)))))))

omit [SampleableType Pt] in
theorem instDynExpr_toGhostEExt (idA idB : IdentityKey) (B_skip : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr SOpsExt Γ (simBaseT ℓ Pt)) (qE : Expr SOpsExt Γ .bool)
    (stE : Expr SOpsExt Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    instDynExpr SL idA idB (toGhostEExt C K Dh encPt encT decT lam B_skip sE qE stE) =
      toGhostE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) idA idB B_skip
        (instDynExpr SL idA idB sE) (instDynExpr SL idA idB qE) (instDynExpr SL idA idB stE) := by
  dsimp only [toGhostEExt, toGhostE, sOpPureExt, dynIdKeyE, instDynExpr, pureOpLiftSession]
  rw [instDynExpr_liftStaticE]
  rfl

/-- Dynamic-identity counterpart of `SimFig8State.runFig8WithIds`. -/
@[expose] def runFig8WithIdsExt {Γ : List (Ty ASig)} {a b : Ty ASig}
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b)
    (arg : Expr SOpsExt Γ a) : Expr SOpsExt Γ b :=
  .letE (.pair arg (.pair (dynIdKeyE false) (dynIdKeyE true)))
    (.letE (.snd .v0)
      (.letE (.fst .v1)
        (liftStaticE
          (liftFig8Expr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam)
            (Expr.renameM
              (fun ⦃_⦄ v => match v with
                | .zero => .zero
                | .succ .zero => .succ .zero)
              f)))))

omit [SampleableType Pt] in
theorem instDynExpr_runFig8WithIdsExt (idA idB : IdentityKey) {Γ : List (Ty ASig)} {a b : Ty ASig}
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b)
    (arg : Expr SOpsExt Γ a) :
    instDynExpr SL idA idB (runFig8WithIdsExt C K Dh encPt encT decT lam f arg) =
      runFig8WithIds (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB f (instDynExpr SL idA idB arg) := by
  dsimp only [runFig8WithIdsExt, runFig8WithIds, dynIdKeyE, instDynExpr, pureOpLiftSession]
  rw [instDynExpr_liftStaticE]
  rfl

/-- Dynamic-identity counterpart of `SimFig8Crypto.kDecryptAtomicE`. -/
@[expose] def kDecryptAtomicEExt (B_cap : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (seedE : Expr SOpsExt Γ (B 32)) :
    Expr SOpsExt Γ (.opt (kDecOutT ℓ Pt)) :=
  let P0 := paramsV1 C K defaultIdKey defaultIdKey
  .letE (.pair qBE (.pair wE (.pair c'E seedE)))
    (let w0 : Expr SOpsExt _ (B 32) := .fst (.snd .v0)
     let c'0 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd .v0))
     let lPubOptE : Expr SOpsExt _ (.opt (lpubT (ℓ := ℓ) (Pt := Pt))) :=
       .letE (.snd (.snd c'0))
         (liftStaticE
           (liftFig8Expr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
             (decT := decT) (lam := lam) (Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr ℓ Pt C Dh encPt encT lam .v0)))
     let kDecOptE : Expr SOpsExt _ (.opt (PlainT (ℓ := ℓ) (Pt := Pt))) :=
       .caseOpt (sOpPureExt .signalMsgParse w0) .none
         (let b1 : Expr SOpsExt _ _ := .v1
          let c'1 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd b1))
          let seed1 : Expr SOpsExt _ (B 32) := .snd (.snd (.snd b1))
          .letE (sOpSymExt .deriveMsgKeys
              (.pair (sOpPureExt .bytesToBv256 seed1)
                (.pair (sOpPureExt (.u32Lit 0#32) .unit)
                  (.some (.snd (.snd (.snd c'1)))))))
            (let b2 : Expr SOpsExt _ _ := .v2
             let q2 : Expr SOpsExt _ .bool := .fst b2
             let w2 : Expr SOpsExt _ (B 32) := .fst (.snd b2)
             let expAddr := Expr.ite q2
               (liftStaticE (optBytesLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                 (encT := encT) (decT := decT) (lam := lam) P0.addrAB))
               (liftStaticE (optBytesLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                 (encT := encT) (decT := decT) (lam := lam) P0.addrBA))
             let idSender := Expr.ite q2 (dynIdKeyE false) (dynIdKeyE true)
             let idRecv := Expr.ite q2 (dynIdKeyE true) (dynIdKeyE false)
             .ite (.not (sOpSymExt .signalMsgVerifyMac
                 (.pair w2 (.pair expAddr (.pair idSender (.pair idRecv (.fst (.snd .v0))))))))
               .none
               (sOpSymExt .aes256CbcDec
                 (.pair (.fst .v0) (.pair (.fst (.snd (.snd .v0))) (.fst (.snd .v1)))))))
     .letE (.pair lPubOptE kDecOptE)
       (.caseOpt (.fst .v0) .none
         (.caseOpt (.snd .v1) .none
           (let c'3 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd .v3))
            .some (.pair (minN (.fst (.fst c'3)) (.nat B_cap))
              (.pair (minN (.fst (.snd c'3)) (.nat B_cap))
                (.pair .v1 .v0)))))))

omit [SampleableType Pt] in
theorem instDynExpr_kDecryptAtomicEExt (idA idB : IdentityKey) (B_cap : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (seedE : Expr SOpsExt Γ (B 32)) :
    instDynExpr SL idA idB (kDecryptAtomicEExt C K Dh encPt encT decT lam B_cap qBE wE c'E seedE) =
      kDecryptAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB B_cap
        (instDynExpr SL idA idB qBE) (instDynExpr SL idA idB wE)
        (instDynExpr SL idA idB c'E) (instDynExpr SL idA idB seedE) := by
  dsimp only [kDecryptAtomicEExt, kDecryptAtomicE, kDecryptAtomicPE, sOpPureExt, sOpSymExt,
    minN, CryptoGames.SM.leN, dynIdKeyE, instDynExpr, pureOpLiftSession]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_liftStaticE]
  rfl

/-! ### Shared `SimFig8Kept` & `SimFig8Crypto` Dynamic Wrappers -/

@[expose] def fig8SendStepAtomicEExt (B_cl : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (fig8StT (ℓ := ℓ) (Pt := Pt)))
    (mcOptE : Expr SOpsExt Γ (.opt (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) BV256))) :
    Expr SOpsExt Γ
      (.prod .bool (.prod (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)))) :=
  .letE (.pair stE (.caseOpt mcOptE
      (liftStaticE (defaultMcAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))) .v0))
    (let st0 : Expr SOpsExt _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .fst .v0
     let m0 : Expr SOpsExt _ (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) := .fst (.snd .v0)
     let r0 : Expr SOpsExt _ BV256 := .snd (.snd .v0)
     let sendsNext : Expr SOpsExt _ .bool := sendsInE (f8Id st0) (.add (f8Tcur st0) (.nat 1))
     let s1E : Expr SOpsExt _ (fig8StT (ℓ := ℓ) (Pt := Pt)) :=
       .ite sendsNext
         (.letE (runFig8WithIdsExt C K Dh encPt encT decT lam
             (ckaSendExpr ℓ Pt C Dh encPt encT lam) (.pair (f8Gamma st0) r0))
           (.letE (runFig8WithIdsExt C K Dh encPt encT decT lam
               (prngUpExpr ℓ Pt C Dh encPt encT lam) (.pair (f8Root (.fst .v1)) (.snd (.snd .v0))))
             (let stOuter : Expr SOpsExt _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .fst .v2
              let cOut : Expr SOpsExt _ (.prod _ (.prod PtT PtT)) := .v1
              let pOut : Expr SOpsExt _ (.prod BV256 BV256) := .v0
              f8Mk (f8Id stOuter) (.fst pOut) (.some (.pair (.snd pOut) (.nat 0)))
                (f8VR stOuter) (.fst cOut) (.some (.fst (.snd cOut)))
                (.add (f8Tcur stOuter) (.nat 1)))))
         st0
     .letE (.pair sendsNext (.pair s1E m0))
       (let sn1 : Expr SOpsExt _ .bool := .fst .v0
        let s1 : Expr SOpsExt _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd .v0)
        let hdrClamped := Expr.pair (.ite (.lt (f8Tcur s1) (.nat B_cl)) (f8Tcur s1) (.nat B_cl)) (f8Cur s1)
        .pair sn1
          (.caseOpt (f8VS s1)
            (.pair s1 (.pair hdrClamped
              (runFig8WithIdsExt C K Dh encPt encT decT lam
                (defaultEExpr ℓ Pt C Dh encPt encT lam) .unit)))
            (.letE
              (runFig8WithIdsExt C K Dh encPt encT decT lam (fsSendExpr ℓ Pt C Dh encPt encT lam)
                (.pair .v0
                  (.pair (.pair (f8Tcur (.fst (.snd .v1))) (f8Cur (.fst (.snd .v1))))
                    (.snd (.snd .v1)))))
              (let s1Inner : Expr SOpsExt _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd .v2)
               let out : Expr SOpsExt _ (.prod fsSendStT lctT) := .v0
               let tc := f8Tcur s1Inner
               .pair
                 (f8Mk (f8Id s1Inner) (f8Root s1Inner) (.some (.fst out))
                   (f8VR s1Inner) (f8Gamma s1Inner) (f8Cur s1Inner) tc)
                 (.pair (.pair (.ite (.lt tc (.nat B_cl)) tc (.nat B_cl)) (f8Cur s1Inner))
                   (.snd out)))))))

omit [SampleableType Pt] in
private theorem instDynExpr_fig8SendStepAtomicEExt (idA idB : IdentityKey) (B_cl : ℕ)
    {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (fig8StT (ℓ := ℓ) (Pt := Pt)))
    (mcOptE : Expr SOpsExt Γ (.opt (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) BV256))) :
    instDynExpr SL idA idB (fig8SendStepAtomicEExt C K Dh encPt encT decT lam B_cl stE mcOptE) =
      fig8SendStepAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB B_cl
        (instDynExpr SL idA idB stE) (instDynExpr SL idA idB mcOptE) := by
  dsimp only [fig8SendStepAtomicEExt, fig8SendStepAtomicE, f8Mk, f8Id, f8Root, f8VS, f8VR,
    f8Gamma, f8Cur, f8Tcur, sendsInE, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_runFig8WithIdsExt, instDynExpr_runFig8WithIdsExt,
    instDynExpr_runFig8WithIdsExt, instDynExpr_runFig8WithIdsExt]
  rfl

@[expose] def fsReceiveAtomicEExt (B0 B_cl : ℕ) {Γ : List (Ty ASig)}
    (vE : Expr SOpsExt Γ (fsRecvStT (ℓ := ℓ) (Pt := Pt)))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr SOpsExt Γ
      (.opt (.prod (fsRecvStT (ℓ := ℓ) (Pt := Pt))
        (.prod .nat (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))) :=
  runFig8WithIdsExt C K Dh encPt encT decT lam
    (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B_cl) (.pair vE cE)

omit [SampleableType Pt] in
private theorem instDynExpr_fsReceiveAtomicEExt (idA idB : IdentityKey) (B0 B_cl : ℕ)
    {Γ : List (Ty ASig)}
    (vE : Expr SOpsExt Γ (fsRecvStT (ℓ := ℓ) (Pt := Pt)))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    instDynExpr SL idA idB (fsReceiveAtomicEExt C K Dh encPt encT decT lam B0 B_cl vE cE) =
      fsReceiveAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB B0 B_cl
        (instDynExpr SL idA idB vE) (instDynExpr SL idA idB cE) := by
  dsimp only [fsReceiveAtomicEExt, fsReceiveAtomicE]
  rw [instDynExpr_runFig8WithIdsExt]
  rfl

@[expose] def fig8ReceiveAtomicEExt (B0 B_cl : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (fig8StT (ℓ := ℓ) (Pt := Pt)))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr SOpsExt Γ
      (.opt (.prod (fig8StT (ℓ := ℓ) (Pt := Pt))
        (.prod .nat (.prod .nat (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))))) :=
  .letE (.pair stE cE)
    (let st0 : Expr SOpsExt _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .fst .v0
     let c0 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .snd .v0
     let t0 : Expr SOpsExt _ .nat := .fst (.fst c0)
     .ite (orE (sendsInE (f8Id st0) t0) (.lt (.add (f8Tcur st0) (.nat 1)) t0))
       .none
       (let s1Opt : Expr SOpsExt _ (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) :=
          .ite (.eqN t0 (.add (f8Tcur st0) (.nat 1)))
            (.caseOpt (.snd (.fst c0))
              .none
              (.letE (runFig8WithIdsExt C K Dh encPt encT decT lam
                  (ckaRecvExpr ℓ Pt C Dh encPt encT lam) (.pair (f8Gamma (.fst .v1)) .v0))
                (.letE (runFig8WithIdsExt C K Dh encPt encT decT lam
                    (prngUpExpr ℓ Pt C Dh encPt encT lam) (.pair (f8Root (.fst .v2)) (.snd .v0)))
                  (let stOuter : Expr SOpsExt _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .fst .v3
                   let tOuter : Expr SOpsExt _ .nat := .fst (.fst (.snd .v3))
                   let kOut : Expr SOpsExt _ (.prod _ PtT) := .v1
                   let pOut : Expr SOpsExt _ (.prod BV256 BV256) := .v0
                   .some
                     (f8Mk (f8Id stOuter) (.fst pOut) (f8VS stOuter)
                       (.tset (f8VR stOuter) tOuter
                         (.some (.pair (.snd pOut) (.pair (.nat 0) .nil))))
                       (.fst kOut) (f8Cur stOuter) tOuter)))))
            (.some st0)
        .caseOpt s1Opt
          .none
          (let s1 : Expr SOpsExt _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .v0
           let c1 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .snd .v1
           let t1 : Expr SOpsExt _ .nat := .fst (.fst c1)
           .caseOpt (.tget (f8VR s1) t1)
             .none
             (.caseOpt (fsReceiveAtomicEExt C K Dh encPt encT decT lam B0 B_cl .v0 (.snd .v2))
               .none
               (let s1Inner : Expr SOpsExt _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .v2
                let tInner : Expr SOpsExt _ .nat := .fst (.fst (.snd .v3))
                let res : Expr SOpsExt _ (.prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) := .v0
                .some
                  (.pair
                    (f8Mk (f8Id s1Inner) (f8Root s1Inner) (f8VS s1Inner)
                      (.tset (f8VR s1Inner) tInner (.some (.fst res)))
                      (f8Gamma s1Inner) (f8Cur s1Inner) (f8Tcur s1Inner))
                    (.pair (.ite (.lt tInner (.nat B_cl)) tInner (.nat B_cl)) (.snd res))))))))

omit [SampleableType Pt] in
private theorem instDynExpr_fig8ReceiveAtomicEExt (idA idB : IdentityKey) (B0 B_cl : ℕ)
    {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (fig8StT (ℓ := ℓ) (Pt := Pt)))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    instDynExpr SL idA idB (fig8ReceiveAtomicEExt C K Dh encPt encT decT lam B0 B_cl stE cE) =
      fig8ReceiveAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB B0 B_cl
        (instDynExpr SL idA idB stE) (instDynExpr SL idA idB cE) := by
  dsimp only [fig8ReceiveAtomicEExt, fig8ReceiveAtomicE, f8Mk, f8Id, f8Root, f8VS, f8VR,
    f8Gamma, f8Cur, f8Tcur, orE, sendsInE, instDynExpr]
  rw [instDynExpr_runFig8WithIdsExt, instDynExpr_runFig8WithIdsExt,
    instDynExpr_fsReceiveAtomicEExt]
  rfl

@[expose] def keptSendAtomicEExt {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt)) : Expr SOpsExt Γ (keptT ℓ Pt) :=
  .letE kE
    (.caseOpt (.fst .v0)
      .v0
      (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1)))
        (.pair .none (f8VR .v0))
        (.pair
          (.some (.fst (.snd (fig8SendStepAtomicEExt C K Dh encPt encT decT lam 0 .v0 .none))))
          (.snd .v1))))

omit [SampleableType Pt] in
private theorem instDynExpr_keptSendAtomicEExt (idA idB : IdentityKey) {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt)) :
    instDynExpr SL idA idB (keptSendAtomicEExt C K Dh encPt encT decT lam kE) =
      keptSendAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB (instDynExpr SL idA idB kE) := by
  dsimp only [keptSendAtomicEExt, keptSendAtomicE, f8Id, f8Tcur, f8VR, sendsInE, instDynExpr]
  rw [instDynExpr_fig8SendStepAtomicEExt]
  rfl

@[expose] def keptRecvAtomicEExt (T : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr SOpsExt Γ (keptT ℓ Pt) :=
  .letE (.pair kE cE)
    (let k0 : Expr SOpsExt _ (keptT ℓ Pt) := .fst .v0
     let c0 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .snd .v0
     .caseOpt (.fst k0)
       (let t0 : Expr SOpsExt _ .nat := .fst (.fst c0)
        let v'E : Expr SOpsExt _ (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) :=
          .caseOpt (.tget (.snd k0) t0)
            .none
            (.caseOpt (fsReceiveAtomicEExt C K Dh encPt encT decT lam T 0
                (sanRSAtomicE T .v0) (.snd .v1))
              .none
              (.some (.fst .v0)))
        .pair .none (.tset (.snd k0) t0 v'E))
       (.caseOpt
         (fig8ReceiveAtomicEExt C K Dh encPt encT decT lam T 0
           (liftStaticE (sanAtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
             (encT := encT) (decT := decT) (lam := lam) T (.fst (.fst (.snd .v1))) .v0))
           (.snd .v1))
         (.pair .none (f8VR .v0))
         (.pair (.some (.fst .v0)) (.snd (.fst .v2)))))

omit [SampleableType Pt] in
private theorem instDynExpr_keptRecvAtomicEExt (idA idB : IdentityKey) (T : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    instDynExpr SL idA idB (keptRecvAtomicEExt C K Dh encPt encT decT lam T kE cE) =
      keptRecvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB T
        (instDynExpr SL idA idB kE) (instDynExpr SL idA idB cE) := by
  dsimp only [keptRecvAtomicEExt, keptRecvAtomicE, sanRSAtomicE, f8VR, instDynExpr]
  rw [instDynExpr_fsReceiveAtomicEExt, instDynExpr_fig8ReceiveAtomicEExt, instDynExpr_liftStaticE]
  rfl

@[expose] def keptEvalAtomicEExt (T B_cl : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr SOpsExt Γ
      (.opt (.opt (.prod .nat (.prod .nat (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))))) :=
  .letE (.pair kE cE)
    (let k0 : Expr SOpsExt _ (keptT ℓ Pt) := .fst .v0
     let c0 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .snd .v0
     .caseOpt (.fst k0)
       (.caseOpt (.tget (.snd k0) (.fst (.fst c0)))
         .none
         (.some
           (.caseOpt (fsReceiveAtomicEExt C K Dh encPt encT decT lam T B_cl
               (sanRSAtomicE T .v0) (.snd .v1))
             .none
             (.some (.pair (.fst (.fst (.snd .v2))) (.snd .v0))))))
       (.some
         (.caseOpt
           (fig8ReceiveAtomicEExt C K Dh encPt encT decT lam T B_cl
             (liftStaticE (sanAtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
               (encT := encT) (decT := decT) (lam := lam) T (.fst (.fst (.snd .v1))) .v0))
             (.snd .v1))
           .none
           (.some (.snd .v0)))))

omit [SampleableType Pt] in
private theorem instDynExpr_keptEvalAtomicEExt (idA idB : IdentityKey) (T B_cl : ℕ)
    {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    instDynExpr SL idA idB (keptEvalAtomicEExt C K Dh encPt encT decT lam T B_cl kE cE) =
      keptEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB T B_cl
        (instDynExpr SL idA idB kE) (instDynExpr SL idA idB cE) := by
  dsimp only [keptEvalAtomicEExt, keptEvalAtomicE, sanRSAtomicE, instDynExpr]
  rw [instDynExpr_fsReceiveAtomicEExt, instDynExpr_fig8ReceiveAtomicEExt, instDynExpr_liftStaticE]
  rfl

@[expose] def sentEvalAtomicEExt (L B_cl : ℕ) {Γ : List (Ty ASig)}
    (sentE : Expr SOpsExt Γ (.list (sentEntryT ℓ Pt)))
    (cE c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr SOpsExt Γ
      (.opt (.opt (.prod .nat (.prod .nat (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))))) :=
  .letE (.pair sentE (.pair cE c'E))
    (let sent0 : Expr SOpsExt _ (.list (sentEntryT ℓ Pt)) := .fst .v0
     .caseOpt
       (.findB L sent0
         (liftStaticE (eqFig8CAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
           (encT := encT) (decT := decT) (lam := lam) (.fst .v0) (.fst (.snd .v1)))))
       .none
       (.some
         (.caseOpt
           (fsReceiveAtomicEExt C K Dh encPt encT decT lam 0 B_cl
             (senderToFreshVrAtomicE (.snd .v0)) (.snd (.snd .v1)))
           .none
           (.some (.pair (.fst (.fst (.snd (.snd .v2)))) (.snd .v0))))))

omit [SampleableType Pt] in
private theorem instDynExpr_sentEvalAtomicEExt (idA idB : IdentityKey) (L B_cl : ℕ)
    {Γ : List (Ty ASig)}
    (sentE : Expr SOpsExt Γ (.list (sentEntryT ℓ Pt)))
    (cE c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    instDynExpr SL idA idB (sentEvalAtomicEExt C K Dh encPt encT decT lam L B_cl sentE cE c'E) =
      sentEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB L B_cl
        (instDynExpr SL idA idB sentE) (instDynExpr SL idA idB cE)
        (instDynExpr SL idA idB c'E) := by
  dsimp only [sentEvalAtomicEExt, sentEvalAtomicE, senderToFreshVrAtomicE, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_fsReceiveAtomicEExt]
  rfl

@[expose] def knownSeedDecryptAtomicFastCExt (L Kc B_cap : ℕ)
    {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T) {Γ : List (Ty ASig)}
    (snapsE : Expr SOpsExt Γ (.list (snapT ℓ Pt)))
    (qBE : Expr SOpsExt Γ .bool) (tE : Expr SOpsExt Γ .nat) (wE : Expr SOpsExt Γ (B 32))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Comp SOpsExt I' Γ (.opt (.opt (kDecOutT ℓ Pt))) :=
  .bind (.ret (.pair snapsE (.pair qBE (.pair tE (.pair wE c'E)))))
    (.bind
      (liftStaticC (knownSeedBAtomicFastC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) I' L Kc
        (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))))
      (.ret (.caseOpt .v0 .none
        (.some (kDecryptAtomicEExt C K Dh encPt encT decT lam B_cap
          (.fst (.snd .v2))
          (.fst (.snd (.snd (.snd .v2))))
          (.snd (.snd (.snd (.snd .v2))))
          .v0)))))

omit [SampleableType Pt] in
private theorem instDynComp_knownSeedDecryptAtomicFastCExt (idA idB : IdentityKey)
    (L Kc B_cap : ℕ) {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T) {Γ : List (Ty ASig)}
    (snapsE : Expr SOpsExt Γ (.list (snapT ℓ Pt)))
    (qBE : Expr SOpsExt Γ .bool) (tE : Expr SOpsExt Γ .nat) (wE : Expr SOpsExt Γ (B 32))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    instDynComp SL idA idB
      (knownSeedDecryptAtomicFastCExt C K Dh encPt encT decT lam L Kc B_cap I'
        snapsE qBE tE wE c'E) =
      knownSeedDecryptAtomicFastC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB L Kc B_cap I'
        (instDynExpr SL idA idB snapsE) (instDynExpr SL idA idB qBE)
        (instDynExpr SL idA idB tE) (instDynExpr SL idA idB wE)
        (instDynExpr SL idA idB c'E) := by
  dsimp only [knownSeedDecryptAtomicFastCExt, knownSeedDecryptAtomicFastC, instDynComp, instDynExpr]
  rw [instDynComp_liftStaticC, instDynExpr_kDecryptAtomicEExt]
  rfl

/-! ### 12/13: `dynSimFig8` (Tracker-Halted Figure 8 Outer Simulator) -/

@[expose] def scPostSendAtomicEExt {Γ : List (Ty ASig)}
    (sCE : Expr SOpsExt Γ (simFullT ℓ Pt)) (s1E : Expr SOpsExt Γ (simMirT ℓ Pt))
    (qBE : Expr SOpsExt Γ .bool) (m0E : Expr SOpsExt Γ PlainT) (chBE : Expr SOpsExt Γ .bool)
    (pq'E : Expr SOpsExt Γ (B 32)) (pnE : Expr SOpsExt Γ U32)
    (cVE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr SOpsExt Γ (.prod (B 32) (simFullT ℓ Pt)) :=
  .letE (.pair sCE (.pair s1E (.pair qBE (.pair m0E (.pair chBE (.pair pq'E (.pair pnE cVE)))))))
    (.letE
      (liftStaticE (toWireAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))))
      (.letE (keptSendAtomicEExt C K Dh encPt encT decT lam
          (pGet (scKept (.fst .v1)) (.fst (.snd (.snd .v1)))))
        (let ks0 : Expr SOpsExt _ (keptT ℓ Pt) := .v0
         let w0 : Expr SOpsExt _ (B 32) := .v1
         let sC2 : Expr SOpsExt _ (simFullT ℓ Pt) := .fst .v2
         let s12 : Expr SOpsExt _ (simMirT ℓ Pt) := .fst (.snd .v2)
         let q2 : Expr SOpsExt _ .bool := .fst (.snd (.snd .v2))
         let m2 : Expr SOpsExt _ PlainT := .fst (.snd (.snd (.snd .v2)))
         let ch2 : Expr SOpsExt _ .bool := .fst (.snd (.snd (.snd (.snd .v2))))
         let pq2 : Expr SOpsExt _ (B 32) := .fst (.snd (.snd (.snd (.snd (.snd .v2)))))
         let pn2 : Expr SOpsExt _ U32 := .fst (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))
         let c2 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
           .snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))
         let b2 := scBase sC2
         let posE : Expr SOpsExt _ (posTy (S' := ASig)) :=
           .pair q2 (.pair (pGet (mEpoch s12) q2) (.add (pGet (mIdx s12) q2) (.nat 1)))
         let recE : Expr SOpsExt _ (simRecT ℓ Pt) := .pair posE (.pair m2 w0)
         let mir'E := mRecordE s12 q2 recE ch2
         let base'E := ssMk mir'E
           (pSet (ssPq b2) q2 pq2) (pSet (ssPn b2) q2 pn2) (ssUnackA b2)
           (.cons (.pair w0 c2) (ssHonest b2)) (ssChains b2) (ssAmb b2) (ssStopped b2)
         let kept'E := pSet (scKept sC2) q2 ks0
         let sent'E : Expr SOpsExt _ (.list (sentEntryT ℓ Pt)) :=
           .caseOpt (.fst (pGet (scKept sC2) q2))
             (scSent sC2)
             (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1)))
               (scSent (.fst .v3))
               (.caseOpt (f8VS .v0)
                 (scSent (.fst .v3))
                 (.cons (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4))))))) .v0)
                   (scSent (.fst .v4)))))
         .pair w0 (scMk base'E kept'E sent'E (scSnaps sC2)))))

omit [SampleableType Pt] in
private theorem instDynExpr_scPostSendAtomicEExt (idA idB : IdentityKey) {Γ : List (Ty ASig)}
    (sCE : Expr SOpsExt Γ (simFullT ℓ Pt)) (s1E : Expr SOpsExt Γ (simMirT ℓ Pt))
    (qBE : Expr SOpsExt Γ .bool) (m0E : Expr SOpsExt Γ PlainT) (chBE : Expr SOpsExt Γ .bool)
    (pq'E : Expr SOpsExt Γ (B 32)) (pnE : Expr SOpsExt Γ U32)
    (cVE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    instDynExpr SL idA idB
      (scPostSendAtomicEExt C K Dh encPt encT decT lam sCE s1E qBE m0E chBE pq'E pnE cVE) =
      scPostSendAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB
        (instDynExpr SL idA idB sCE) (instDynExpr SL idA idB s1E)
        (instDynExpr SL idA idB qBE) (instDynExpr SL idA idB m0E)
        (instDynExpr SL idA idB chBE) (instDynExpr SL idA idB pq'E)
        (instDynExpr SL idA idB pnE) (instDynExpr SL idA idB cVE) := by
  dsimp only [scPostSendAtomicEExt, scPostSendAtomicE, pGet, pSet, scBase, scKept, scSent,
    scSnaps, scMk, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, ssMk, mEpoch,
    mIdx, mRecordE, f8Id, f8Tcur, f8VS, sendsInE, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_keptSendAtomicEExt]
  rfl

@[expose] def simFig8HaltedSendHookCExt (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (simHaltedT ℓ Pt))
    (qBE : Expr SOpsExt Γ .bool)
    (m0E : Expr SOpsExt Γ PlainT)
    (chalE : Expr SOpsExt Γ (.opt PlainT))
    (rE : Expr SOpsExt Γ (.opt BV512)) :
    Comp SOpsExt FIface Γ (.prod (.opt (B 32)) (simHaltedT ℓ Pt)) :=
  let Γ1 := haltedSendInpT ℓ Pt :: Γ
  let Γ2 := simMirT ℓ Pt :: Γ1
  let Γ3 := (FIface).smp.sTy (UniformSamplerTag.base .bv512) :: Γ2
  let Γ4 := Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt) :: Γ3
  let Γ5 := Ty.opt ((FIface).smp.sTy (UniformSamplerTag.base .bv256)) :: Γ4
  let Γ6 := U32 :: Γ5
  let Γ7 := Ty.opt (.prod (B 32) (lpubT (ℓ := ℓ) (Pt := Pt))) :: Γ6
  let Γ8 := Ty.prod (B 32) (lpubT (ℓ := ℓ) (Pt := Pt)) :: Γ7
  let Γ9 := Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: Γ8
  let Γ10 := fig8CtT (ℓ := ℓ) (Pt := Pt) :: Γ9
  .bind (.ret (.pair stE (.pair qBE (.pair m0E (.pair chalE rE)))))
    (let st0 : Expr SOpsExt Γ1 (simHaltedT ℓ Pt) := .fst .v0
     let s0 : Expr SOpsExt Γ1 (simFullT ℓ Pt) := .fst st0
     let b0 := scBase s0
     let mir0 := ssMir b0
     let q0 : Expr SOpsExt Γ1 .bool := .fst (.snd .v0)
     let r0 : Expr SOpsExt Γ1 (.opt BV512) := .snd (.snd (.snd (.snd .v0)))
     .ite (orE (orE (ssStopped b0) (mWin mir0)) (.not (mNoBobEpoch0E mir0 q0)))
       (.ret (.pair .none st0))
       (.caseOpt (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mEpMgmtE
           qep mir0 q0 (isSomeE r0))
         (.ret (.pair .none st0))
         (.ite (.and (isSomeE (.fst (.snd (.snd (.snd .v1)))))
             (.not (mSafeChE .v0 (.fst (.snd .v1)))))
           (.ret (.pair .none (.fst .v1)))
           (.bind
             (.caseOpt (.snd (.snd (.snd (.snd .v1))))
               (Comp.sample (I := FIface) (UniformSamplerTag.base .bv512) .unit)
               (.ret .v0))
             (.bind
               (liftStaticC (stepKemFailSendFig8C (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                 (encT := encT) (decT := decT) (lam := lam)
                 q (.snd (.fst .v2)) (.fst (.snd .v2)) .v0))
               (.ite (isSomeE (trE_cand (.fst .v0)))
                 (.ret (.pair .none (.pair (.fst (.fst .v3)) (.snd .v0))))
                 (.bind
                   (.caseOpt (.snd (.snd (.snd (.snd .v3))))
                     (.ret .none)
                     (.bind (Comp.sample (I := FIface) (UniformSamplerTag.base .bv256) .unit)
                       (.ret (.some .v0))))
                   (let v4 : Expr SOpsExt Γ5 (haltedSendInpT ℓ Pt) :=
                      .var (.succ (.succ (.succ (.succ .zero))))
                    .bind (.ret
                        (let b4 := scBase (.fst (.fst v4))
                         let mir4 := ssMir b4
                         let q4 : Expr SOpsExt Γ5 .bool := .fst (.snd v4)
                         Expr.ite (.not (.eqN (pGet (mEpoch .v3) q4) (pGet (mEpoch mir4) q4)))
                           (sOpPureExt .u32OfNat (.sub (pGet (mIdx mir4) q4) (.nat 1)))
                           (pGet (ssPn b4) q4)))
                      (.bind
                        (liftStaticC (mkPubAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                          (encT := encT) (decT := decT) (lam := lam)
                          FIface defaultIdKey defaultIdKey
                          (scBase (.fst (.fst
                            (.var (.succ (.succ (.succ (.succ (.succ .zero))))) :
                              Expr SOps Γ6 (haltedSendInpT ℓ Pt)))))
                          (.fst (.snd
                            (.var (.succ (.succ (.succ (.succ (.succ .zero))))) :
                              Expr SOps Γ6 (haltedSendInpT ℓ Pt))))
                          .v3 .v0))
                        (let v6 : Expr SOpsExt Γ7 (haltedSendInpT ℓ Pt) :=
                           .var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
                         .caseOpt .v0
                           (.ret (.pair .none (.pair (.fst (.fst v6)) (.snd .v3))))
                           (.bind
                             (liftStaticC (simSendQueryC (C := C) (K := K) (Dh := Dh)
                               (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
                               (.fst (.snd
                                 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) :
                                   Expr SOps Γ8 (haltedSendInpT ℓ Pt))))
                               (.snd .v0)
                               (.fst (.snd (.snd
                                 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) :
                                   Expr SOps Γ8 (haltedSendInpT ℓ Pt)))))
                               (.fst (.snd (.snd (.snd
                                 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) :
                                   Expr SOps Γ8 (haltedSendInpT ℓ Pt))))))
                               .v3))
                             (let v5_tr : Expr SOpsExt Γ9 (.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) :=
                                .var (.succ (.succ (.succ (.succ (.succ .zero)))))
                              let v8 : Expr SOpsExt Γ9 (haltedSendInpT ℓ Pt) :=
                                .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
                              .caseOpt .v0
                                (.ret (.pair .none (.pair (.fst (.fst v8)) (.snd v5_tr))))
                                (let v4_pn : Expr SOpsExt Γ10 U32 :=
                                   .var (.succ (.succ (.succ (.succ .zero))))
                                 let v8_s1 : Expr SOpsExt Γ10 (simMirT ℓ Pt) :=
                                   .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
                                 let v9 : Expr SOpsExt Γ10 (haltedSendInpT ℓ Pt) :=
                                   .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                                 .ret (.letE
                                   (scPostSendAtomicEExt C K Dh encPt encT decT lam
                                     (.fst (.fst v9)) v8_s1
                                     (.fst (.snd v9)) (.fst (.snd (.snd v9)))
                                     (isSomeE (.fst (.snd (.snd (.snd v9)))))
                                     (.fst .v2) v4_pn .v0)
                                   (.pair (.some (.fst .v0))
                                     (.pair (.snd .v0)
                                       (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))

@[expose] def simFig8HaltedStepSendCExt (qep q : ℕ) :
    Comp SOpsExt FIface [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt)) :=
  .caseOpt (unpackSendQE .v1)
    (.ret (.pair (.pair .none (.pair .none .none)) .v0))
    (.bind (simFig8HaltedSendHookCExt C K Dh encPt encT decT lam qep q
        .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))
      (.ret (.pair (.pair (.fst .v0) (.pair .none .none)) (.snd .v0))))

omit [SampleableType Pt] in
private theorem mkPubInpE_id_indep (idA idB : IdentityKey) {Γ : List (Ty ASig)}
    (sBaseE : Expr SOps Γ (simBaseT ℓ Pt)) (qBE : Expr SOps Γ .bool)
    (rqE : Expr SOps Γ BV512) (pnE : Expr SOps Γ U32) :
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.mkPubInpE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      defaultIdKey defaultIdKey sBaseE qBE rqE pnE =
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.mkPubInpE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      idA idB sBaseE qBE rqE pnE := rfl

omit [SampleableType Pt] in
private theorem mkPubAtomicC_id_indep {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    (idA idB : IdentityKey) {Γ : List (Ty ASig)}
    (sBaseE : Expr SOps Γ (simBaseT ℓ Pt)) (qBE : Expr SOps Γ .bool)
    (rqE : Expr SOps Γ BV512) (pnE : Expr SOps Γ U32) :
    mkPubAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) I' defaultIdKey defaultIdKey sBaseE qBE rqE pnE =
    mkPubAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) I' idA idB sBaseE qBE rqE pnE := by
  dsimp only [mkPubAtomicC]
  rw [mkPubInpE_id_indep]

omit [SampleableType Pt] in
private theorem addrCheckE_id_indep (idA idB : IdentityKey) {Γ : List (Ty ASig)}
    (qBE : Expr SOps Γ .bool) (addrs : Expr SOps Γ (.opt (B 32))) :
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.addrCheckE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      defaultIdKey defaultIdKey qBE addrs =
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.addrCheckE
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      idA idB qBE addrs := rfl

omit [SampleableType Pt] in
private theorem parseRecvAtomicC_id_indep {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr SOps Γ .bool) (pqE wE : Expr SOps Γ (B 32)) :
    parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) I' defaultIdKey defaultIdKey Bc qBE pqE wE =
    parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) I' idA idB Bc qBE pqE wE := by
  dsimp only [parseRecvAtomicC,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.parseRecvRawAtomicC]
  rw [addrCheckE_id_indep]

private theorem instDynComp_simFig8HaltedStepSendCExt (idA idB : IdentityKey) (qep q : ℕ) :
    instDynComp SL idA idB (simFig8HaltedStepSendCExt C K Dh encPt encT decT lam qep q) =
      simFig8HaltedStepSendC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB qep q := by
  dsimp only [simFig8HaltedStepSendCExt, simFig8HaltedStepSendC, simFig8HaltedSendHookCExt,
    simFig8HaltedSendHookC, unpackSendQE, orE, isSomeE, pGet, pSet, scBase, ssMir, ssPn, ssStopped,
    mWin, mNoBobEpoch0E, Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mEpMgmtE,
    mSafeChE, mEpoch, mIdx, trE_cand, sOpPureExt, instDynComp]
  rw [instDynComp_liftStaticC, instDynComp_liftStaticC, instDynComp_liftStaticC]
  rw (config := { transparency := .default }) [mkPubAtomicC_id_indep (idA := idA) (idB := idB)]
  dsimp only [instDynExpr]
  rw [instDynExpr_scPostSendAtomicEExt]
  rfl

@[expose] def corrSomeOutEExt (q : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr SOpsExt Γ (simFullT ℓ Pt)) (qE : Expr SOpsExt Γ .bool)
    (stE : Expr SOpsExt Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    Expr SOpsExt Γ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)) :=
  .letE (.pair sE (.pair qE stE))
    (.letE (liftStaticE (corrChainsUpdE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))))
      (let s1 : Expr SOpsExt _ (simFullT ℓ Pt) := .fst .v1
       let q1 : Expr SOpsExt _ .bool := .fst (.snd .v1)
       let st1 : Expr SOpsExt _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd .v1)
       let b1 := scBase s1
       let baseForGhost := ssMk (ssMir b1) (ssPq b1) (ssPn b1) (ssUnackA b1)
         .nil .v0 (ssAmb b1) (ssStopped b1)
       .letE (toGhostEExt C K Dh encPt encT decT lam (25000 * q) baseForGhost q1 st1)
         (let s2 : Expr SOpsExt _ (simFullT ℓ Pt) := .fst .v2
          let q2 : Expr SOpsExt _ .bool := .fst (.snd .v2)
          let st2 : Expr SOpsExt _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd .v2)
          let b2 := scBase s2
          let mir2 := ssMir b2
          let base' := ssMk (mAfterCorrFastE q mir2 q2) (ssPq b2) (ssPn b2) (ssUnackA b2)
            (ssHonest b2) .v1 (ssAmb b2) (ssStopped b2)
          let keptSt := keptOfStAtomicE st2
          let kept' := Expr.ite q2 (.pair (.fst (scKept s2)) keptSt)
            (.pair keptSt (.snd (scKept s2)))
          let epQ := Expr.ite q2 (.snd (mEpoch mir2)) (.fst (mEpoch mir2))
          let snapEntry := Expr.pair q2 (.pair epQ .v0)
          let sC' := scMk base' kept' (scSent s2) (.cons snapEntry (scSnaps s2))
          .pair (.pair .none (.pair .none (.some .v0))) sC')))

@[expose] def simFig8StepCorrCExt (q : ℕ) :
    Comp SOpsExt FIface [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)) :=
  let noop {Γ} (sVar : Var Γ (simFullT ℓ Pt)) :
      Comp SOpsExt FIface Γ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)) :=
    .ret (.pair corrNoneReplyE (.var sVar))
  let body {Γ} (sE : Expr SOpsExt Γ (simFullT ℓ Pt)) (qE : Expr SOpsExt Γ .bool) :
      Comp SOpsExt FIface Γ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)) :=
    .bind (.ret (.pair sE qE))
      (.ite (liftStaticE (corrBlockedE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) q (.fst (.var .zero)) (.snd (.var .zero))))
        (.ret (.pair corrNoneReplyE (.fst (.var .zero))))
        (.bind (.query (I := FIface) SMTag.cr (.snd (.var .zero)))
          (.caseOpt (.var .zero)
            (.ret (.pair corrNoneReplyE (.fst (.var (.succ .zero)))))
            (.ret (corrSomeOutEExt C K Dh encPt encT decT lam q
              (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero))))
              (.var .zero))))))
  .caseSum (.var (.succ .zero))
    (noop (.succ .zero))
    (.caseSum (.var .zero)
      (noop (.succ (.succ .zero)))
      (.caseSum (.var .zero)
        (noop (.succ (.succ (.succ .zero))))
        (.caseSum (.var .zero)
          (noop (.succ (.succ (.succ (.succ .zero)))))
          (body (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)))))

private theorem instDynComp_simFig8StepCorrCExt (idA idB : IdentityKey) (q : ℕ) :
    instDynComp SL idA idB (simFig8StepCorrCExt C K Dh encPt encT decT lam q) =
      simFig8StepCorrC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB q := by
  dsimp only [simFig8StepCorrCExt, simFig8StepCorrC, simFig8StepCorrBody, corrSomeOutEExt,
    corrSomeOutE, corrNoneReplyE, scBase, scKept, scSent, scSnaps, scMk, ssMir, ssPq, ssPn,
    ssUnackA, ssHonest, ssAmb, ssStopped, ssMk, mEpoch, mAfterCorrFastE, keptOfStAtomicE,
    instDynComp, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_toGhostEExt]
  rfl

@[expose] def evalCKSAtomicCExt (L B_cap T Kc : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr SOpsExt Γ (evalCKInpT ℓ Pt)) :
    Comp SOpsExt FIface Γ (.opt (.opt (kDecOutT ℓ Pt))) :=
  .bind (.ret inpE)
    (let sC0 : Expr SOpsExt _ (simFullT ℓ Pt) := .fst .v0
     let q0 : Expr SOpsExt _ .bool := .fst (.snd .v0)
     let w0 : Expr SOpsExt _ (B 32) := .fst (.snd (.snd .v0))
     let c0 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd (.snd .v0)))
     let c'0 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd (.snd (.snd .v0)))
     let predE : Expr SOpsExt _ (.opt (.opt (kDecOutT ℓ Pt))) :=
       orElseOptE
         (keptEvalAtomicEExt C K Dh encPt encT decT lam T B_cap (pGet (scKept sC0) q0) c'0)
         (sentEvalAtomicEExt C K Dh encPt encT decT lam L B_cap (scSent sC0) c0 c'0)
     .caseOpt predE
       (knownSeedDecryptAtomicFastCExt C K Dh encPt encT decT lam L Kc B_cap FIface
         (scSnaps sC0) q0 (.fst (.fst c0)) w0 c'0)
       (.ret (.some .v0)))

@[expose] def scUpdateKeptRecvExt (T : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr SOpsExt Γ (simFullT ℓ Pt))
    (qBE : Expr SOpsExt Γ .bool)
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr SOpsExt Γ (.prod (keptT ℓ Pt) (keptT ℓ Pt)) :=
  pSet (scKept sCE) qBE (keptRecvAtomicEExt C K Dh encPt encT decT lam T (pGet (scKept sCE) qBE) cE)

@[expose] def semResyncAtomicCExt (L qep T : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr SOpsExt Γ (resyncInpT ℓ Pt)) :
    Comp SOpsExt FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (.caseOpt (rsyR .v0)
      (.ret (.pair (.some (.inl .unit)) (rsySC .v0)))
      (.bind (.query SMTag.dl (.pair (rsyQ .v1) (rsyC .v1)))
        (.caseOpt .v0
          (.ret (.pair (.some (.inl .unit)) (rsySC .v2)))
          (.caseSum .v0
            (.ret (.pair (.some (.inl .unit)) (rsySC .v4)))
            (.bind
              (liftStaticC (onAcceptPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam) L qep
                (.pair (scBase (rsySC .v4))
                  (.pair (rsyQ .v4)
                    (.pair (rsyW .v4)
                      (.pair (.bool true)
                        (.pair (.fst .v3)
                          (.pair (.fst (.snd .v3))
                            (.pair (.snd (.snd (.snd .v3)))
                              (.pair (rsyCi? .v4)
                                (.pair (rsyPk .v4) (rsyPq' .v4))))))))))))
              (.ret
                (.pair (.fst .v0)
                  (scMk (.snd .v0)
                    (scUpdateKeptRecvExt C K Dh encPt encT decT lam T
                      (rsySC .v5) (rsyQ .v5) (rsyC .v5))
                    (scSent (rsySC .v5))
                    (scSnaps (rsySC .v5))))))))))

@[expose] def semFwdAnswerAtomicCExt (L qep T : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr SOpsExt Γ (fwdAnsInpT ℓ Pt)) :
    Comp SOpsExt FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (.bind
      (Comp.ite
        (liftStaticE (inTransitHonestE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) L (fwaSC .v0) (fwaQ .v0) (fwaC' .v0)))
        (Comp.query (I := FIface) SMTag.dl (.pair (fwaQ .v0) (fwaC' .v0)))
        (Comp.query (I := FIface) SMTag.ij (.pair (fwaQ .v0) (fwaC' .v0))))
      (.bind
        (liftStaticC (onAnswerPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) L qep
          (.pair (scBase (fwaSC .v1))
            (.pair (fwaQ .v1)
              (.pair (fwaW .v1)
                (.pair (fwaIsDel .v1)
                  (.pair (fwaCi? .v1)
                    (.pair (fwaPk .v1)
                      (.pair (fwaPq' .v1) .v0)))))))))
        (.ret
          (let sC2 := fwaSC .v2
           let keptNew :=
             .ite (isResAcceptedE .v1)
               (scUpdateKeptRecvExt C K Dh encPt encT decT lam T sC2 (fwaQ .v2) (fwaC' .v2))
               (scKept sC2)
           .pair (.fst .v0)
             (scMk (.snd .v0) keptNew (scSent sC2) (scSnaps sC2))))))

@[expose] def semFwdHookAtomicCExt (L qep B_cap T Kc : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr SOpsExt Γ (fwdHookInpT ℓ Pt)) :
    Comp SOpsExt FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (.caseOpt (fwhHonest .v0)
      (semFwdAnswerAtomicCExt C K Dh encPt encT decT lam L qep T (fwhToAnsInp .v0))
      (.ite
        (.and (.not (liftStaticE (eqFig8CAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) .v0 (fwhC' .v1))))
          (.and (fwhIsDel .v1) (.not (mSafeInjE (ssMir (scBase (fwhSC .v1)))))))
        (.bind
          (evalCKSAtomicCExt C K Dh encPt encT decT lam L B_cap T Kc
            (.pair (fwhSC .v1)
              (.pair (fwhQ .v1)
                (.pair (fwhW .v1) (.pair .v0 (fwhC' .v1))))))
          (.caseOpt .v0
            (.ret (.pair (.some (.inl .unit)) (fwhSC .v2)))
            (semResyncAtomicCExt C K Dh encPt encT decT lam L qep T
              (.pair (fwhSC .v3)
                (.pair (fwhQ .v3)
                  (.pair (fwhW .v3)
                    (.pair (fwhCi? .v3)
                      (.pair (fwhPk .v3)
                        (.pair (fwhPq' .v3)
                          (.pair .v2 .v0))))))))))
        (semFwdAnswerAtomicCExt C K Dh encPt encT decT lam L qep T (fwhToAnsInp .v1))))

private theorem instDynComp_semFwdHookAtomicCExt (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    {Γ : List (Ty ASig)} (inpE : Expr SOpsExt Γ (fwdHookInpT ℓ Pt)) :
    instDynComp SL idA idB
      (semFwdHookAtomicCExt C K Dh encPt encT decT lam L qep B_cap T Kc inpE) =
      semFwdHookAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB L qep B_cap T Kc (instDynExpr SL idA idB inpE) := by
  dsimp only [semFwdHookAtomicCExt, semFwdHookAtomicC, semFwdAnswerAtomicCExt, semFwdAnswerAtomicC,
    semResyncAtomicCExt, semResyncAtomicC, evalCKSAtomicCExt, evalCKSAtomicC, scUpdateKeptRecvExt,
    scUpdateKeptRecv, orElseOptE, isResAcceptedE, mSafeInjE, fwhHonest, fwhToAnsInp, fwhC',
    fwhIsDel, fwhSC, fwhQ, fwhW, fwhCi?, fwhPk, fwhPq', fwaSC, fwaQ, fwaW, fwaIsDel, fwaCi?,
    fwaPk, fwaPq', fwaC', rsySC, rsyQ, rsyW, rsyCi?, rsyPk, rsyPq', rsyC, rsyR, pGet, pSet,
    scBase, scKept, scSent, scSnaps, scMk, ssMir, instDynComp]
  rw [instDynComp_liftStaticC, instDynComp_liftStaticC, instDynComp_liftStaticC,
    instDynComp_knownSeedDecryptAtomicFastCExt]
  dsimp only [instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_liftStaticE,
    instDynExpr_keptRecvAtomicEExt, instDynExpr_keptRecvAtomicEExt, instDynExpr_keptRecvAtomicEExt,
    instDynExpr_keptEvalAtomicEExt, instDynExpr_sentEvalAtomicEExt]
  rfl

@[expose] def recvSameBranchAtomicCExt (L qep B_cap T Kc : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr SOpsExt Γ (recvSameInpT ℓ Pt)) :
    Comp SOpsExt FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (let gE := getChainDE (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)) (rsmCi .v0)
     let p0 := rsmParsed .v0
     .ite (ghostRejectsE gE (poI p0))
       (.ret (.pair (.some (.inl .unit)) (rsmSC .v0)))
       (semFwdHookAtomicCExt C K Dh encPt encT decT lam L qep B_cap T Kc
         (.pair (rsmSC .v0)
           (.pair (rsmQ .v0)
             (.pair (rsmW .v0)
               (.pair (rsmIsDel .v0)
                 (.pair (.some (rsmCi .v0))
                   (.pair (poPk p0)
                     (.pair (poPq' p0)
                       (.pair (rsmHonest .v0)
                         (liftStaticE (mkCE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                           (encT := encT) (decT := decT) (lam := lam)
                           (rsmHonest .v0) (.fst (.snd (getChainDE
                             (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)) (rsmCi .v0))))
                           (poT? (rsmParsed .v0)) (poLct (rsmParsed .v0))))))))))))))

@[expose] def recvNewOfFwdCExt
    (fwdHookC : Comp SOpsExt FIface [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    Comp SOpsExt FIface [recvNewInpT ℓ Pt] (recvOutT ℓ Pt) :=
  let inp0 : Expr SOpsExt [recvNewInpT ℓ Pt] (recvNewInpT ℓ Pt) := .v0
  let sC0 := Expr.fst inp0
  let qB0 := Expr.fst (.snd inp0)
  let earlyRej0 :=
    liftStaticE
      (let i0 : Expr SOps [recvNewInpT ℓ Pt] (recvNewInpT ℓ Pt) := .v0
       let p0 := Expr.fst (.snd (.snd (.snd (.snd i0))))
       let hc0 := Expr.snd (.snd (.snd (.snd (.snd i0))))
       orE
         (.and (recvNewEvictedE hc0 (.add (pGet (mEpoch (ssMir (scBase (.fst i0)))) (.fst (.snd i0))) (.nat 1)))
           (recvNewSaltEqE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
             (encT := encT) (decT := decT) (lam := lam) hc0 (.snd (.snd (.snd (.snd p0))))))
         (isZeroPtOptAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
           (encT := encT) (decT := decT) (lam := lam) (.fst (.snd (.snd (.snd p0))))))
  .ite earlyRej0
    (.ret (rejOutE sC0))
    (.bind (.ret (recvNewSCAmbE sC0 qB0))
      (let sCAmb1 : Expr SOpsExt [simFullT ℓ Pt, recvNewInpT ℓ Pt] (simFullT ℓ Pt) := .v0
       let inp1 : Expr SOpsExt [simFullT ℓ Pt, recvNewInpT ℓ Pt] (recvNewInpT ℓ Pt) := .v1
       let parsed1 := Expr.fst (.snd (.snd (.snd (.snd inp1))))
       .ite (recvNewRangeBadE (.fst inp1) (.fst (.snd inp1)) (.fst (.snd parsed1)))
         (.ret (rejOutE sCAmb1))
         (.caseOpt (.fst (.snd (.snd (.snd parsed1))))
           (.ret (rejOutE sCAmb1))
           (let t0_2 : Expr SOpsExt [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] PtT := .v0
            let sCAmb2 : Expr SOpsExt [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] (simFullT ℓ Pt) := .v1
            let inp2 : Expr SOpsExt [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] (recvNewInpT ℓ Pt) := .v2
            let sC2 := Expr.fst inp2
            let qB2 := Expr.fst (.snd inp2)
            let w2 := Expr.fst (.snd (.snd inp2))
            let isDel2 := Expr.fst (.snd (.snd (.snd inp2)))
            let parsed2 := Expr.fst (.snd (.snd (.snd (.snd inp2))))
            let honestC2 := Expr.snd (.snd (.snd (.snd (.snd inp2))))
            let pq'2 := Expr.fst parsed2
            let pk2 := Expr.fst (.snd (.snd parsed2))
            let lct2 := Expr.snd (.snd (.snd (.snd parsed2)))
            let ep1_2 := Expr.add (pGet (mEpoch (ssMir (scBase sC2))) qB2) (.nat 1)
            let evicted2 := recvNewEvictedE honestC2 ep1_2
            let evictProbeRej2 :=
              Expr.and evicted2 (.and isDel2 (.not (mSafeInjE (ssMir (scBase sCAmb2)))))
            let honestArg2 : Expr SOpsExt _ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) :=
              .ite evicted2 .none honestC2
            let c'Arg2 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
              .ite evicted2
                (.pair (.pair ep1_2 (.some t0_2)) lct2)
                (liftStaticE (mkCAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                  (encT := encT) (decT := decT) (lam := lam)
                  (.snd (.snd (.snd (.snd (.snd .v2)))))
                  (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1))
                  (.some .v0)
                  (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2)))))))))))
            let fwdInp2 : Expr SOpsExt _ (fwdHookInpT ℓ Pt) :=
              .pair sCAmb2 (.pair qB2 (.pair w2 (.pair isDel2 (.pair .none
                (.pair pk2 (.pair pq'2 (.pair honestArg2 c'Arg2)))))))
            .ite evictProbeRej2
              (.ret (rejOutE sCAmb2))
              (callSub1C fwdHookC fwdInp2)))))

@[expose] def recvHookOfBranchesCExt (Lq : ℕ)
    (sameBranchC : Comp SOpsExt FIface [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp SOpsExt FIface [recvNewInpT ℓ Pt] (recvOutT ℓ Pt)) :
    Comp SOpsExt FIface [recvHookInpT ℓ Pt] (recvOutT ℓ Pt) :=
  let inp0 : Expr SOpsExt [recvHookInpT ℓ Pt] (recvHookInpT ℓ Pt) := .v0
  let sC0 := Expr.fst inp0
  .ite
    (liftStaticE (recvRefuseE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) Lq (.fst .v0) (.fst (.snd .v0))
      (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))))
    (.ret (noneOutE sC0))
    (.bind
      (liftStaticC (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        FIface defaultIdKey defaultIdKey (2 ^ 32)
        (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0)))
        (.fst (.snd (.snd .v0)))))
      (.caseOpt .v0
        (.ret (rejOutE (.fst .v1)))
        (.bind
          (.ret (liftStaticE (honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) Lq
            (.fst .v2) (.fst (.snd .v2)) (.fst (.snd (.snd .v2))))))
          (let honest2 : Expr SOpsExt _ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .v0
           let parsed2 : Expr SOpsExt _ (parseOutT ℓ Pt) := .v1
           let inp2 : Expr SOpsExt _ (recvHookInpT ℓ Pt) := .v3
           let sC2 := Expr.fst inp2
           let qB2 := Expr.fst (.snd inp2)
           let w2 := Expr.fst (.snd (.snd inp2))
           let isDel2 := Expr.snd (.snd (.snd inp2))
           .caseOpt
             (liftStaticE (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
               (encT := encT) (decT := decT) (lam := lam)
               (pGet (ssChains (scBase (.fst .v3))) (.fst (.snd .v3)))
               (.fst (.snd (.snd .v1)))))
             (callSub1C newBranchC
               (.pair sC2 (.pair qB2 (.pair w2 (.pair isDel2 (.pair parsed2 honest2))))))
             (let ci3 : Expr SOpsExt _ .nat := .v0
              let honest3 : Expr SOpsExt _ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .v1
              let parsed3 : Expr SOpsExt _ (parseOutT ℓ Pt) := .v2
              let inp3 : Expr SOpsExt _ (recvHookInpT ℓ Pt) := .v4
              callSub1C sameBranchC
                (.pair (.fst inp3) (.pair (.fst (.snd inp3))
                  (.pair (.fst (.snd (.snd inp3))) (.pair (.snd (.snd (.snd inp3)))
                    (.pair parsed3 (.pair honest3 ci3)))))))))))

@[expose] def simFig8HaltedRawStepCExt (qep q : ℕ) :
    Comp SOpsExt FIface [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simHaltedT ℓ Pt)) :=
  let cSend := simFig8HaltedStepSendCExt C K Dh encPt encT decT lam qep q
  let corrC := simFig8StepCorrCExt C K Dh encPt encT decT lam q
  let fwdC := semFwdHookAtomicCExt C K Dh encPt encT decT lam
    q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0
  let sameC := recvSameBranchAtomicCExt C K Dh encPt encT decT lam
    q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0
  let newC := recvNewOfFwdCExt C K Dh encPt encT decT lam fwdC
  let cRecv := recvHookOfBranchesCExt C K Dh encPt encT decT lam q sameC newC
  .caseOpt (extractHaltedRecvOptE (ℓ := ℓ) (Pt := Pt))
    (.ite (isHaltedSendOrChallE (ℓ := ℓ) (Pt := Pt))
      cSend
      (.bind (callSub2C corrC (.fst .v0) .v1)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))))
    (.bind
      (.ret
        (.ite (.snd (.snd .v0))
          (liftStaticE (findRevHonestIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            q (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0))))
          .none))
      (.bind (callSub1C cRecv (.pair (.fst .v2) .v1))
        (.ret
          (.pair
            (.pair .none (.pair (.fst .v0) .none))
            (.pair (.snd .v0)
              (liftStaticE (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam)
                q (.fst .v2) .v1 (.fst .v0) (.snd .v3))))))))

private theorem instDynComp_recvSameBranchAtomicCExt (idA idB : IdentityKey)
    (L qep B_cap T Kc : ℕ) {Γ : List (Ty ASig)} (inpE : Expr SOpsExt Γ (recvSameInpT ℓ Pt)) :
    instDynComp SL idA idB
      (recvSameBranchAtomicCExt C K Dh encPt encT decT lam L qep B_cap T Kc inpE) =
      recvSameBranchAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB L qep B_cap T Kc (instDynExpr SL idA idB inpE) := by
  dsimp only [recvSameBranchAtomicCExt, recvSameBranchAtomicC, ghostRejectsE, getChainDE, pGet,
    scBase, ssChains, rsmSC, rsmQ, rsmW, rsmIsDel, rsmParsed, rsmHonest, rsmCi, poPq', poI,
    poPk, poT?, poLct, instDynComp]
  rw [instDynComp_semFwdHookAtomicCExt]
  dsimp only [instDynExpr]
  rw [instDynExpr_liftStaticE]
  rfl

private theorem instDynComp_recvNewOfFwdCExt (idA idB : IdentityKey)
    (fwdHookC : Comp SOpsExt FIface [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    instDynComp SL idA idB (recvNewOfFwdCExt C K Dh encPt encT decT lam fwdHookC) =
      recvNewOfFwdC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (instDynComp SL idA idB fwdHookC) := by
  dsimp only [recvNewOfFwdCExt, recvNewOfFwdC, callSub1C, wkTop1Comp, rejOutE, recvNewSCAmbE,
    recvNewRangeBadE, recvNewEvictedE, mSafeInjE, pGet, scBase, ssMir, mEpoch, instDynComp]
  rw [instDynComp_renameM]
  dsimp only [instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE]
  rfl

private theorem instDynComp_recvHookOfBranchesCExt (idA idB : IdentityKey) (Lq : ℕ)
    (sameBranchC : Comp SOpsExt FIface [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp SOpsExt FIface [recvNewInpT ℓ Pt] (recvOutT ℓ Pt)) :
    instDynComp SL idA idB
      (recvHookOfBranchesCExt C K Dh encPt encT decT lam Lq sameBranchC newBranchC) =
      recvHookOfBranchesC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB Lq
        (instDynComp SL idA idB sameBranchC) (instDynComp SL idA idB newBranchC) := by
  dsimp only [recvHookOfBranchesCExt, recvHookOfBranchesC, callSub1C, wkTop1Comp, noneOutE,
    rejOutE, instDynComp]
  rw [instDynComp_liftStaticC, parseRecvAtomicC_id_indep (idA := idA) (idB := idB),
    instDynComp_renameM, instDynComp_renameM]
  dsimp only [instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_liftStaticE]
  rfl

private theorem instDynComp_simFig8HaltedRawStepCExt (idA idB : IdentityKey) (qep q : ℕ) :
    instDynComp SL idA idB (simFig8HaltedRawStepCExt C K Dh encPt encT decT lam qep q) =
      simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q := by
  dsimp only [simFig8HaltedRawStepCExt, simFig8HaltedRawStepC, simHaltedStepDispatchC,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew.simFig8RecvNewSpec_of_fwd,
    callSub1C, callSub2C, wkTop1Comp, Comp.wkTop2, extractHaltedRecvOptE, isHaltedSendOrChallE,
    instDynComp]
  rw [instDynComp_simFig8HaltedStepSendCExt, instDynComp_renameM, instDynComp_simFig8StepCorrCExt,
    instDynComp_renameM, instDynComp_recvHookOfBranchesCExt, instDynComp_recvSameBranchAtomicCExt,
    instDynComp_recvNewOfFwdCExt, instDynComp_semFwdHookAtomicCExt]
  dsimp only [instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE]
  rfl

/-- **`dynSimFig8Ext`**: `DynIdOp`-extended tracker-halted `simFig8` reduction. -/
@[expose] def dynSimFig8Ext (qep q : ℕ) :
    CostedReduction SOpsExt FIface
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool :=
  if ℓ < 10 ^ 6 then
    { σ := simHaltedT ℓ Pt
      init := liftStaticC (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)
      handle := simFig8HaltedRawStepCExt C K Dh encPt encT decT lam (min qep (q + 4)) q
      finish := liftStaticC (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) }
  else
    liftStaticRed (dummyBoolSessionRed FIface .unit)

/-- **`dynSimFig8`**: `(idA, idB)`-independent `simFig8` reduction over `atomicSessionOps` with
input `dynInTy .unit = .prod (IdsT ℓ Pt) .unit`. -/
@[expose] def dynSimFig8 (qep q : ℕ) :
    CostedReduction SOps FIface
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
  elimDynRed SL (dynSimFig8Ext C K Dh encPt encT decT lam qep q)

theorem dynSimFig8_inst (idA idB : IdentityKey) (qep q : ℕ) :
    instDynRed SL idA idB (dynSimFig8Ext (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8 := by
  rw [v1SessionRedsHaltedClamped_simFig8_eq]
  dsimp only [dynSimFig8Ext, simFig8RedProgHalted,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHaltedReal]
  split_ifs
  · dsimp only [instDynRed]
    rw [instDynComp_liftStaticC, instDynComp_simFig8HaltedRawStepCExt, instDynComp_liftStaticC]
  · simp only [liftStaticRed, dummyBoolSessionRed, instDynRed, instDynComp_liftStaticC]

theorem dynSimFig8_eval (idA idB : IdentityKey) (qep q : ℕ)
    (adv : Unit → OracleComp
      (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool) :
    (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q).eval
        adv ((idA, idB), ()) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simFig8.eval adv () := by
  rw [dynSimFig8, elimDynRed_eval, dynSimFig8_inst]


theorem liftRed_dynSimFig8_totalQueries_eq (idA idB : IdentityKey) (qep q : ℕ)
    {ι' : Type} {T' : OracleSpec ι'} (Emb : TEmbed _ T')
    (tbl : OpQTbl SOps T') (stbl : SampQTbl FIface T')
    (hPure : ∀ p : AtomicPureOp,
      qFree tbl ((SL).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (wQ : _ → ℕ) (wsQ : _ → ℕ) (qAdv : ℕ) :
    (liftRed FIface Emb tbl stbl
      (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)).totalQueries
        wQ wsQ qAdv =
    (liftRed FIface Emb tbl stbl
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simFig8).totalQueries wQ wsQ qAdv := by
  rw [← dynSimFig8_inst (idA := idA) (idB := idB)]
  exact liftRed_elimDynRed_totalQueries_eq SL FIface Emb tbl stbl hPure idA idB wQ wsQ
    (dynSimFig8Ext C K Dh encPt encT decT lam qep q) qAdv

omit [SampleableType Pt] in
private theorem sessOkOpB_mkPure_dynIds :
    ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps (fun o => sessOkOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o = true)
        ((SL).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩

theorem dynSimFig8_redOps (qep q : ℕ) :
    RedOps (fun o => sessOkOpB o = true)
      (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) := by
  refine redOps_elimDynRed_of_inst SL
    (sessOkOpB_mkPure_dynIds C K Dh encPt encT decT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynSimFig8_inst]
  exact v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q


/-! ### 13/13: `dynSimDeliverForge` (Tracker-Halted `DeliverForge` Outer Simulator) -/

@[expose] def dfPostSendStateEExt {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfSendCorrStateT ℓ Pt))
    (s1E : Expr SOpsExt Γ (simMirT ℓ Pt))
    (qE : Expr SOpsExt Γ .bool)
    (m0E : Expr SOpsExt Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (isChallE : Expr SOpsExt Γ .bool)
    (pq'E : Expr SOpsExt Γ (B (ℓ := ℓ) (Pt := Pt) 32))
    (pnE : Expr SOpsExt Γ (U32 (ℓ := ℓ) (Pt := Pt)))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr SOpsExt Γ
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
        (dfSendCorrStateT ℓ Pt)) :=
  let argT := dfPostSendArgT ℓ Pt
  let Γ1 := argT :: Γ
  let Γ2 := B (ℓ := ℓ) (Pt := Pt) 32 :: Γ1
  let w0 : Expr SOpsExt Γ2 (B (ℓ := ℓ) (Pt := Pt) 32) := .v0
  let st1 : Expr SOpsExt Γ2 argT := .v1
  let sC1 : Expr SOpsExt Γ2 (simFullT ℓ Pt) := .fst (.fst st1)
  let ex1 : Expr SOpsExt Γ2 (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .snd (.fst st1)
  let base1 : Expr SOpsExt Γ2 (simBaseT ℓ Pt) := scBase sC1
  let s1' : Expr SOpsExt Γ2 (simMirT ℓ Pt) := .fst (.snd st1)
  let q1 : Expr SOpsExt Γ2 .bool := .fst (.snd (.snd st1))
  let m1 : Expr SOpsExt Γ2 (PlainT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd (.snd st1)))
  let isCh1 : Expr SOpsExt Γ2 .bool := .fst (.snd (.snd (.snd (.snd st1))))
  let pq'1 : Expr SOpsExt Γ2 (B (ℓ := ℓ) (Pt := Pt) 32) :=
    .fst (.snd (.snd (.snd (.snd (.snd st1)))))
  let pn1 : Expr SOpsExt Γ2 (U32 (ℓ := ℓ) (Pt := Pt)) :=
    .fst (.snd (.snd (.snd (.snd (.snd (.snd st1))))))
  let c1 : Expr SOpsExt Γ2 (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
    .snd (.snd (.snd (.snd (.snd (.snd (.snd st1))))))
  let posE := Expr.pair q1 (.pair (pGet (mEpoch s1') q1) (.add (pGet (mIdx s1') q1) (.nat 1)))
  let recE := Expr.pair posE (.pair m1 w0)
  let mir' := mRecordE s1' q1 recE isCh1
  let base' := ssMk mir'
    (pSet (ssPq base1) q1 pq'1) (pSet (ssPn base1) q1 pn1) (ssUnackA base1)
    (.cons (.pair w0 c1) (ssHonest base1)) (ssChains base1) (ssAmb base1) (ssStopped base1)
  let keptQ : Expr SOpsExt Γ2 (keptT ℓ Pt) := pGet (scKept sC1) q1
  let Γ3 := fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ2
  let stFig3 : Expr SOpsExt Γ3 (fig8StT (ℓ := ℓ) (Pt := Pt)) := .v0
  let arg3 : Expr SOpsExt Γ3 argT := .v2
  let Γ4 := fsSendStT (ℓ := ℓ) (Pt := Pt) :: Γ3
  let vs4 : Expr SOpsExt Γ4 (fsSendStT (ℓ := ℓ) (Pt := Pt)) := .v0
  let arg4 : Expr SOpsExt Γ4 argT := .var (.succ (.succ (.succ .zero)))
  let c4 : Expr SOpsExt Γ4 (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
    .snd (.snd (.snd (.snd (.snd (.snd (.snd arg4))))))
  let sent' : Expr SOpsExt Γ2 (.list (sentEntryT ℓ Pt)) :=
    .caseOpt (.fst keptQ)
      (scSent sC1)
      (.ite (sendsInE (f8Id stFig3) (.add (f8Tcur stFig3) (.nat 1)))
        (scSent (.fst (.fst arg3)))
        (.caseOpt (f8VS stFig3)
          (scSent (.fst (.fst arg3)))
          (.cons (.pair c4 vs4) (scSent (.fst (.fst arg4))))))
  let kept' := pSet (scKept sC1) q1 (keptSendAtomicEExt C K Dh encPt encT decT lam keptQ)
  let sC' := scMk base' kept' sent' (scSnaps sC1)
  .letE (.pair stE (.pair s1E (.pair qE (.pair m0E (.pair isChallE (.pair pq'E (.pair pnE cE)))))))
    (.letE (liftStaticE (toWireAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.v0 : Expr SOps Γ1 argT))))))))))
      (.pair (dfSmRSendSomeE w0) (.pair sC' (.cons c1 ex1))))

@[expose] def dfSendStepHaltedCExt (qep q : ℕ) {Γ : List (Ty ASig)}
    (stHaltedE : Expr SOpsExt Γ (dfHaltedT ℓ Pt))
    (qE : Expr SOpsExt Γ .bool)
    (m0E : Expr SOpsExt Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (chalE : Expr SOpsExt Γ (.opt (PlainT (ℓ := ℓ) (Pt := Pt))))
    (rE : Expr SOpsExt Γ (.opt (BV512 (ℓ := ℓ) (Pt := Pt)))) :
    Comp SOpsExt DFIface Γ
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfHaltedT ℓ Pt)) :=
  let inpT := dfSendHaltedInpT ℓ Pt
  let trPairT : Ty ASig := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)
  let pubPairT : Ty ASig := .prod (B (ℓ := ℓ) (Pt := Pt) 32) (lpubT (ℓ := ℓ) (Pt := Pt))
  let Γ0 := inpT :: Γ
  let inp0 : Expr SOpsExt Γ0 inpT := .v0
  let hst0 : Expr SOpsExt Γ0 (dfHaltedT ℓ Pt) := .fst inp0
  let dfSt0 : Expr SOpsExt Γ0 (dfFullT ℓ Pt) := .fst hst0
  let q0 : Expr SOpsExt Γ0 .bool := .fst (.snd inp0)
  let r0 : Expr SOpsExt Γ0 (.opt (BV512 (ℓ := ℓ) (Pt := Pt))) := .snd (.snd (.snd (.snd inp0)))
  let base0 := scBase (.fst dfSt0)
  let mir0 := ssMir base0
  let earlyGuard := dfOrE (ssStopped base0) (dfOrE (mWin mir0) (.not (mNoBobEpoch0E mir0 q0)))
  let Γ1 := simMirT ℓ Pt :: Γ0
  let s1 : Expr SOpsExt Γ1 (simMirT ℓ Pt) := .v0
  let inp1 : Expr SOpsExt Γ1 inpT := .v1
  let hst1 : Expr SOpsExt Γ1 (dfHaltedT ℓ Pt) := .fst inp1
  let q1 : Expr SOpsExt Γ1 .bool := .fst (.snd inp1)
  let chal1 : Expr SOpsExt Γ1 (.opt (PlainT (ℓ := ℓ) (Pt := Pt))) := .fst (.snd (.snd (.snd inp1)))
  let Γ2 := BV512 (ℓ := ℓ) (Pt := Pt) :: Γ1
  let Γ3 := trPairT :: Γ2
  let trPair3 : Expr SOpsExt Γ3 trPairT := .v0
  let inp3 : Expr SOpsExt Γ3 inpT := .v3
  let dfSt3 : Expr SOpsExt Γ3 (dfFullT ℓ Pt) := .fst (.fst inp3)
  let Γ4 := Ty.opt (BV256 (ℓ := ℓ) (Pt := Pt)) :: Γ3
  let pn4 : Expr SOpsExt Γ4 (U32 (ℓ := ℓ) (Pt := Pt)) :=
    liftStaticE
      (let s1_4 : Expr SOps Γ4 (simMirT ℓ Pt) := .v3
       let inp4 : Expr SOps Γ4 inpT := .var (.succ (.succ (.succ (.succ .zero))))
       let q4 : Expr SOps Γ4 .bool := .fst (.snd inp4)
       let base4 := scBase (.fst (.fst (.fst inp4)))
       let mir4 := ssMir base4
       .ite (dfNatNeE (pGet (mEpoch s1_4) q4) (pGet (mEpoch mir4) q4))
         (dfIdxPredU32E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
           (decT := decT) (lam := lam) (pGet (mIdx mir4) q4))
         (pGet (ssPn base4) q4))
  let Γ5 := U32 (ℓ := ℓ) (Pt := Pt) :: Γ4
  let Γ6 := Ty.opt pubPairT :: Γ5
  let optPub6 : Expr SOpsExt Γ6 (.opt pubPairT) := .v0
  let trPair6 : Expr SOpsExt Γ6 trPairT := .v3
  let inp6 : Expr SOpsExt Γ6 inpT := .var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  let Γ7 := pubPairT :: Γ6
  let pub7 : Expr SOpsExt Γ7 (lpubT (ℓ := ℓ) (Pt := Pt)) := .snd .v0
  let rc7 : Expr SOpsExt Γ7 (.opt (BV256 (ℓ := ℓ) (Pt := Pt))) := .v3
  let inp7 : Expr SOpsExt Γ7 inpT :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  let q7 : Expr SOpsExt Γ7 .bool := .fst (.snd inp7)
  let m0_7 : Expr SOpsExt Γ7 (PlainT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd inp7))
  let chal7 : Expr SOpsExt Γ7 (.opt (PlainT (ℓ := ℓ) (Pt := Pt))) := .fst (.snd (.snd (.snd inp7)))
  let Γ7c := PlainT (ℓ := ℓ) (Pt := Pt) :: Γ7
  let m1_7c : Expr SOpsExt Γ7c (PlainT (ℓ := ℓ) (Pt := Pt)) := .v0
  let pub7c : Expr SOpsExt Γ7c (lpubT (ℓ := ℓ) (Pt := Pt)) := .snd .v1
  let rc7c : Expr SOpsExt Γ7c (.opt (BV256 (ℓ := ℓ) (Pt := Pt))) :=
    .var (.succ (.succ (.succ (.succ .zero))))
  let inp7c : Expr SOpsExt Γ7c inpT :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  let q7c : Expr SOpsExt Γ7c .bool := .fst (.snd inp7c)
  let m0_7c : Expr SOpsExt Γ7c (PlainT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd inp7c))
  let Γ8 := Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: Γ7
  let res8 : Expr SOpsExt Γ8 (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .v0
  let trPair8 : Expr SOpsExt Γ8 trPairT :=
    .var (.succ (.succ (.succ (.succ (.succ .zero)))))
  let inp8 : Expr SOpsExt Γ8 inpT :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  let Γ9 := fig8CtT (ℓ := ℓ) (Pt := Pt) :: Γ8
  let c9 : Expr SOpsExt Γ9 (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .v0
  let pq'9 : Expr SOpsExt Γ9 (B (ℓ := ℓ) (Pt := Pt) 32) := .fst .v2
  let pn9 : Expr SOpsExt Γ9 (U32 (ℓ := ℓ) (Pt := Pt)) := .var (.succ (.succ (.succ (.succ .zero))))
  let s1_9 : Expr SOpsExt Γ9 (simMirT ℓ Pt) :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  let inp9 : Expr SOpsExt Γ9 inpT :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  let post9 := dfPostSendStateEExt C K Dh encPt encT decT lam (.fst (.fst inp9)) s1_9
    (.fst (.snd inp9)) (.fst (.snd (.snd inp9)))
    (dfIsSomeE (.fst (.snd (.snd (.snd inp9))))) pq'9 pn9 c9
  let trFull10 : Expr SOpsExt
      (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfFullT ℓ Pt) :: Γ9)
      (kemTrackT ℓ Pt) :=
    .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  .bind (.ret (.pair stHaltedE (.pair qE (.pair m0E (.pair chalE rE)))))
    (.ite earlyGuard
      (.ret (.pair dfSmRNoneE hst0))
      (.caseOpt (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mEpMgmtE
          qep mir0 q0 (dfIsSomeE r0))
        (.ret (.pair dfSmRNoneE hst0))
        (.ite (.and (dfIsSomeE chal1) (.not (mSafeChE s1 q1)))
          (.ret (.pair dfSmRNoneE hst1))
          (.bind (liftStaticC (dfDrawRqC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))
            (.bind (liftStaticC (stepKemFailSendPolyC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam) q (I := DFIface)
                (.snd (.fst .v2)) (.fst (.snd .v2)) .v0))
              (.ite (dfIsSomeE (trE_cand (.fst trPair3)))
                (.ret (.pair dfSmRNoneE (.pair dfSt3 (.snd trPair3))))
                (.bind (liftStaticC (dfDrawRcOptC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                    (encT := encT) (decT := decT) (lam := lam)
                    (.snd (.snd (.snd (.snd .v3))))))
                  (.bind (.ret pn4)
                    (.bind
                      (liftStaticC
                        (let inp5s : Expr SOps Γ5 inpT :=
                           .var (.succ (.succ (.succ (.succ (.succ .zero)))))
                         let q5s : Expr SOps Γ5 .bool := .fst (.snd inp5s)
                         let base5s := scBase (.fst (.fst (.fst inp5s)))
                         let addr5s := Expr.ite (.and (.not q5s) (ssUnackA base5s))
                           (optBytesLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                             (encT := encT) (decT := decT) (lam := lam)
                             (paramsV1 C K defaultIdKey defaultIdKey).addrAB) .none
                         Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC
                           (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                           (decT := decT) (lam := lam) DFIface
                           (.pair (pGet (ssPq base5s) q5s) (.pair .v3 (.pair .v0 addr5s)))))
                      (.caseOpt optPub6
                        (.ret (.pair dfSmRNoneE (.pair (.fst (.fst inp6)) (.snd trPair6))))
                        (.bind
                          (.caseOpt chal7
                            (.query (I := DFIface) (g := SMTagDF.tr)
                              (.pair q7 (.pair (.pair pub7 m0_7) rc7)))
                            (.query (I := DFIface) (g := SMTagDF.ch)
                              (.pair q7c
                                (.pair (.pair pub7c m0_7c) (.pair (.pair pub7c m1_7c) rc7c)))))
                          (.caseOpt res8
                            (.ret (.pair dfSmRNoneE (.pair (.fst (.fst inp8)) (.snd trPair8))))
                            (.ret (.letE post9
                              (.pair (.fst .v0) (.pair (.snd .v0) trFull10))))))))))))))))

private theorem instDynComp_dfSendStepHaltedCExt (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)}
    (stHaltedE : Expr SOpsExt Γ (dfHaltedT ℓ Pt))
    (qE : Expr SOpsExt Γ .bool)
    (m0E : Expr SOpsExt Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (chalE : Expr SOpsExt Γ (.opt (PlainT (ℓ := ℓ) (Pt := Pt))))
    (rE : Expr SOpsExt Γ (.opt (BV512 (ℓ := ℓ) (Pt := Pt)))) :
    instDynComp SL idA idB
      (dfSendStepHaltedCExt C K Dh encPt encT decT lam qep q stHaltedE qE m0E chalE rE) =
      dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB qep q
        (instDynExpr SL idA idB stHaltedE) (instDynExpr SL idA idB qE)
        (instDynExpr SL idA idB m0E) (instDynExpr SL idA idB chalE)
        (instDynExpr SL idA idB rE) := by
  dsimp only [dfSendStepHaltedCExt, dfSendStepHaltedC, dfPostSendStateEExt, dfPostSendStateE,
    dfOrE, dfIsSomeE, dfSmRNoneE, dfSmRSendSomeE, pGet, pSet, scBase, scKept, scSent, scSnaps,
    scMk, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, ssMk, mWin,
    mNoBobEpoch0E, Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mEpMgmtE, mSafeChE,
    mEpoch, mIdx, mRecordE, trE_cand, f8Id, f8Tcur, f8VS, sendsInE, instDynComp]
  rw [instDynComp_liftStaticC, instDynComp_liftStaticC, instDynComp_liftStaticC,
    instDynComp_liftStaticC]
  dsimp only [instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_keptSendAtomicEExt]
  rfl

@[expose] def dfCorrStepCExt (q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfSendCorrStateT ℓ Pt))
    (qE : Expr SOpsExt Γ .bool) :
    Comp SOpsExt DFIface Γ
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
        (dfSendCorrStateT ℓ Pt)) :=
  .bind (.ret (.pair stE qE))
    (let st0 : Expr SOpsExt _ (dfSendCorrStateT ℓ Pt) := .fst .v0
     let q0 : Expr SOpsExt _ .bool := .snd .v0
     let corrGuard :=
       liftStaticE
         (let mir0s := ssMir (scBase (.fst (.fst (.v0 : Expr SOps _ (.prod (dfSendCorrStateT ℓ Pt) .bool)))))
          let q0s := Expr.snd (.v0 : Expr SOps _ (.prod (dfSendCorrStateT ℓ Pt) .bool))
          dfOrE (ssStopped (scBase (.fst (.fst .v0))))
            (dfOrE (mWin mir0s)
              (dfOrE (.not (mCorrAllowedFastE q mir0s q0s))
                (dfOrE (mInWinE mir0s q0s)
                  (.not (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mNoSpkCorrE
                    mir0s q0s))))))
     .ite corrGuard
       (.ret (.pair dfSmRNoneE st0))
       (.bind (.query (I := DFIface) (g := SMTagDF.cr) q0)
         (.caseOpt .v0
           (.ret (.pair dfSmRNoneE (.fst .v1)))
           (.ret
             (.letE (.pair (.fst .v2) (.pair (.snd .v2) .v0))
               (let chainsE := liftStaticE
                  (let st0s : Expr SOps _ (dfSendCorrStateT ℓ Pt) := .fst .v0
                   let base0s := scBase (.fst st0s)
                   let q0s : Expr SOps _ .bool := .fst (.snd .v0)
                   let fig8st0s : Expr SOps _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd .v0)
                   Expr.ite (.and q0s (.lt (.snd (mEpoch (ssMir base0s))) (.nat 1)))
                     (.caseSum (f8Gamma fig8st0s)
                       (ssChains (scBase (.fst (.fst .v1))))
                       (.pair
                         (revealSpkChainsE
                           (.fst (ssChains (scBase (.fst (.fst .v1)))))
                           (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpPtEnc
                             (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                             (decT := decT) (lam := lam) .ptEncPk
                             (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpGrp
                               (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                               (decT := decT) (lam := lam) .ptDh
                               (.pair .v0
                                 (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpGrp
                                   (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                                   (decT := decT) (lam := lam) .ptBase .unit)))))
                         (.snd (ssChains (scBase (.fst (.fst .v1)))))))
                     (ssChains base0s))
                .letE chainsE
                  (let cs1 := Expr.v0
                   let st1 : Expr SOpsExt _ (dfSendCorrStateT ℓ Pt) := .fst .v1
                   let base1 := scBase (.fst st1)
                   let baseForGhost := ssMk (ssMir base1) (ssPq base1) (ssPn base1)
                     (ssUnackA base1) .nil cs1 (ssAmb base1) (ssStopped base1)
                   .letE (toGhostEExt C K Dh encPt encT decT lam (25000 * q)
                       baseForGhost (.fst (.snd .v1)) (.snd (.snd .v1)))
                     (let gh2 : Expr SOpsExt _ (GhostStT (ℓ := ℓ) (Pt := Pt)) := .v0
                      let cs2 := Expr.v1
                      let st2 : Expr SOpsExt _ (dfSendCorrStateT ℓ Pt) := .fst .v2
                      let sC2 : Expr SOpsExt _ (simFullT ℓ Pt) := .fst st2
                      let base2 := scBase sC2
                      let mir2 := ssMir base2
                      let q2 : Expr SOpsExt _ .bool := .fst (.snd .v2)
                      let base' := ssMk (mAfterCorrFastE q mir2 q2) (ssPq base2) (ssPn base2)
                        (ssUnackA base2) (ssHonest base2) cs2 (ssAmb base2) (ssStopped base2)
                      let kept' := pSet (scKept sC2) q2 (keptOfStAtomicE (.snd (.snd .v2)))
                      let snaps' := Expr.cons (.pair q2 (.pair (pGet (mEpoch mir2) q2) gh2))
                        (scSnaps sC2)
                      .pair (dfSmRCorrSomeE gh2)
                        (.pair (scMk base' kept' (scSent sC2) snaps') (.snd st2))))))))))

private theorem instDynComp_dfCorrStepCExt (idA idB : IdentityKey) (q : ℕ)
    {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr SOpsExt Γ .bool) :
    instDynComp SL idA idB (dfCorrStepCExt C K Dh encPt encT decT lam q stE qE) =
      dfCorrStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB q
        (instDynExpr SL idA idB stE) (instDynExpr SL idA idB qE) := by
  dsimp only [dfCorrStepCExt, dfCorrStepC, dfPostCorrStateE, dfSmRNoneE, dfSmRCorrSomeE, pGet,
    pSet, scBase, scKept, scSent, scSnaps, scMk, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssAmb,
    ssStopped, ssMk, mEpoch, mAfterCorrFastE, keptOfStAtomicE, instDynComp, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_toGhostEExt]
  rfl

@[expose] def fwdScAcceptUpdateEExt (T : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr SOpsExt Γ (simFullT ℓ Pt)) (base'E : Expr SOpsExt Γ (simBaseT ℓ Pt))
    (qBE : Expr SOpsExt Γ .bool) (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr SOpsExt Γ (simFullT ℓ Pt) :=
  .letE (.pair sCE (.pair base'E (.pair qBE cE)))
    (let sC0 : Expr SOpsExt _ (simFullT ℓ Pt) := .fst .v0
     let base0 : Expr SOpsExt _ (simBaseT ℓ Pt) := .fst (.snd .v0)
     let q0 : Expr SOpsExt _ .bool := .fst (.snd (.snd .v0))
     let c0 : Expr SOpsExt _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd (.snd .v0))
     scMk base0
       (pSet (scKept sC0) q0
         (keptRecvAtomicEExt C K Dh encPt encT decT lam T (pGet (scKept sC0) q0) c0))
       (scSent sC0) (scSnaps sC0))

@[expose] def fwdEvalCKSCExt (Lq T Kc B_cap : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr SOpsExt Γ (simFullT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (cE c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Comp SOpsExt DFIface Γ (.opt (.opt (kDecOutT ℓ Pt))) :=
  .bind (.ret (.pair sCE (.pair qBE (.pair wE (.pair cE c'E)))))
    (let sC0 := Expr.fst .v0
     let q0 := Expr.fst (.snd .v0)
     let w0 := Expr.fst (.snd (.snd .v0))
     let c0 := Expr.fst (.snd (.snd (.snd .v0)))
     let c'0 := Expr.snd (.snd (.snd (.snd .v0)))
     let predE :=
       .letE (.pair
           (keptEvalAtomicEExt C K Dh encPt encT decT lam T B_cap (pGet (scKept sC0) q0) c'0)
           (sentEvalAtomicEExt C K Dh encPt encT decT lam Lq B_cap (scSent sC0) c0 c'0))
         (.caseOpt (.fst .v0) (.snd .v0) (.some .v0))
     .caseOpt predE
       (knownSeedDecryptAtomicFastCExt C K Dh encPt encT decT lam Lq Kc B_cap DFIface
         (scSnaps sC0) q0 (.fst (.fst c0)) w0 c'0)
       (.ret (.some .v0)))

@[expose] def fwdResyncCExt (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (ci?E : Expr SOpsExt Γ (.opt .nat)) (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ (B 32))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (rE : Expr SOpsExt Γ (.opt (kDecOutT ℓ Pt))) :
    Comp SOpsExt DFIface Γ (dfRecvOutT ℓ Pt) :=
  let tupT := Ty.prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32)
    (.prod (.opt .nat) (.prod PK (.prod (B 32)
      (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (.opt (kDecOutT ℓ Pt))))))))
  let st0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd x)
  let c0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
  let r0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))
  .bind (.ret (t := tupT)
      (.pair stE (.pair qBE (.pair wE (.pair ci?E (.pair pkE (.pair pq'E (.pair cE rE))))))))
    (.caseOpt (r0 .v0)
      (.ret (.pair (.some (.inl .unit)) (st0 .v0)))
      (.bind (Comp.query (I := DFIface) SMTagDF.dl (.pair (q0 .v1) (c0 .v1)))
        (.caseOpt .v0
          (.ret (.pair (.some (.inl .unit)) (st0 .v2)))
          (.caseSum .v0
            (.ret (.pair (.some (.inl .unit)) (st0 .v4)))
            (.bind
              (liftStaticC (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq
                (scBase (.fst (.fst .v4)))
                (.fst (.snd (.snd (.snd .v4))))
                (.fst (.snd (.snd (.snd (.snd .v4)))))
                (.fst (.snd .v4))
                (.fst (.snd (.snd .v4))) (.bool true)
                (.fst .v3) (.fst (.snd .v3)) (.snd (.snd (.snd .v3)))
                (.fst (.snd (.snd (.snd (.snd (.snd .v4))))))))
              (.ret
                (.pair (.fst .v0)
                  (.pair
                    (fwdScAcceptUpdateEExt C K Dh encPt encT decT lam T
                      (.fst (st0 .v5)) (.snd .v0) (q0 .v5) (c0 .v5))
                    (.snd (st0 .v5))))))))))

@[expose] def fwdAnswerCExt (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (isDelE : Expr SOpsExt Γ .bool) (ci?E : Expr SOpsExt Γ (.opt .nat))
    (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ (B 32))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Comp SOpsExt DFIface Γ (dfRecvOutT ℓ Pt) :=
  let tupT := Ty.prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32)
    (.prod .bool (.prod (.opt .nat) (.prod PK (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))))))
  let st0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd x)
  let c'0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))
  .bind (.ret (t := tupT)
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E (.pair pkE (.pair pq'E c'E))))))))
    (.bind
      (.ite
        (liftStaticE (fwdInTE C K Dh encPt encT decT lam Lq
          (scBase (.fst (.fst .v0))) (.fst (.snd .v0))
          (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))))
        (Comp.query (I := DFIface) SMTagDF.dl (.pair (q0 .v0) (c'0 .v0)))
        (Comp.query (I := DFIface) SMTagDF.ij (.pair (q0 .v0) (c'0 .v0))))
      (.caseOpt .v0
        (.ret (.pair (.some (.inl .unit)) (st0 .v1)))
        (.caseSum .v0
          (.ret (.pair (.some (.inl .unit)) (st0 .v3)))
          (.bind
            (liftStaticC (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq
              (scBase (.fst (.fst .v3)))
              (.fst (.snd (.snd (.snd (.snd .v3)))))
              (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))
              (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))
              (.fst (.snd (.snd (.snd .v3))))
              (.fst .v0) (.fst (.snd .v0))
              (.caseOpt (.snd (.snd .v0))
                (.snd (.fst (defaultMcAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                  (encT := encT) (decT := decT) (lam := lam))))
                (.snd .v0))
              (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))))
            (.ret
              (.pair (.fst .v0)
                (.pair
                  (fwdScAcceptUpdateEExt C K Dh encPt encT decT lam T
                    (.fst (st0 .v4)) (.snd .v0) (q0 .v4) (c'0 .v4))
                  (.snd (st0 .v4)))))))))

private theorem instDynComp_fwdResyncCExt (idA idB : IdentityKey) (qep Lq T : ℕ)
    {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (ci?E : Expr SOpsExt Γ (.opt .nat)) (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ (B 32))
    (cE : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (rE : Expr SOpsExt Γ (.opt (kDecOutT ℓ Pt))) :
    instDynComp SL idA idB
      (fwdResyncCExt C K Dh encPt encT decT lam qep Lq T stE qBE wE ci?E pkE pq'E cE rE) =
      fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T
        (instDynExpr SL idA idB stE) (instDynExpr SL idA idB qBE) (instDynExpr SL idA idB wE)
        (instDynExpr SL idA idB ci?E) (instDynExpr SL idA idB pkE) (instDynExpr SL idA idB pq'E)
        (instDynExpr SL idA idB cE) (instDynExpr SL idA idB rE) := by
  dsimp only [fwdResyncCExt, fwdResyncC, fwdScAcceptUpdateEExt, fwdScAcceptUpdateE, fwdRejOutE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet,
    pGet, pSet, scBase, scKept, scSent, scSnaps, scMk, instDynComp]
  rw [instDynComp_liftStaticC]
  dsimp only [instDynExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  rw [instDynExpr_keptRecvAtomicEExt]
  dsimp only [instDynExpr]

private theorem instDynComp_fwdAnswerCExt (idA idB : IdentityKey) (qep Lq T : ℕ)
    {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (isDelE : Expr SOpsExt Γ .bool) (ci?E : Expr SOpsExt Γ (.opt .nat))
    (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ (B 32))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    instDynComp SL idA idB
      (fwdAnswerCExt C K Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E) =
      fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T
        (instDynExpr SL idA idB stE) (instDynExpr SL idA idB qBE) (instDynExpr SL idA idB wE)
        (instDynExpr SL idA idB isDelE) (instDynExpr SL idA idB ci?E)
        (instDynExpr SL idA idB pkE) (instDynExpr SL idA idB pq'E)
        (instDynExpr SL idA idB c'E) := by
  dsimp only [fwdAnswerCExt, fwdAnswerC, fwdScAcceptUpdateEExt, fwdScAcceptUpdateE, fwdRejOutE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet,
    pGet, pSet, scBase, scKept, scSent, scSnaps, scMk, instDynComp]
  rw [instDynComp_liftStaticC]
  dsimp only [instDynExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
  rw [instDynExpr_liftStaticE, instDynExpr_keptRecvAtomicEExt]
  dsimp only [instDynExpr]

@[expose] def fwdEvictCExt (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (isDelE : Expr SOpsExt Γ .bool) (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ (B 32))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Comp SOpsExt DFIface Γ (dfRecvOutT ℓ Pt) :=
  let Lq := q
  let T := 50000 * q
  let tupT := dfFwdEvictInT ℓ Pt
  let st0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd x)
  let w0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd x))
  let isDel0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
  let pk0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
  let pq0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd x)))))
  let c'0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.snd (.snd (.snd (.snd (.snd (.snd x)))))
  .bind (.ret (t := tupT)
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair pkE (.pair pq'E c'E)))))))
    (.ite (.and (isDel0 .v0) (.not (mSafeInjE (ssMir (scBase (.fst (st0 .v0)))))))
      (.bind
        (liftStaticC (fwdProbeC C K Dh encPt encT decT lam Lq
          (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))) (.snd (.fst .v0))))
        (.ret (.pair (.some (.inl .unit)) (.pair (.fst (st0 .v1)) .v0))))
      (fwdAnswerCExt C K Dh encPt encT decT lam qep Lq T
        (st0 .v0) (q0 .v0) (w0 .v0) (isDel0 .v0) .none (pk0 .v0) (pq0 .v0) (c'0 .v0)))

@[expose] def fwdHookCExt (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (isDelE : Expr SOpsExt Γ .bool) (ci?E : Expr SOpsExt Γ (.opt .nat))
    (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ (B 32))
    (honestCE : Expr SOpsExt Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Comp SOpsExt DFIface Γ (dfRecvOutT ℓ Pt) :=
  let Lq := q
  let T := 50000 * q
  let Kc := 25001 * q + 25000
  let B_cap := 2 ^ 32
  let tupT := dfFwdInT ℓ Pt
  let st0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd x)
  let w0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd x))
  let isDel0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
  let ci0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
  let pk0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd x)))))
  let pq0 {Δ} (x : Expr SOpsExt Δ tupT) :=
    Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
  let hc0 {Δ} (x : Expr SOpsExt Δ tupT) :=
    Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd x)))))))
  let c'0 {Δ} (x : Expr SOpsExt Δ tupT) :=
    Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd x)))))))
  .bind (.ret (t := tupT)
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E
        (.pair pkE (.pair pq'E (.pair honestCE c'E)))))))))
    (.caseOpt (hc0 .v0)
      (fwdAnswerCExt C K Dh encPt encT decT lam qep Lq T
        (st0 .v0) (q0 .v0) (w0 .v0) (isDel0 .v0) (ci0 .v0) (pk0 .v0) (pq0 .v0) (c'0 .v0))
      (.ite
        (.and
          (.not (liftStaticE (eqFig8CAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) .v0
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))))
          (.and (isDel0 .v1) (.not (mSafeInjE (ssMir (scBase (.fst (st0 .v1))))))))
        (.bind
          (fwdEvalCKSCExt C K Dh encPt encT decT lam Lq T Kc B_cap
            (.fst (st0 .v1)) (q0 .v1) (w0 .v1) .v0 (c'0 .v1))
          (.caseOpt .v0
            (.bind
              (liftStaticC (fwdProbeC C K Dh encPt encT decT lam Lq
                (.fst (.snd .v2))
                (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))
                (.snd (.fst .v2))))
              (.ret (.pair (.some (.inl .unit)) (.pair (.fst (st0 .v3)) .v0))))
            (fwdResyncCExt C K Dh encPt encT decT lam qep Lq T
              (st0 .v3) (q0 .v3) (w0 .v3) (ci0 .v3) (pk0 .v3) (pq0 .v3) .v2 .v0)))
        (fwdAnswerCExt C K Dh encPt encT decT lam qep Lq T
          (st0 .v1) (q0 .v1) (w0 .v1) (isDel0 .v1) (ci0 .v1) (pk0 .v1) (pq0 .v1) (c'0 .v1))))

private theorem instDynComp_fwdHookCExt (idA idB : IdentityKey) (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (isDelE : Expr SOpsExt Γ .bool) (ci?E : Expr SOpsExt Γ (.opt .nat))
    (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ (B 32))
    (honestCE : Expr SOpsExt Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    instDynComp SL idA idB
      (fwdHookCExt C K Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E honestCE c'E) =
      fwdHookC C K idA idB Dh encPt encT decT lam qep q
        (instDynExpr SL idA idB stE) (instDynExpr SL idA idB qBE) (instDynExpr SL idA idB wE)
        (instDynExpr SL idA idB isDelE) (instDynExpr SL idA idB ci?E)
        (instDynExpr SL idA idB pkE) (instDynExpr SL idA idB pq'E)
        (instDynExpr SL idA idB honestCE) (instDynExpr SL idA idB c'E) := by
  dsimp only [fwdHookCExt, fwdHookC, fwdEvalCKSCExt, fwdEvalCKSC, fwdOrElseOptE, fwdRejOutE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet,
    mSafeInjE, pGet, scBase, scKept, scSent, scSnaps, ssMir, instDynComp]
  rw [instDynComp_fwdAnswerCExt, instDynComp_knownSeedDecryptAtomicFastCExt,
    instDynComp_liftStaticC, instDynComp_fwdResyncCExt, instDynComp_fwdAnswerCExt]
  dsimp only [instDynExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  rw [instDynExpr_liftStaticE, instDynExpr_keptEvalAtomicEExt, instDynExpr_sentEvalAtomicEExt]
  rfl

@[expose] def fwdRecvNewCExt (qep q : ℕ) :
    Comp SOpsExt DFIface [dfRecvNewInT ℓ Pt] (dfRecvOutT ℓ Pt) :=
  let tupT := dfRecvNewInT ℓ Pt
  let st0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd x)
  let w0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd x))
  let isDel0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
  let parsed0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
  let pq0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (parsed0 x)
  let pk0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd (parsed0 x)))
  let T?0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd (.snd (parsed0 x))))
  let hc0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.snd (.snd (.snd (.snd (.snd x))))
  let stAmb0_0 : Expr SOpsExt [tupT] (dfStepT ℓ Pt) :=
    .pair
      (liftStaticE (fwdScAmbE C K Dh encPt encT decT lam
        (.fst (.fst .v0)) (.fst (.snd .v0))))
      (.snd (st0 .v0))
  let stAmb0_1 : Expr SOpsExt [PtT, tupT] (dfStepT ℓ Pt) :=
    .pair
      (liftStaticE (fwdScAmbE C K Dh encPt encT decT lam
        (.fst (.fst .v1)) (.fst (.snd .v1))))
      (.snd (st0 .v1))
  .ite
    (liftStaticE (Expr.and
      (fwdEvictedE C K Dh encPt encT decT lam
        (.snd (.snd (.snd (.snd (.snd .v0)))))
        (scBase (.fst (.fst .v0))) (.fst (.snd .v0)))
      (fwdSaltEqE C K Dh encPt encT decT lam
        (.snd (.snd (.snd (.snd (.snd .v0)))))
        (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))))))
    (.ret (.pair (.some (.inl .unit)) (st0 .v0)))
    (.ite
      (liftStaticE (isZeroPtOptAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))))))
      (.ret (.pair (.some (.inl .unit)) (st0 .v0)))
      (.ite
        (liftStaticE (fwdNewGuardRejectE C K Dh encPt encT decT lam
          (scBase (.fst (.fst .v0))) (.fst (.snd .v0))
          (.fst (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))))
        (.ret (.pair (.some (.inl .unit)) stAmb0_0))
        (.caseOpt (T?0 .v0)
          (.ret (.pair (.some (.inl .unit)) stAmb0_0))
          (let nextEp := Expr.add (pGet (mEpoch (ssMir (scBase (.fst (st0 .v1))))) (q0 .v1)) (.nat 1)
           let evC := Expr.pair (.pair nextEp (.some .v0))
             (.snd (.snd (.snd (.snd (parsed0 .v1)))))
           let mkC := liftStaticE (fwdMkCE C K Dh encPt encT decT lam
             (.snd (.snd (.snd (.snd (.snd .v1)))))
             (.add (pGet (mEpoch (ssMir (scBase (.fst (.fst .v1))))) (.fst (.snd .v1))) (.nat 1))
             (.some .v0)
             (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))))
           .ite
             (liftStaticE (fwdEvictedE C K Dh encPt encT decT lam
               (.snd (.snd (.snd (.snd (.snd .v1)))))
               (scBase (.fst (.fst .v1))) (.fst (.snd .v1))))
             (fwdEvictCExt C K Dh encPt encT decT lam qep q
               stAmb0_1 (q0 .v1) (w0 .v1) (isDel0 .v1) (pk0 .v1) (pq0 .v1) evC)
             (fwdHookCExt C K Dh encPt encT decT lam qep q
               stAmb0_1 (q0 .v1) (w0 .v1) (isDel0 .v1) .none (pk0 .v1) (pq0 .v1)
               (hc0 .v1) mkC)))))

@[expose] def fwdRecvSameCExt (qep q : ℕ) :
    Comp SOpsExt DFIface [dfRecvSameInT ℓ Pt] (dfRecvOutT ℓ Pt) :=
  let st0 := Expr.fst (O := SOpsExt) (Γ := [dfRecvSameInT ℓ Pt]) .v0
  let q0 := Expr.fst (.snd .v0)
  let w0 := Expr.fst (.snd (.snd .v0))
  let isDel0 := Expr.fst (.snd (.snd (.snd .v0)))
  let parsed0 := Expr.fst (.snd (.snd (.snd (.snd .v0))))
  let pq0 := Expr.fst parsed0
  let i0 := Expr.fst (.snd parsed0)
  let pk0 := Expr.fst (.snd (.snd parsed0))
  let hc0 := Expr.fst (.snd (.snd (.snd (.snd (.snd .v0)))))
  let ci0 := Expr.snd (.snd (.snd (.snd (.snd (.snd .v0)))))
  let g0 := getChainDE (pGet (ssChains (scBase (.fst st0))) q0) ci0
  let c'0 := liftStaticE
    (let st0s := Expr.fst (O := SOps) (Γ := [dfRecvSameInT ℓ Pt]) .v0
     let q0s := Expr.fst (.snd .v0)
     let parsed0s := Expr.fst (.snd (.snd (.snd (.snd .v0))))
     let T?0s := Expr.fst (.snd (.snd (.snd parsed0s)))
     let lct0s := Expr.snd (.snd (.snd (.snd parsed0s)))
     let hc0s := Expr.fst (.snd (.snd (.snd (.snd (.snd .v0)))))
     let ci0s := Expr.snd (.snd (.snd (.snd (.snd (.snd .v0)))))
     let g0s := getChainDE (pGet (ssChains (scBase (.fst st0s))) q0s) ci0s
     fwdMkCE C K Dh encPt encT decT lam hc0s (.fst (.snd g0s)) T?0s lct0s)
  .ite (ghostRejectsE g0 i0)
    (.ret (.pair (.some (.inl .unit)) st0))
    (fwdHookCExt C K Dh encPt encT decT lam qep q
      st0 q0 w0 isDel0 (.some ci0) pk0 pq0 hc0 c'0)

@[expose] def dfRecvHookCExt (qep q : ℕ) :
    Comp SOpsExt DFIface [dfRecvInT ℓ Pt] (dfRecvOutT ℓ Pt) :=
  let tupT := dfRecvInT ℓ Pt
  let st0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd x)
  let w0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.fst (.snd (.snd x))
  let isDel0 {Δ} (x : Expr SOpsExt Δ tupT) := Expr.snd (.snd (.snd x))
  .ite
    (liftStaticE (fwdRefuseE C K Dh encPt encT decT lam q
      (scBase (.fst (.fst .v0))) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
      (.snd (.snd (.snd .v0)))))
    (.ret (.pair .none (st0 .v0)))
    (.bind
      (liftStaticC (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) DFIface defaultIdKey defaultIdKey (2 ^ 32)
        (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst (.fst .v0)))) (.fst (.snd .v0)))
        (.fst (.snd (.snd .v0)))))
      (.caseOpt .v0
        (.ret (.pair (.some (.inl .unit)) (st0 .v1)))
        (.caseOpt
          (liftStaticE (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (pGet (ssChains (scBase (.fst (.fst .v2)))) (.fst (.snd .v2)))
            (.fst (.snd (.snd .v0)))))
          (.bind
            (.ret (t := dfRecvNewInT ℓ Pt)
              (.pair (st0 .v2) (.pair (q0 .v2) (.pair (w0 .v2) (.pair (isDel0 .v2)
                (.pair .v0
                  (liftStaticE (fwdHonestCE C K Dh encPt encT decT lam q
                    (scBase (.fst (.fst .v2))) (.fst (.snd .v2)) (.fst (.snd (.snd .v2)))))))))))
            (Comp.renameM (fun ⦃_⦄ v => singletonWk v)
              (fwdRecvNewCExt C K Dh encPt encT decT lam qep q)))
          (.bind
            (.ret (t := dfRecvSameInT ℓ Pt)
              (.pair (st0 .v3) (.pair (q0 .v3) (.pair (w0 .v3) (.pair (isDel0 .v3)
                (.pair .v1 (.pair
                  (liftStaticE (fwdHonestCE C K Dh encPt encT decT lam q
                    (scBase (.fst (.fst .v3))) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))))
                  .v0)))))))
            (Comp.renameM (fun ⦃_⦄ v => singletonWk v)
              (fwdRecvSameCExt C K Dh encPt encT decT lam qep q))))))

private theorem instDynComp_fwdEvictCExt (idA idB : IdentityKey) (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (isDelE : Expr SOpsExt Γ .bool) (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ (B 32))
    (c'E : Expr SOpsExt Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    instDynComp SL idA idB
      (fwdEvictCExt C K Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E) =
      fwdEvictC C K idA idB Dh encPt encT decT lam qep q
        (instDynExpr SL idA idB stE) (instDynExpr SL idA idB qBE) (instDynExpr SL idA idB wE)
        (instDynExpr SL idA idB isDelE) (instDynExpr SL idA idB pkE)
        (instDynExpr SL idA idB pq'E) (instDynExpr SL idA idB c'E) := by
  dsimp only [fwdEvictCExt, fwdEvictC, fwdRejOutE, mSafeInjE, scBase, ssMir, instDynComp]
  rw [instDynComp_liftStaticC, instDynComp_fwdAnswerCExt]
  dsimp only [instDynExpr]
  rfl

private theorem instDynComp_fwdRecvNewCExt (idA idB : IdentityKey) (qep q : ℕ) :
    instDynComp SL idA idB (fwdRecvNewCExt C K Dh encPt encT decT lam qep q) =
      fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q := by
  dsimp only [fwdRecvNewCExt, fwdRecvNewC, fwdRejOutE, pGet, scBase, ssMir, mEpoch, instDynComp]
  rw [instDynComp_fwdEvictCExt, instDynComp_fwdHookCExt]
  dsimp only [instDynExpr]
  repeat rw [instDynExpr_liftStaticE]
  rfl

private theorem instDynComp_fwdRecvSameCExt (idA idB : IdentityKey) (qep q : ℕ) :
    instDynComp SL idA idB (fwdRecvSameCExt C K Dh encPt encT decT lam qep q) =
      fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q := by
  dsimp only [fwdRecvSameCExt, fwdRecvSameC, fwdRejOutE, ghostRejectsE, getChainDE, pGet, scBase,
    ssChains, instDynComp]
  rw [instDynComp_fwdHookCExt]
  dsimp only [instDynExpr]
  rw [instDynExpr_liftStaticE]
  rfl

private theorem liftRen_eq_varLift {S0 : Sig} {Γ₁ Γ₂ : List (Ty S0)} {u : Ty S0}
    (f : ∀ {w}, Var Γ₁ w → Var Γ₂ w) :
    (fun ⦃_⦄ (v : Var (u :: Γ₁) _) => Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
      ReductionDsl.liftRen (fun ⦃_⦄ v => f v) := by
  funext _ v; cases v <;> rfl

private theorem renExpr_eq_renameM {S0 : Sig} {O0 : Ops S0} {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O0 Γ₁ t) :
    renExpr f e = Expr.renameM (fun ⦃_⦄ v => f v) e := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    dsimp only [renExpr, Expr.renameM]; rw [iha f, ihb f]
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | op _ _ iha | len _ iha | tconst _ iha =>
    dsimp only [renExpr, Expr.renameM]; rw [iha f]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    dsimp only [renExpr, Expr.renameM]; rw [ihc f, iha f, ihb f]
  | caseOpt _ _ _ ihe ihn ihs =>
    dsimp only [renExpr, Expr.renameM]; rw [ihe f, ihn f, ihs (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f), liftRen_eq_varLift]
  | caseSum _ _ _ ihe ihl ihr =>
    dsimp only [renExpr, Expr.renameM]
    rw [ihe f, ihl (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f), ihr (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f), liftRen_eq_varLift, liftRen_eq_varLift]
  | letE _ _ ihe ihb | findB _ _ _ ihe ihb | anyB _ _ _ ihe ihb | mapB _ _ _ ihe ihb =>
    dsimp only [renExpr, Expr.renameM]; rw [ihe f, ihb (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f), liftRen_eq_varLift]
  | foldrB _ _ _ _ ihl ihz ihg =>
    dsimp only [renExpr, Expr.renameM]
    rw [ihl f, ihz f, ihg (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f)), liftRen_eq_varLift, liftRen_eq_varLift]

private theorem renComp_eq_renameM {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec ι}
    {I0 : Iface S0 T} {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O0 I0 Γ₁ t) :
    renComp f c = Comp.renameM (fun ⦃_⦄ v => f v) c := by
  induction c generalizing Γ₂ with
  | ret e => dsimp only [renComp, Comp.renameM]; rw [renExpr_eq_renameM]
  | bind _ _ ihc ihk =>
    dsimp only [renComp, Comp.renameM]; rw [ihc f, ihk (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f), liftRen_eq_varLift]
  | ite _ _ _ ihc ihd =>
    dsimp only [renComp, Comp.renameM]; rw [renExpr_eq_renameM, ihc f, ihd f]
  | caseOpt _ _ _ ihn ihs =>
    dsimp only [renComp, Comp.renameM]
    rw [renExpr_eq_renameM, ihn f, ihs (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f), liftRen_eq_varLift]
  | caseSum _ _ _ ihl ihr =>
    dsimp only [renComp, Comp.renameM]
    rw [renExpr_eq_renameM, ihl (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f), ihr (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f), liftRen_eq_varLift, liftRen_eq_varLift]
  | sample _ _ | query _ _ => dsimp only [renComp, Comp.renameM]; rw [renExpr_eq_renameM]
  | iter _ _ _ ihb | findM _ _ _ ihb | anyM _ _ _ ihb | mapM _ _ _ ihb =>
    dsimp only [renComp, Comp.renameM]
    rw [renExpr_eq_renameM, ihb (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f), liftRen_eq_varLift]
  | consumeFirstM _ _ _ _ ihp =>
    dsimp only [renComp, Comp.renameM]
    rw [renExpr_eq_renameM, ihp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f), renExpr_eq_renameM, liftRen_eq_varLift]
  | foldM _ _ _ _ ihg =>
    dsimp only [renComp, Comp.renameM]
    rw [renExpr_eq_renameM, renExpr_eq_renameM, ihg (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f)),
      liftRen_eq_varLift, liftRen_eq_varLift]

private theorem instDynComp_dfRecvHookCExt (idA idB : IdentityKey) (qep q : ℕ) :
    instDynComp SL idA idB (dfRecvHookCExt C K Dh encPt encT decT lam qep q) =
      dfRecvHookC C K idA idB Dh encPt encT decT lam qep q := by
  dsimp only [dfRecvHookCExt, dfRecvHookC, fwdRecvDispatchC, fwdNoneOutE, fwdRejOutE,
    instDynComp]
  rw [renComp_eq_renameM, renComp_eq_renameM,
    instDynComp_liftStaticC, parseRecvAtomicC_id_indep (idA := idA) (idB := idB),
    instDynComp_renameM, instDynComp_fwdRecvNewCExt,
    instDynComp_renameM, instDynComp_fwdRecvSameCExt]
  dsimp only [instDynExpr, scBase]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_liftStaticE,
    instDynExpr_liftStaticE]
  rfl

@[expose] def dfStepHaltedCExt (qep q : ℕ) :
    Comp SOpsExt DFIface [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfHaltedT ℓ Pt)) :=
  .caseSum (classifySmQEH (.var (.succ .zero)))
    (dfSendStepHaltedCExt C K Dh encPt encT decT lam qep q (.var (.succ .zero))
      (.fst (.var .zero))
      (.fst (.snd (.var .zero)))
      (.fst (.snd (.snd (.var .zero))))
      (.snd (.snd (.snd (.var .zero)))))
    (.caseSum (.var .zero)
      (.bind
        (.ret
          (liftStaticE (findRevHonestIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) q
            (ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
            (.fst (.var .zero))
            (.fst (.snd (.var .zero))))))
        (.bind
          (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
            (wkTop1CompH (dfRecvHookCExt C K Dh encPt encT decT lam qep q)))
          (.ret
            (.pair (smRRecvPackEH (.fst (.var .zero)))
              (.pair (.snd (.var .zero))
                (.ite (.snd (.snd (.var (.succ (.succ .zero)))))
                  (liftStaticE (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh)
                    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q
                    (.fst (.var (.succ (.succ .zero))))
                    (.var (.succ .zero))
                    (.fst (.var .zero))
                    (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))
                  (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))))))
      (.bind (dfCorrStepCExt C K Dh encPt encT decT lam q
          (.fst (.var (.succ (.succ .zero)))) (.var .zero))
        (.ret (.pair (.fst (.var .zero))
          (.pair (.snd (.var .zero))
            (.snd (.var (.succ (.succ (.succ .zero))))))))))

private theorem instDynComp_dfStepHaltedCExt (idA idB : IdentityKey) (qep q : ℕ) :
    instDynComp SL idA idB (dfStepHaltedCExt C K Dh encPt encT decT lam qep q) =
      dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q := by
  dsimp only [dfStepHaltedCExt, dfStepHaltedC,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr.simDeliverForgeSendCorrSpec,
    classifySmQEH, smRRecvPackEH, wkTop1CompH, instDynComp]
  rw [instDynComp_dfSendStepHaltedCExt, instDynComp_renameM, instDynComp_dfRecvHookCExt,
    instDynComp_dfCorrStepCExt]
  dsimp only [instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE]

/-- **`dynSimDeliverForgeExt`**: `DynIdOp`-extended tracker-halted `simDeliverForge` reduction. -/
@[expose] def dynSimDeliverForgeExt (qep q : ℕ) :
    CostedReduction SOpsExt DFIface
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool :=
  if ℓ < 10 ^ 6 then
    { σ := dfHaltedT ℓ Pt
      init := liftStaticC (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)
      handle := dfStepHaltedCExt C K Dh encPt encT decT lam (min qep (q + 4)) q
      finish := liftStaticC (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) }
  else
    liftStaticRed (dummyBoolSessionRed DFIface .unit)

/-- **`dynSimDeliverForge`**: `(idA, idB)`-independent `simDeliverForge` reduction over
`atomicSessionOps` with input `dynInTy .unit = .prod (IdsT ℓ Pt) .unit`. -/
@[expose] def dynSimDeliverForge (qep q : ℕ) :
    CostedReduction SOps DFIface
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
  elimDynRed SL (dynSimDeliverForgeExt C K Dh encPt encT decT lam qep q)

theorem dynSimDeliverForge_inst (idA idB : IdentityKey) (qep q : ℕ) :
    instDynRed SL idA idB
      (dynSimDeliverForgeExt (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge := by
  rw [v1SessionRedsHaltedClamped_simDeliverForge_eq]
  dsimp only [dynSimDeliverForgeExt,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted,
    simDeliverForgeRedProgHalted]
  split_ifs
  · dsimp only [instDynRed]
    rw [instDynComp_liftStaticC, instDynComp_dfStepHaltedCExt, instDynComp_liftStaticC]
  · simp only [liftStaticRed, dummyBoolSessionRed, instDynRed, instDynComp_liftStaticC]

theorem dynSimDeliverForge_eval (idA idB : IdentityKey) (qep q : ℕ)
    (adv : Unit → OracleComp
      (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool) :
    (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q).eval
        adv ((idA, idB), ()) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge.eval adv () := by
  rw [dynSimDeliverForge, elimDynRed_eval, dynSimDeliverForge_inst]


theorem liftRed_dynSimDeliverForge_totalQueries_eq (idA idB : IdentityKey) (qep q : ℕ)
    {ι' : Type} {T' : OracleSpec ι'} (Emb : TEmbed _ T')
    (tbl : OpQTbl SOps T') (stbl : SampQTbl DFIface T')
    (hPure : ∀ p : AtomicPureOp,
      qFree tbl ((SL).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (wQ : _ → ℕ) (wsQ : _ → ℕ) (qAdv : ℕ) :
    (liftRed DFIface Emb tbl stbl
      (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)).totalQueries
        wQ wsQ qAdv =
    (liftRed DFIface Emb tbl stbl
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge).totalQueries wQ wsQ qAdv := by
  rw [← dynSimDeliverForge_inst (idA := idA) (idB := idB)]
  exact liftRed_elimDynRed_totalQueries_eq SL DFIface Emb tbl stbl hPure idA idB wQ wsQ
    (dynSimDeliverForgeExt C K Dh encPt encT decT lam qep q) qAdv

theorem dynSimDeliverForge_redOps (qep q : ℕ) :
    RedOps (fun o => sessOkOpB o = true)
      (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) := by
  refine redOps_elimDynRed_of_inst SL
    (sessOkOpB_mkPure_dynIds C K Dh encPt encT decT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynSimDeliverForge_inst]
  exact v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q


end Group5OuterSims

end Computational.Proofs.WordRAM.Session.DynIdsFsSim
