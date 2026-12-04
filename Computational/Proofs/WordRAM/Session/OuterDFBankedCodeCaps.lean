/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink2  -- proof-setup: allow-public-import advQuerySitesAux appears in OuterDFTransducerCodeCaps
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported code-cap theorems
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynFig8Red, dynFig8CompiledReds, and dynSessionRAMReds appear in exported signatures
public import Computational.Proofs.WordRAM.Session.PrependConstIds  -- proof-setup: allow-public-import prependDescBitsCap appears in OuterDFTransducerCodeCaps.descBits_prepend_lt
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Session.ClassesInst
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
public import Computational.Proofs.WordRAM.Session.Fig8RedNodes  -- proof-setup: allow-public-import fig8SrcNodes appears in exported code-cap theorems
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
public import Computational.Proofs.WordRAM.Session.OuterDFRedNodes  -- proof-setup: allow-public-import SrcNodesLe bounds appear in exported code-cap theorems

/-!
# `OuterDF` (DeliverForge) Transducer Code Caps (`Session/OuterDFBankedCodeCaps`, `#22` s4)

**Not trusted.** Structural code-size, `descBits`, register, and query-site caps for the seven
compiled dynamic `OuterDF` reduction families (`#53–#59`) of `dynOuterDFCompiled`, following the
`OuterDFTransducerCodeCaps` surface of `Fig8DynSessionBudgets` §3.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec
  maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (lIds)
open CryptoGames.SM (SMOp admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf ratchetCostBudgetN sessionCostedReductionsBounded toU8
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq vecU8)
open CryptoVerification.E2E.Abstract (sessionIOBound sessionTimeH)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G Fig8RAMReds FsG PrngG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits OracleRAMTransducer RAMInstr RAMWidthOK RAMWordWindow
  ramProgramBits)
open ReductionDsl (AtomicBaseUnif AtomicCurveCheckOp AtomicPureOp AtomicPtDecOp AtomicSort
  AtomicSpqrKemOp BV256 Comp CostedReduction Expr FSAEADTag GameCodec IdKey Iface OTCCATag Ops
  PlainT SMTag Sig Ty UniformSamplerTag Var atomicFig8Ops atomicFsOps atomicPtDecOps atomicPureOps
  atomicCurveCheckOps atomicSessionOps atomicSig atomicSpqrKemOps bits ckaTargetIface
  coinOnlyBaseIface fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadHeaderIface liftRen lpubT prngTargetIface
  reductionSizeBudget slotOtccaTargetIface top2Ren wireSaltCtT)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux defaultEExpr
  eqEExpr eqMExpr fsRecvExpr fsSendExpr lctEqBody smBlankExpr smEqCtExpr unitsPowExpr)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybOpMacro multiMacroBundle
  prgZeroMacroBundle slotSwMacroBundle swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compilePureComp)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr eqFig8PubAdExpr eqLpubExpr eqSlotAdExpr eqWireSaltCtExpr
  eqWireSignalHdrExpr idKeyLitExpr lHeaderExpr lIdsExpr lPubOfExpr optBytesEqExpr optPtEqExpr
  pkLitExpr sampleIdealComp sampleMsgKeyComp saltOfSlotAdExpr signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed WireBij guardQ liftC
  liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.sum curveTbl grpTbl ptDecTbl ptEncTbl
  sessTbl sessTblL spqrTbl symTbl)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro compileCkaAtomic compileFsAtomic
  compilePrngAtomic compileSmAtomic fig8AdaptQ fig8AdaptR fig8RedsInst fig8SplitIn smOpMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiAtomic
  ensureSessInit exprWk1 hybSessStTy initHybSessStExpr initRealSessComp initSlotSessComp
  liftBaseSamp liftFsCoinComp liftFsExpr liftFsSlotComp liftNoQuerySlotComp liftSlotHybStep
  mapRrWithPubExpr realChStep realCrStep realCsStep realDlStep realIjStep realTrStep
  routerQueryMacro runLazyPubSess slotChStep slotCrStep slotCsStep slotDlStep slotIjStep
  slotOtccaImpl slotTrStep)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compLitW_le compNodes exprLitW
  exprNodes fmax wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps compOpW
  compSize_le_two_dslCompSize compileComp_genW_op dslCompSize dslExprSize exprOpW redOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF_extWOp_K compLitK compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length phaseProg ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DescBits (one_le_bits)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW asmExtLC
  asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC
  compOps_renameM exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift botVar defaultIdKey dynExtOps
  dynInTy elimDynComp elimDynExpr elimDynRed instDynComp instDynExpr instDynRed pureOpLiftFig8
  ren2 ren3 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (auxTailRen dynFig8ChallSim dynFig8PrivRedB
  dynFig8RedCKAAuth dynFig8RedCKAPriv dynFig8RedCKAPrivU dynFig8RedFSPriv dynFig8RedFSPrivCoin
  dynFig8RedPRNGAuth dynFig8RedPRNGPriv dynFig8SingleRed dynPureAuxBind dynPureAuxInit
  mkInitOnlyDynRed redOps_dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFig8RedFSAuth dynFig8RedFSAuthExt
  dynFig8RedFSAuthExt_inst redOps_elimDynRed_of_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterDFRed
  dynFig8SmDFCodecCode dynOuterDFCompiled mkDynOuterDFRedParams compileDynFig8Red dynFig8CompiledReds
  dynFig8Dst dynFig8FB dynFig8HB dynFig8SmCodecCode dynFig8XF dynFig8XI dynFig8XS
  dynSessionRAMReds mkDynFig8RedParams)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (compOps_substQueryComp exprOps_substExpr
  redOps_compilePureAuxRed redOps_dummyFig8SmRed redOps_guardRed redOps_substQueryRed
  sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (f8SessQueryCode_at fig8CapNat fsCapNat
  fsSessQueryCode_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv compileRedB_reSampR
  compileSessAdv dropSamplePtC fig8ToSessOps inlOpsC inlOpsE isSamplePt liftSessBaseRed noSamp
  ptStbl reSampEC sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ckaSessQueryCode mkSessRedParams
  prngSessQueryCode reSampEC_sessBaseExtCodeC_eq reSampQC sessBaseExtCodeC sessBaseSampCode_L
  sessBaseSampCode_W sessPureExtCode sessPureExtCode_extL)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_dropSamplePtC_eq'
  compNodes_inlOpsC_eq compNodes_reSampC_eq exprNodes_inlOpsE_eq fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen ckaSessQueryCode_queryL
  ckaSessQueryCode_queryR ckaSessQueryCode_queryW clampQueryCode clampQueryCode_queryW
  compileComp_clampQueryCode_eq compileRedB_clampQueryCode_eq compReq_clampQueryCode_eq
  f8SessQueryCode_at_queryL f8SessQueryCode_at_queryR f8SessQueryCode_at_queryW
  fig8SmCodecCode_small fig8SmDFCodecCode_small fig8SmDFDesLen_le fig8SmDFQDesCode
  fig8SmDFQDesLen fig8SmDesLen fig8SmDesLen_le fig8SmQDesCode fig8SmQDesLen fig8SmSer
  fig8SmSerLen fig8SmSerLen_le fig8SmallHmacOpB fsSessQueryCode_at_queryL
  fsSessQueryCode_at_queryR fsSessQueryCode_at_queryW nativeRC_pcCaps phaseDesLen
  prngSessQueryCode_queryL prngSessQueryCode_queryR prngSessQueryCode_queryW
  reSamp_liftFig8_queriesIn_small sLayPtDesLen_eq sLayPtPlainLen sessSmallTag sp_fig8SmDFQDesCode
  sp_fig8SmQDesCode sp_phaseDesCode)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes
  ratchetCostBudget_le_sessionRAMTimeMax_of_le)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Delta fig8Dst fig8FB fig8HB
  fig8PhaseCostCap fig8QC fig8TD fig8TS fig8XF fig8XI fig8XS fig8_hWidth fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8SessQueryCode_tight
  f8SessQueryCode_tight_queryL f8SessQueryCode_tight_queryR f8SessQueryCode_tight_queryW
  fsSessQueryCode_tight fsSessQueryCode_tight_queryL fsSessQueryCode_tight_queryR
  fsSessQueryCode_tight_queryW)
open Computational.Proofs.WordRAM.Session.FsExtCode (compOps_compilePureComp exprOps_compilePureExpr
  sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap fsAnsCap
  sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFDelta outerDFTD outerDFTS
  outerDFXF outerDFXI outerDFXS outerDF_hWidth outerDst outerFB outerHB outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.Fig8Compile (OuterDFCompiled)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.PrependConstIds (prependDescBitsCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap ckaSessQueryCode_opCap
  dfSessQueryCode_opCap
  f8SessQueryCode_opCap fsSessQueryCode_opCap prngSessQueryCode_opCap sessOpAnsCap
  sessOpAnsCap_le_primCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (exprNodes_inlOps exprNodes_inrOps
  exprNodes_renameM)
open CryptoVerification.E2E (v1SessionRedsPaper)
open Computational.Proofs.SessionCostedFig8.Bundles (compileCkaDFAtomic compileFsDFAtomic
  compilePrngDFAtomic compileSmDFAtomic fig8AdaptQDF fig8AdaptRDF)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsStage2AtomicProg
  dummyPrngStage2AtomicProg redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (redFSAuthDFPaperMultiAtomicProg
  redFSAuthDFShiftedPaperMultiAtomicProg redFSAuthDFShiftedDir2PaperMultiAtomicProg
  redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiBucketAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFRed clampDFFsRed)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (redOps_dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynChallSimDF dynBCka dynBPrng dynBCkaU
  dynBPrngU)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFsU dynBFsExt dynBFsUExt
  dynBFsExt_inst dynBFsUExt_inst)

/-! ## §3. Transducer Code-Size, `descBits`, & Query-Site Caps (`OuterDFTransducerCodeCaps`) -/

/-- Complete structural `SessAdv1Spec` code-size, description-bit, register, and query-site caps
for a compiled dynamic `Fig8` `OracleRAMTransducer`. -/
structure OuterDFTransducerCodeCaps (T : OracleRAMTransducer) : Prop where
  r_eq : T.r = 16
  r_bounds : 6 ≤ T.r ∧ T.r ≤ 256
  progLen_le : T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42
  descBits_le : T.descBits ≤ 2 ^ 55
  descBits_lt_dComp : T.descBits < 2 ^ 58
  descBits_prepend_lt : 6 * T.descBits + prependDescBitsCap < 2 ^ 64
  querySites_lt :
    (advQuerySitesAux 0 T.initP).length < 2 ^ 64 ∧ (advQuerySitesAux 0 T.handleP).length < 2 ^ 64 ∧
    (advQuerySitesAux 0 T.finishP).length < 2 ^ 64

/-- Build `OuterDFTransducerCodeCaps` from the four primitive caps (`descBits ≤ 2 ^ 55` implies the
`2 ^ 58` / `prependConstIds` corollaries). -/
theorem OuterDFTransducerCodeCaps.mk' {T : OracleRAMTransducer} (hr : T.r = 16)
    (hp : T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42) (hd : T.descBits ≤ 2 ^ 55)
    (hq : (advQuerySitesAux 0 T.initP).length < 2 ^ 64 ∧ (advQuerySitesAux 0 T.handleP).length < 2 ^ 64 ∧
      (advQuerySitesAux 0 T.finishP).length < 2 ^ 64) :
    OuterDFTransducerCodeCaps T := by
  have hpc : prependDescBitsCap = 65536 := rfl
  have h58 : T.descBits < 2 ^ 58 := by omega
  have h64 : 6 * T.descBits + prependDescBitsCap < 2 ^ 64 := by rw [hpc]; omega
  have hrb : 6 ≤ T.r ∧ T.r ≤ 256 := ⟨by omega, by omega⟩
  exact ⟨hr, hrb, hp, hd, h58, h64, hq⟩

/-- `advQuerySitesAux` never exceeds the instruction count of `xs`. -/
theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, i :: rest => by
      have ih := advQuerySitesAux_length_le (pc + 1) rest
      cases i <;> simp only [advQuerySitesAux, List.length_cons] <;> omega

/-! ### §3.1 Syntactic Pure-Cost + Small-HMAC Operator Predicate across All 10 Dynamic `Fig8` Reductions -/

/-- `ℓ`/`Pt`-independent decidable predicate on `AtomicPureOp` bounding byte-width parameters by
`200` alongside `compMFOpB`. -/
@[expose] def pureCodeCapB : AtomicPureOp → Bool
  | .pbytesLit w v => decide ((w : ℕ) ≤ 200 ∧ v.length ≤ compLitK)
  | .bytesLit w v => decide ((w : ℕ) ≤ 200 ∧ v.length ≤ compLitK)
  | .pbytesCat m n | .pbytesEq m n | .bytesCat m n | .bytesEq m n | .bytesLtOp m n =>
      decide ((m : ℕ) ≤ 200 ∧ (n : ℕ) ≤ 200)
  | .pbytesCons _ w | .pbytesTake w | .pbytesDrop w
  | .bytesCons _ w | .bytesTake w | .bytesDrop w
  | .pbytesLen w | .bytesLen w | .pbytesToBytes w | .bytesToPbytes w =>
      decide ((w : ℕ) ≤ 200)
  | .pbytesWiden w d | .bytesWiden w d =>
      decide ((w : ℕ) ≤ 200 ∧ (d : ℕ) ≤ 200)
  | .pbytesTakeK w k | .bytesTakeK w k =>
      decide ((w : ℕ) ≤ 200 ∧ (k : ℕ) ≤ 200)
  | o => compMFOpB o

private theorem pureCodeCapB_cost_le {ℓ : ℕ} {Pt : Type} (hℓ : ℓ < 10 ^ 6)
    {p : AtomicPureOp} (hp : pureCodeCapB p = true) : (atomicPureOps ℓ Pt).cost p ≤ 74500 := by
  have hℓ' : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  cases p with
  | pbytesLit w v | bytesLit w v =>
      simp only [pureCodeCapB, decide_eq_true_eq, compLitK] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesCat m n | pbytesEq m n | bytesCat m n | bytesEq m n | bytesLtOp m n =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesCons _ w | pbytesTake w | pbytesDrop w
  | bytesCons _ w | bytesTake w | bytesDrop w =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesToBytes w | bytesToPbytes w =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesWiden w d | bytesWiden w d =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesTakeK w k | bytesTakeK w k =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesLen w | bytesLen w =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      have hb : bits (w : ℕ) ≤ 8 := bits_le_of_lt_two_pow (by decide) (by omega)
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | spqrStateSplit | encodeSessionRecord =>
      simp [pureCodeCapB, compMFOpB] at hp
  | _ =>
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega

/-- Operator predicate on `atomicFsOps` combining `pureCodeCapB` with `w.1 < 2 ^ 32` on
`.hmacSha256Op w`. -/
@[expose] def fsCodeCapOpB {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → Bool
  | .inl p => pureCodeCapB p
  | .inr (.inr (.hmacSha256Op w)) => decide (w.1 < 2 ^ 32)
  | .inr _ => true

/-- Operator predicate on `atomicFig8Ops` combining `pureCodeCapB` with `w.1 < 2 ^ 32` on
`.hmacSha256Op w`. -/
@[expose] def fig8CodeCapOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Bool
  | .inl (.inl p) => pureCodeCapB p
  | .inl (.inr (.inr (.hmacSha256Op w))) => decide (w.1 < 2 ^ 32)
  | _ => true

private theorem fig8CodeCapOpB_imp_smallHmac {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) (ho : fig8CodeCapOpB o = true) :
    fig8SmallHmacOpB o = true := by
  rcases o with (p | (_ | o)) | _
  · rfl
  · rfl
  · cases o <;> exact ho
  · rfl

private theorem exprOps_exprWk1 {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {a t : Ty S} {Γ : List (Ty S)} {e : Expr O Γ t} (he : ExprOps P e) : ExprOps P (exprWk1 (a := a) e) :=
  (exprOps_renameM e _).2 he

section CodeCapMacroOps

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

private abbrev fsCapPred : (atomicFsOps ℓ Pt C encT).Op → Prop :=
  fun o => fsCodeCapOpB o = true

private abbrev fig8CapPred {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Prop :=
  fun o => fig8CodeCapOpB o = true

section LiftFsCapOps

variable [DecidableEq Pt] [Zero Pt]
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {lam : Pt}

private theorem exprOps_liftFsExpr_cap {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} :
    ∀ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      ExprOps fsCapPred e →
      ExprOps fig8CapPred (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e)
  | .var _, _ | .unit, _ | .bool _, _ | .nat _, _ | .none, _ | .nil, _ => trivial
  | .op (Sum.inl _) a, h => ⟨h.1, exprOps_liftFsExpr_cap a h.2⟩
  | .op (Sum.inr (Sum.inl _)) a, h => ⟨rfl, exprOps_liftFsExpr_cap a h.2⟩
  | .op (Sum.inr (Sum.inr symOp)) a, h => by
      refine ⟨?_, exprOps_liftFsExpr_cap a h.2⟩
      cases symOp <;> exact h.1
  | .mulK _ a, h | .divK _ a, h | .modK _ a, h | .not a, h | .fst a, h | .snd a, h
  | .inl a, h | .inr a, h | .some a, h | .len a, h | .tconst a, h => exprOps_liftFsExpr_cap a h
  | .add a b, h | .sub a b, h | .lt a b, h | .eqN a b, h | .and a b, h | .pair a b, h
  | .cons a b, h | .take a b, h | .appendL _ a b, h | .findB _ a b, h | .anyB _ a b, h
  | .mapB _ a b, h | .tget a b, h | .letE a b, h =>
      ⟨exprOps_liftFsExpr_cap a h.1, exprOps_liftFsExpr_cap b h.2⟩
  | .ite c a b, h | .caseOpt c a b, h | .caseSum c a b, h | .foldrB _ c a b, h
  | .tset c a b, h =>
      ⟨exprOps_liftFsExpr_cap c h.1, exprOps_liftFsExpr_cap a h.2.1, exprOps_liftFsExpr_cap b h.2.2⟩

private theorem compOps_liftBaseSamp_cap [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag AtomicBaseUnif) (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ
      ((ReductionDsl.atomicBaseSamplers ℓ Pt).sDom s))
    (he : ExprOps fig8CapPred e) : CompOps fig8CapPred (liftBaseSamp s e) := by
  rcases s with _ | _ | (_ | _ | _) <;> exact he

private theorem compOps_liftFsCoinComp_cap [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t),
      CompOps fsCapPred c →
      CompOps fig8CapPred (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c)
  | _, _, .ret e, h => exprOps_liftFsExpr_cap e h
  | _, _, .bind c k, h => ⟨compOps_liftFsCoinComp_cap c h.1, compOps_liftFsCoinComp_cap k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExpr_cap b h.1, compOps_liftFsCoinComp_cap c h.2.1, compOps_liftFsCoinComp_cap d h.2.2⟩
  | _, _, .sample s e, h => compOps_liftBaseSamp_cap s _ (exprOps_liftFsExpr_cap e h)
  | _, _, .query g _, _ => nomatch g
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h =>
      ⟨exprOps_liftFsExpr_cap e h.1, compOps_liftFsCoinComp_cap body h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftFsExpr_cap l h.1, compOps_liftFsCoinComp_cap p h.2.1, exprOps_liftFsExpr_cap mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftFsExpr_cap l h.1, exprOps_liftFsExpr_cap z h.2.1, compOps_liftFsCoinComp_cap f h.2.2⟩

private theorem compOps_liftFsSlotComp_cap [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      CompOps fsCapPred c →
      CompOps fig8CapPred (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_liftFsExpr_cap e h
  | _, _, .bind c k, h => ⟨compOps_liftFsSlotComp_cap c h.1, compOps_liftFsSlotComp_cap k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExpr_cap b h.1, compOps_liftFsSlotComp_cap c h.2.1, compOps_liftFsSlotComp_cap d h.2.2⟩
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h =>
      ⟨exprOps_liftFsExpr_cap e h.1, compOps_liftFsSlotComp_cap body h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftFsExpr_cap l h.1, compOps_liftFsSlotComp_cap p h.2.1, exprOps_liftFsExpr_cap mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftFsExpr_cap l h.1, exprOps_liftFsExpr_cap z h.2.1, compOps_liftFsSlotComp_cap f h.2.2⟩

private theorem compOps_liftNoQuerySlotComp_cap [SampleableType Pt]
    (dflt : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt wireSaltCtT))
    (dfltM : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt PlainT))
    (hd : ExprOps fig8CapPred dflt) (hdM : ExprOps fig8CapPred dfltM) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      CompOps fsCapPred c →
      CompOps fig8CapPred (liftNoQuerySlotComp dflt dfltM c)
  | _, _, .ret e, h => exprOps_liftFsExpr_cap e h
  | _, _, .bind c k, h =>
      ⟨compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM c h.1,
        compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExpr_cap b h.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM c h.2.1,
        compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM d h.2.2⟩
  | _, _, .sample s e, h => compOps_liftBaseSamp_cap s _ (exprOps_liftFsExpr_cap e h)
  | _, _, .query OTCCATag.enc _, _ => (exprOps_renameM dflt _).2 hd
  | _, _, .query OTCCATag.dec _, _ => (exprOps_renameM dfltM _).2 hdM
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h =>
      ⟨exprOps_liftFsExpr_cap e h.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM body h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftFsExpr_cap l h.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM p h.2.1,
        exprOps_liftFsExpr_cap mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftFsExpr_cap l h.1, exprOps_liftFsExpr_cap z h.2.1,
        compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM f h.2.2⟩

end LiftFsCapOps

private theorem fs_exprOps_pkLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩
  show pureCodeCapB (.pbytesLit 32 _) = true
  simp [pureCodeCapB, compLitK, vecU8, toU8, pk.bytes.toList_length]

private theorem fs_exprOps_idKeyLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩
  show pureCodeCapB (.pbytesLit 32 _) = true
  simp [pureCodeCapB, compLitK, vecU8, toU8, ik.publicKey.bytes.toList_length]

private theorem fs_exprOps_optBytesEq_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base (.bytes 32))))
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) : ExprOps fsCapPred (optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fs_exprOps_optPtEq_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base .pt)))
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) : ExprOps fsCapPred (optPtEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩⟩⟩⟩

private theorem fs_exprOps_eqLpub_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ lpubT) (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (eqLpubExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    fs_exprOps_optBytesEq_cap _ _ trivial trivial⟩

private theorem fs_exprOps_eqFig8PubAd_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.fig8PubAdT)
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) : ExprOps fsCapPred (eqFig8PubAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, fs_exprOps_optPtEq_cap _ _ trivial trivial,
    fs_exprOps_eqLpub_cap _ _ trivial trivial⟩

private theorem fs_exprOps_eqSlotAd_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT)
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) : ExprOps fsCapPred (eqSlotAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, fs_exprOps_eqFig8PubAd_cap _ _ trivial trivial⟩

private theorem fs_exprOps_eqWireSaltCt_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (eqWireSaltCtExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

private theorem fs_exprOps_lPubOf_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) (hc : ExprOps fsCapPred cV) :
    ExprOps fsCapPred (lPubOfExpr ℓ Pt C encT cV) := by
  dsimp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, ExprOps]
  refine ⟨hc, ⟨rfl, rfl, trivial, ?_, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  show pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true
  simp [pureCodeCapB, compLitK]

private theorem fs_exprOps_chainGen_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFsOps ℓ Pt C encT) Γ BV256) (hck : ExprOps fsCapPred ck) :
    ExprOps fsCapPred (chainGenExpr ℓ Pt C encT ck) := by
  dsimp only [chainGenExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  refine ⟨hck, ⟨rfl, trivial, ?_, trivial⟩, ⟨rfl, trivial, ?_, trivial⟩⟩
  · show pureCodeCapB (.bytesLit 1 _) = true
    simp [pureCodeCapB, compLitK]
  · show pureCodeCapB (.bytesLit 1 _) = true
    simp [pureCodeCapB, compLitK]

private theorem fs_exprOps_lIds_cap (idOf : Party → IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (tE : Expr (atomicFsOps ℓ Pt C encT) Γ .nat) (ht : ExprOps fsCapPred tE) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (lIdsExpr ℓ Pt C encT idOf tE) := by
  refine ⟨⟨ht, trivial⟩, ⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
  · show pureCodeCapB (.bytesLit 66 (lIds idOf 1).toList) = true
    simp [pureCodeCapB, compLitK, (lIds idOf 1).toList_length]
  · show pureCodeCapB (.bytesLit 66 (lIds idOf 0).toList) = true
    simp [pureCodeCapB, compLitK, (lIds idOf 0).toList_length]

private theorem fs_exprOps_lHeader_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT) (ha : ExprOps fsCapPred aE) :
    ExprOps fsCapPred (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩
  repeat' first
    | exact fs_exprOps_pkLit_cap _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_exprOps_eqWireSignalHdr_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSignalHdrT)
    (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (eqWireSignalHdrExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    fs_exprOps_optBytesEq_cap _ _ trivial trivial⟩

private theorem fs_exprOps_aeadKEnc_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  repeat' first
    | exact fs_exprOps_pkLit_cap _
    | exact fs_exprOps_idKeyLit_cap _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_exprOps_aeadKDec_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  have hlit8 : pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true := by simp [pureCodeCapB, compLitK]
  repeat' first
    | exact fs_exprOps_idKeyLit_cap _
    | exact fs_exprOps_eqWireSignalHdr_cap _ _ trivial (fs_exprOps_lHeader_cap _ trivial)
    | exact hlit8
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_exprOps_aeadREnc_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadREncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadREncExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2 (fs_exprOps_aeadKEnc_cap idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_exprOps_aeadRDec_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadRDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadRDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2 (fs_exprOps_aeadKDec_cap idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_exprOps_signalEncodeSerOnly_cap :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (signalEncodeSerOnlyExpr ℓ Pt C encT) := by
  dsimp only [signalEncodeSerOnlyExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact fs_exprOps_idKeyLit_cap _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_compOps_sampleIdeal_cap {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), CompOps fsCapPred (sampU (Γ := Γ) b)) :
    CompOps fsCapPred (sampleIdealComp ℓ Pt C encT sampU) := by
  dsimp only [sampleIdealComp, Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp,
    saltOfSlotAdExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, CompOps, ExprOps]
  repeat' first
    | exact hU _
    | exact fs_exprOps_lHeader_cap _ trivial
    | exact (exprOps_renameM (signalEncodeSerOnlyExpr ℓ Pt C encT) _).2
        fs_exprOps_signalEncodeSerOnly_cap
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_compOps_sampleMsgKey_cap {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), CompOps fsCapPred (sampU (Γ := Γ) b)) :
    CompOps fsCapPred (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) :=
  ⟨hU _, hU _, hU _, ⟨⟨trivial, trivial⟩, trivial⟩⟩

private theorem fs_exprOps_hybOpMacro_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · exact fs_exprOps_chainGen_cap _ trivial
  · exact fs_exprOps_aeadREnc_cap idOf
  · exact fs_exprOps_aeadRDec_cap idOf
  · trivial
  · exact fs_exprOps_eqFig8PubAd_cap _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_eqWireSaltCt_cap _ _ trivial trivial
  · trivial

private theorem fs_exprOps_swOpMacro_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (swOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact fs_exprOps_aeadKEnc_cap idOf
  · exact fs_exprOps_aeadKDec_cap idOf
  · exact trivial
  · exact fs_exprOps_eqSlotAd_cap _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_eqWireSaltCt_cap _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_aeadREnc_cap idOf
  · exact fs_exprOps_aeadRDec_cap idOf
  · exact trivial
  · exact fs_exprOps_eqSlotAd_cap _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_eqWireSaltCt_cap _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_lIds_cap idOf _ trivial
  · exact fs_exprOps_lHeader_cap _ trivial
  · exact fs_exprOps_eqWireSignalHdr_cap _ _ trivial trivial
  · exact ⟨rfl, trivial⟩

private theorem compOps_prgZeroSamp_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with (_ | ⟨⟩) | (_ | _ | (_ | _))
  · exact nomatch ‹_›
  · dsimp only [prgZeroMacroBundle]
    refine fs_compOps_sampleIdeal_cap _ ?_
    intro _ _; trivial
  all_goals trivial

private theorem compOps_multiSamp_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [multiMacroBundle]
    refine fs_compOps_sampleIdeal_cap _ ?_
    intro _ _; trivial
  all_goals trivial

private theorem compOps_slotSwSamp_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [slotSwMacroBundle]
    refine fs_compOps_sampleIdeal_cap _ ?_
    intro _ _; trivial
  · trivial
  · trivial
  · dsimp only [slotSwMacroBundle]
    refine fs_compOps_sampleMsgKey_cap _ ?_
    intro _ _; trivial
  · trivial

end CodeCapMacroOps

section Fig8CodeCapMacroOps

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {lam : Pt}

private theorem fig8_exprOps_pkLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.ReductionDsl.Fig8Atomic.pkLitExpr ℓ Pt C Dh encPt encT lam
        (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩
  show pureCodeCapB (.pbytesLit 32 _) = true
  simp [pureCodeCapB, compLitK, vecU8, toU8, pk.bytes.toList_length]

private theorem fig8_exprOps_idKeyLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.ReductionDsl.Fig8Atomic.idKeyLitExpr ℓ Pt C Dh encPt encT lam
        (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩
  show pureCodeCapB (.pbytesLit 32 _) = true
  simp [pureCodeCapB, compLitK, vecU8, toU8, ik.publicKey.bytes.toList_length]

private theorem fig8_exprOps_optBytesEq_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (.base (.bytes 32))))
    (hx : ExprOps fig8CapPred x) (hy : ExprOps fig8CapPred y) : ExprOps fig8CapPred
      (Computational.Proofs.ReductionDsl.Fig8Atomic.optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fig8_exprOps_optPtEq_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (.base .pt)))
    (hx : ExprOps fig8CapPred x) (hy : ExprOps fig8CapPred y) : ExprOps fig8CapPred
      (Computational.Proofs.ReductionDsl.Fig8Atomic.optPtEqExpr ℓ Pt C Dh encPt encT lam x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fig8_exprOps_lPubOf_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ wireSaltCtT) (hc : ExprOps fig8CapPred cV) :
    ExprOps fig8CapPred
      (Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr ℓ Pt C Dh encPt encT lam cV) := by
  dsimp only [Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opPure, ExprOps]
  refine ⟨hc, ⟨rfl, rfl, trivial, ?_, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  show pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true
  simp [pureCodeCapB, compLitK]

private theorem fig8_exprOps_chainGen_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ BV256) (hck : ExprOps fig8CapPred ck) :
    ExprOps fig8CapPred
      (Computational.Proofs.ReductionDsl.Fig8Atomic.chainGenExpr ℓ Pt C Dh encPt encT lam ck) := by
  dsimp only [Computational.Proofs.ReductionDsl.Fig8Atomic.chainGenExpr,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opPure,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opSym, ExprOps]
  refine ⟨hck, ⟨rfl, trivial, ?_, trivial⟩, ⟨rfl, trivial, ?_, trivial⟩⟩
  · show pureCodeCapB (.bytesLit 1 _) = true
    simp [pureCodeCapB, compLitK]
  · show pureCodeCapB (.bytesLit 1 _) = true
    simp [pureCodeCapB, compLitK]

private theorem fig8_exprOps_aeadEnc_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (aeadEncExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [aeadEncExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opSym,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opPtEncPk, ExprOps]
  repeat' first
    | exact fig8_exprOps_pkLit_cap _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fig8_exprOps_aeadDec_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (aeadDecExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [aeadDecExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opSym,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opPtEncPk, ExprOps]
  have hlit8 : fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (.inl (.inl (.bytesLit 8 (List.replicate 8 0#8)))) := by
    show pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true
    simp [pureCodeCapB, compLitK]
  repeat' first
    | exact fig8_exprOps_pkLit_cap _
    | exact fig8_exprOps_optBytesEq_cap _ _ trivial trivial
    | exact hlit8
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fig8_exprOps_appAux_cap {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b)
    (arg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a) (vAux : Var Γ (.prod IdKey IdKey))
    (hf : ExprOps fig8CapPred f) (harg : ExprOps fig8CapPred arg) :
    ExprOps fig8CapPred (appAux ℓ Pt C Dh encPt encT lam f arg vAux) :=
  ⟨harg, (exprOps_renameM f _).2 hf⟩

private theorem fig8_exprOps_unitsPow_cap : ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
      ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k)
  | 0, _ => ⟨trivial, trivial⟩
  | k + 1, _ => ⟨fig8_exprOps_unitsPow_cap k, trivial, trivial⟩

private theorem fig8_exprOps_fsSend_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (fsSendExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fsSendExpr, ExprOps]
  repeat' first
    | exact fig8_exprOps_chainGen_cap _ trivial
    | refine fig8_exprOps_appAux_cap _ _ _ fig8_exprOps_aeadEnc_cap ?_
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fig8_exprOps_fsRecv_cap (B0 B : ℕ) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B) := by
  dsimp only [fsRecvExpr, ExprOps]
  repeat' first
    | exact fig8_exprOps_lPubOf_cap _ trivial
    | exact fig8_exprOps_unitsPow_cap 15
    | exact fig8_exprOps_chainGen_cap _ trivial
    | refine fig8_exprOps_appAux_cap _ _ _ fig8_exprOps_aeadDec_cap ?_
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fig8_exprOps_defaultE_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (defaultEExpr ℓ Pt C Dh encPt encT lam) := by
  refine ⟨trivial, ⟨⟨?_, trivial⟩, ⟨rfl, trivial⟩⟩, ⟨rfl, trivial⟩⟩
  show pureCodeCapB (.bytesLit 32 []) = true
  simp [pureCodeCapB, compLitK]

private theorem fig8_exprOps_eqM_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (eqMExpr ℓ Pt C Dh encPt encT lam) :=
  ⟨⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    fig8_exprOps_optBytesEq_cap _ _ trivial trivial, ⟨rfl, trivial, trivial⟩⟩

private theorem fig8_exprOps_lctEqBody_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (c1 c2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.lctT)
    (hc1 : ExprOps fig8CapPred c1) (hc2 : ExprOps fig8CapPred c2) :
    ExprOps fig8CapPred (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2) :=
  ⟨⟨hc1, hc2⟩, ⟨rfl, hc1, hc2⟩, ⟨rfl, hc1, hc2⟩, ⟨rfl, hc1, hc2⟩⟩

private theorem fig8_exprOps_eqE_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (eqEExpr ℓ Pt C Dh encPt encT lam) :=
  fig8_exprOps_lctEqBody_cap (.fst (.var .zero)) (.snd (.var .zero)) trivial trivial

private theorem fig8_exprOps_smEqCt_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (smEqCtExpr ℓ Pt C Dh encPt encT lam) :=
  ⟨⟨trivial, trivial⟩, fig8_exprOps_optPtEq_cap _ _ trivial trivial,
    fig8_exprOps_lctEqBody_cap _ _ trivial trivial⟩

private theorem fig8_exprOps_smBlank_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (smBlankExpr ℓ Pt C Dh encPt encT lam) :=
  ⟨trivial, rfl, trivial⟩

private theorem exprOps_smOpMacro_cap (o : SMOp) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (smOpMacro ℓ Pt C Dh encPt encT lam o) := by
  cases o with
  | eqMsg => exact fig8_exprOps_eqM_cap
  | eqCt => exact fig8_exprOps_smEqCt_cap
  | blank => exact fig8_exprOps_smBlank_cap
  | _ => trivial

private theorem exprOps_ckaOpMacro_cap (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) := by
  cases o with
  | ckaInitA => exact ⟨rfl, trivial, rfl, trivial⟩
  | ckaInitB => trivial
  | ckaSend =>
      exact ⟨trivial, ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial, trivial⟩,
        ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial⟩⟩
  | ckaReceive => exact ⟨trivial, ⟨trivial, rfl, trivial⟩, ⟨trivial, rfl, trivial, trivial⟩⟩
  | prngInit => trivial
  | prngUp => exact ⟨rfl, rfl, trivial⟩
  | fsInitSender => exact ⟨trivial, trivial⟩
  | fsInitReceiver => exact ⟨trivial, trivial, trivial⟩
  | fsSend => exact fig8_exprOps_fsSend_cap
  | fsReceive B => exact fig8_exprOps_fsRecv_cap B0 B
  | eqT | eqI => exact ⟨rfl, trivial⟩
  | eqM => exact fig8_exprOps_eqM_cap
  | eqE => exact fig8_exprOps_eqE_cap
  | lamI => exact ⟨rfl, trivial⟩
  | defaultE => exact fig8_exprOps_defaultE_cap

private theorem exprOps_ckaOpMacro_compilers_cap [SampleableType Pt]
    (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesCompilers.ckaOpMacro
        ℓ Pt C Dh encPt encT idOf lam B0 o) := by
  cases o with
  | ckaInitA => exact ⟨rfl, trivial, rfl, trivial⟩
  | ckaInitB => trivial
  | ckaSend =>
      exact ⟨trivial, ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial, trivial⟩,
        ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial⟩⟩
  | ckaReceive => exact ⟨trivial, ⟨trivial, rfl, trivial⟩, ⟨trivial, rfl, trivial, trivial⟩⟩
  | prngInit => trivial
  | prngUp => exact ⟨rfl, rfl, trivial⟩
  | fsInitSender => exact ⟨trivial, trivial⟩
  | fsInitReceiver => exact ⟨trivial, trivial, trivial⟩
  | fsSend => exact fig8_exprOps_fsSend_cap
  | fsReceive B => exact fig8_exprOps_fsRecv_cap B0 B
  | eqT | eqI => exact ⟨rfl, trivial⟩
  | eqM => exact fig8_exprOps_eqM_cap
  | eqE => exact fig8_exprOps_eqE_cap
  | lamI => exact ⟨rfl, trivial⟩
  | defaultE => exact fig8_exprOps_defaultE_cap

private theorem exprOps_fig8SplitIn_cap (idOf : Party → IdentityKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) :=
  ⟨trivial, fig8_exprOps_idKeyLit_cap _, fig8_exprOps_idKeyLit_cap _⟩

private theorem exprOps_fig8SplitIn_adapters_cap (idOf : Party → IdentityKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) :=
  ⟨trivial, fig8_exprOps_idKeyLit_cap _, fig8_exprOps_idKeyLit_cap _⟩

private theorem exprOps_fig8AdaptQDF_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptQDF, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | trivial

private theorem exprOps_fig8AdaptQDF_adapters_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQDF
        ℓ Pt C Dh encPt encT lam) := by
  dsimp only [Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQDF, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | trivial

private theorem exprOps_fig8AdaptRDF_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptRDF, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | trivial

private theorem exprOps_fig8AdaptRDF_adapters_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptRDF
        ℓ Pt C Dh encPt encT lam) := by
  dsimp only [Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptRDF, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | trivial

section SingleAndMultiCompilers

variable [SampleableType Pt]

omit [SampleableType Pt] in
private theorem exprOps_initHybSessStExpr_cap (idOf : Party → IdentityKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam) :=
  exprOps_liftFsExpr_cap _ (exprOps_compilePureExpr _ (fs_exprOps_hybOpMacro_cap idOf) _)

private theorem compOps_slotOtccaImpl_cap (idOf : Party → IdentityKey) (nf : Bool) (qSim : ℕ) (g : OTCCATag) :
    CompOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (slotOtccaImpl ℓ Pt C Dh encPt encT idOf lam nf qSim g) := by
  cases g <;>
    exact ⟨⟨trivial, trivial⟩, (compOps_renameM _ _).2
        (compOps_liftNoQuerySlotComp_cap .none .none (by trivial) (by trivial) _
          (compOps_compilePureComp _ (fs_exprOps_swOpMacro_cap idOf)
            (compOps_slotSwSamp_cap idOf) (fun g' => by cases g' <;> trivial) _)),
      trivial, trivial, trivial, trivial⟩

private theorem compOps_liftSlotHybStep_cap (idOf : Party → IdentityKey)
    {qTy rTy : Ty (atomicSig ℓ Pt)} (nf : Bool) (qSim : ℕ)
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt)))
    (hc : CompOps fsCapPred c) :
    CompOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (liftSlotHybStep ℓ Pt C Dh encPt encT idOf lam nf qSim c) :=
  ⟨compOps_substQueryComp (fun s _ e he => compOps_liftBaseSamp_cap s e he)
      (compOps_slotOtccaImpl_cap idOf nf qSim) (.snd (.var (.succ .zero)))
      (fun ⦃_⦄ v => by
        cases v with
        | zero => trivial
        | succ w => cases w with | zero => trivial | succ w' => nomatch w')
      (by trivial) _ (compOps_liftFsSlotComp_cap c hc),
    trivial, trivial, trivial⟩

private theorem compOps_ensureSessInit_cap {sTy : Ty (atomicSig ℓ Pt)}
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    (hInit : CompOps fig8CapPred mkInit) : CompOps fig8CapPred (ensureSessInit ℓ Pt C Dh encPt encT lam mkInit) :=
  ⟨trivial, (compOps_renameM mkInit _).2 hInit, trivial⟩

omit [SampleableType Pt] in
private theorem exprOps_mapRrWithPub_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    {optRrE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.fsRrT PlainT))}
    {pubE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ lpubT}
    (h1 : ExprOps fig8CapPred optRrE) (h2 : ExprOps fig8CapPred pubE) :
    ExprOps fig8CapPred (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam optRrE pubE) :=
  ⟨h1, trivial, trivial, trivial, trivial, trivial, trivial,
    exprOps_exprWk1 (exprOps_exprWk1 (exprOps_exprWk1 h2)), trivial⟩

private theorem compOps_runLazyPubSess_cap {sTy : Ty (atomicSig ℓ Pt)}
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    {trS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod ReductionDsl.fig8PubAdT PlainT, sTy] (.prod (.opt ReductionDsl.lctT) sTy)}
    {chS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod ReductionDsl.fig8PubAdT (.prod PlainT PlainT), sTy]
      (.prod (.opt ReductionDsl.lctT) sTy)}
    {csS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt ReductionDsl.fsSendStT) sTy)}
    {crS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt (.prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT)) sTy)}
    {dlS ijS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod ReductionDsl.fig8PubAdT ReductionDsl.lctT, sTy]
      (.prod (.opt (ReductionDsl.fsRrT PlainT)) sTy)}
    (hInit : CompOps fig8CapPred mkInit) (htr : CompOps fig8CapPred trS) (hch : CompOps fig8CapPred chS)
    (hcs : CompOps fig8CapPred csS) (hcr : CompOps fig8CapPred crS)
    (hdl : CompOps fig8CapPred dlS) (hij : CompOps fig8CapPred ijS) (g : FSAEADTag) :
    CompOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g) := by
  have hens : ∀ {Δ} (ξ : ∀ ⦃u⦄, Var [.opt sTy] u → Var Δ u),
      CompOps fig8CapPred ((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).renameM ξ) :=
    fun ξ => (compOps_renameM _ ξ).2 (compOps_ensureSessInit_cap hInit)
  cases g with
  | tr =>
      exact ⟨trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM trS _).2 htr,
        trivial, trivial, trivial⟩
  | ch =>
      exact ⟨trivial, hens _, ⟨⟨trivial, trivial⟩, trivial, trivial⟩,
        (compOps_renameM chS _).2 hch, trivial, trivial, trivial⟩
  | cs =>
      exact ⟨trivial, hens _, (compOps_renameM csS _).2 hcs, trivial, trivial, trivial⟩
  | cr =>
      exact ⟨trivial, hens _, (compOps_renameM crS _).2 hcr, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  | dl =>
      exact ⟨exprOps_liftFsExpr_cap _ (fs_exprOps_lPubOf_cap _ trivial), ⟨trivial, trivial⟩,
        trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM dlS _).2 hdl,
        trivial, exprOps_mapRrWithPub_cap trivial trivial, trivial, trivial⟩
  | ij =>
      exact ⟨exprOps_liftFsExpr_cap _ (fs_exprOps_lPubOf_cap _ trivial), ⟨⟨trivial, trivial, trivial⟩, trivial⟩,
        trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM ijS _).2 hij,
        trivial, exprOps_mapRrWithPub_cap trivial trivial, trivial, trivial⟩

private theorem compOps_routerQueryMacro_cap (idOf : Party → IdentityKey)
    (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    CompOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR g) := by
  have hPrgComp : ∀ {Γ t} (c : Comp _ _ Γ t), CompOps fig8CapPred
        (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
          (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) c)) :=
    fun c => compOps_liftFsCoinComp_cap _
      (compOps_compilePureComp _ (fs_exprOps_hybOpMacro_cap idOf)
        (compOps_prgZeroSamp_cap idOf) (fun g' => nomatch g') c)
  have hMultiPure : ∀ {Γ t} (c : Comp _ _ Γ t), CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c) :=
    fun c => compOps_compilePureComp _ (fs_exprOps_hybOpMacro_cap idOf)
      (compOps_multiSamp_cap idOf) (fun g' => by cases g' <;> trivial) c
  have hInitR : CompOps fig8CapPred (initRealSessComp ℓ Pt C Dh encPt encT idOf lam) :=
    ⟨trivial, exprOps_initHybSessStExpr_cap idOf⟩
  have hCrR : CompOps fig8CapPred (realCrStep ℓ Pt C Dh encPt encT lam) := ⟨trivial, trivial⟩
  have hInitS : CompOps fig8CapPred (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam) :=
    ⟨trivial, exprOps_initHybSessStExpr_cap idOf, trivial, trivial⟩
  have hCrS : CompOps fig8CapPred (slotCrStep ℓ Pt C Dh encPt encT lam) := ⟨trivial, trivial⟩
  have hRealTr : ∀ jPos mSlot, CompOps fig8CapPred
      (realTrStep ℓ Pt C Dh encPt encT idOf lam jPos mSlot) := fun _ _ => hPrgComp _
  have hRealCh : ∀ jPos mSlot, CompOps fig8CapPred
      (realChStep ℓ Pt C Dh encPt encT idOf lam jPos mSlot) := fun _ _ => hPrgComp _
  have hRealCs : ∀ (qSim : ℕ), CompOps fig8CapPred
      (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la) := fun _ => hPrgComp _
  have hRealDl : ∀ qSim jPos mSlot, CompOps fig8CapPred
      (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPos mSlot la) := fun _ _ _ => hPrgComp _
  have hRealIj : ∀ qSim jPos mSlot, CompOps fig8CapPred
      (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPos mSlot la) := fun _ _ _ => hPrgComp _
  have hSlotTr : ∀ qSim N, CompOps fig8CapPred
      (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N) :=
    fun qSim _ => compOps_liftSlotHybStep_cap idOf stage qSim _ (hMultiPure _)
  have hSlotCh : ∀ qSim N, CompOps fig8CapPred
      (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N) :=
    fun qSim _ => compOps_liftSlotHybStep_cap idOf stage qSim _ (hMultiPure _)
  have hSlotCs : ∀ qSim, CompOps fig8CapPred
      (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la) := fun qSim =>
    ⟨trivial, (compOps_renameM _ _).2 (hRealCs qSim), trivial, trivial, trivial⟩
  have hSlotDl : ∀ qSim N, CompOps fig8CapPred
      (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) :=
    fun qSim _ => compOps_liftSlotHybStep_cap idOf stage qSim _ (hMultiPure _)
  have hSlotIj : ∀ qSim N, CompOps fig8CapPred
      (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) :=
    fun qSim _ => compOps_liftSlotHybStep_cap idOf stage qSim _ (hMultiPure _)
  have hRealStep : ∀ jPosR mSlotR qSim g₀, CompOps fig8CapPred (runLazyPubSess ℓ Pt C Dh encPt encT lam
        (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
        (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
        (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
        (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la)
        (realCrStep ℓ Pt C Dh encPt encT lam)
        (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la)
        (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la) g₀) :=
    fun jPosR mSlotR qSim g₀ =>
      compOps_runLazyPubSess_cap hInitR (hRealTr jPosR mSlotR) (hRealCh jPosR mSlotR)
        (hRealCs qSim) hCrR (hRealDl qSim jPosR mSlotR) (hRealIj qSim jPosR mSlotR) g₀
  have hSlotStep : ∀ qSim N g₀, CompOps fig8CapPred (runLazyPubSess ℓ Pt C Dh encPt encT lam
        (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam)
        (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
        (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
        (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la)
        (slotCrStep ℓ Pt C Dh encPt encT lam)
        (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
        (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) g₀) :=
    fun qSim N g₀ =>
      compOps_runLazyPubSess_cap hInitS (hSlotTr qSim N) (hSlotCh qSim N) (hSlotCs qSim)
        hCrS (hSlotDl qSim N) (hSlotIj qSim N) g₀
  unfold routerQueryMacro
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ?_, ?_⟩
  · cases stage
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hSlotStep _ _ _),
        trivial, trivial, ⟨trivial, trivial, trivial⟩⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hRealStep _ _ _ _),
        trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  · cases stage
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hRealStep _ _ _ _),
        trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hSlotStep _ _ _),
        trivial, trivial, ⟨trivial, trivial, trivial⟩⟩

private theorem redOps_compileSmDFAtomic_cap (idOf : Party → IdentityKey) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R exprOps_smOpMacro_cap (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQDF_cap exprOps_fig8AdaptRDF_cap
      trivial trivial)
    trivial trivial trivial

private theorem redOps_compileCkaDFAtomic_cap (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_cap idOf B0) (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQDF_cap exprOps_fig8AdaptRDF_cap
      trivial trivial)
    trivial trivial trivial

private theorem redOps_compilePrngDFAtomic_cap (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_cap idOf B0) (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQDF_cap exprOps_fig8AdaptRDF_cap
      trivial trivial)
    trivial trivial trivial

private theorem redOps_compileFsDFAtomic_cap (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_cap idOf B0) (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQDF_cap exprOps_fig8AdaptRDF_cap
      trivial trivial)
    trivial trivial trivial

private theorem redOps_compileFsMultiDFAtomic_cap (idOf : Party → IdentityKey)
    (stage la : Bool) (j qep qR B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) := by
  unfold compileFsMultiDFAtomic
  split_ifs
  · exact redOps_substQueryRed _ _ _ _
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      (fun _ _ _ he => he)
      (compOps_routerQueryMacro_cap idOf stage la j qR)
      (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_compilers_cap idOf B0) (fun s => by cases s <;> trivial)
        (fun g => by cases g <;> trivial)
        (exprOps_fig8SplitIn_adapters_cap idOf) trivial
        exprOps_fig8AdaptQDF_adapters_cap exprOps_fig8AdaptRDF_adapters_cap trivial trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

end SingleAndMultiCompilers

end Fig8CodeCapMacroOps

section ConcreteCodeCapRedOps

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private theorem redOps_redFSAuthDFCasePaperMulti_cap {ℓ : ℕ} {C : Crypto}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    (idOf : Party → IdentityKey) {lam : Pt} (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL t) := by
  dsimp only [redFSAuthDFCasePaperMultiAtomicProg, redFSAuthDFShiftedDir2PaperMultiAtomicProg,
    redFSAuthDFShiftedPaperMultiAtomicProg,
    redFSAuthDFPaperMultiAtomicProg,
    dummyFsStage2AtomicProg]
  split_ifs <;> first
    | exact redOps_compileFsMultiDFAtomic_cap (Pt := Pt) idOf stage la _ _ _ _ _
    | exact redOps_compileFsDFAtomic_cap (Pt := Pt) idOf 0 _

private theorem redOps_redFSAuthDFPaperMultiBucket_cap {ℓ : ℕ} {C : Crypto}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    (idOf : Party → IdentityKey) {lam : Pt} (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (par : Bool) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL
        par) := by
  dsimp only [redFSAuthDFPaperMultiBucketAtomicProg, dummyFsStage2AtomicProg]
  split_ifs <;> first
    | exact redOps_compileFsMultiDFAtomic_cap (Pt := Pt) idOf stage la _ _ _ _ _
    | exact redOps_compileFsDFAtomic_cap (Pt := Pt) idOf 0 _

private theorem redOps_redPRNGAuthDFPaperBucketHybrid_cap {ℓ : ℕ} {C : Crypto}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    (idOf : Party → IdentityKey) {lam : Pt} (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      (redPRNGAuthDFPaperBucketHybridAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par t) := by
  dsimp only [redPRNGAuthDFPaperBucketHybridAtomicProg, dummyPrngStage2AtomicProg]
  split_ifs <;> exact redOps_compilePrngDFAtomic_cap (Pt := Pt) idOf _ _

private theorem clamped_challSimDF_capOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_compileSmDFAtomic_cap (Pt := Pt) _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_compileSmDFAtomic_cap (Pt := Pt) _ _

private theorem clamped_B_cka_capOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_compileCkaDFAtomic_cap (Pt := Pt) _ _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs
    · exact redOps_compileCkaDFAtomic_cap (Pt := Pt) _ _ _
    · exact redOps_dummyFig8SmDFRed ℓ C Dh encPt encT lam _ _

private theorem clamped_B_prng_capOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_compilePrngDFAtomic_cap (Pt := Pt) _ _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs
    · exact redOps_compilePrngDFAtomic_cap (Pt := Pt) _ _ _
    · exact redOps_dummyFig8SmDFRed ℓ C Dh encPt encT lam _ _

private theorem clamped_B_fs_capOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_redFSAuthDFCasePaperMulti_cap (Pt := Pt) _ stage la j _ q _ tL t
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampDFFsRed]
    split_ifs
    · exact redOps_redFSAuthDFCasePaperMulti_cap (Pt := Pt) _ stage la j _ q _ tL t
    · exact redOps_dummyFig8SmDFRed ℓ C Dh encPt encT lam _ _

private theorem clamped_B_cka_u_capOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_compileCkaDFAtomic_cap (Pt := Pt) _ _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact redOps_compileCkaDFAtomic_cap (Pt := Pt) _ _ _
    · exact redOps_dummyFig8SmDFRed ℓ C Dh encPt encT lam _ _

private theorem clamped_B_prng_u_capOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u tL par t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_redPRNGAuthDFPaperBucketHybrid_cap (Pt := Pt) _ _ q tL par t
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact redOps_redPRNGAuthDFPaperBucketHybrid_cap (Pt := Pt) _ _ q tL par t
    · exact redOps_dummyFig8SmDFRed ℓ C Dh encPt encT lam _ _

private theorem clamped_B_fs_u_capOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u stage la j tL par t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [v1SessionRedsPaper, dummyFsStage2AtomicProg]
    split_ifs
    · exact redOps_redFSAuthDFPaperMultiBucket_cap (Pt := Pt) _ stage la _ _ q _ tL par
    · exact redOps_compileFsDFAtomic_cap (Pt := Pt) _ 0 _
  · dsimp only [clampSessionCostedReductions]
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [v1SessionRedsPaper, dummyFsStage2AtomicProg]
      split_ifs
      · exact redOps_redFSAuthDFPaperMultiBucket_cap (Pt := Pt) _ stage la _ _ q _ tL par
      · exact redOps_compileFsDFAtomic_cap (Pt := Pt) _ 0 _
    · exact redOps_dummyFig8SmDFRed ℓ C Dh encPt encT lam _ _

private theorem dynBFs_capOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  refine redOps_elimDynRed_of_inst (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) ?_ ?_ defaultIdKey defaultIdKey ?_
  · rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩
  · intro _ _ _ h
    exact h.2
  · rw [dynBFsExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL t]
    exact clamped_B_fs_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q stage la j tL t

private theorem dynBFsU_capOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) : RedOps (fun o => fig8CodeCapOpB o = true)
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
  refine redOps_elimDynRed_of_inst (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) ?_ ?_ defaultIdKey defaultIdKey ?_
  · rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩
  · intro _ _ _ h
    exact h.2
  · rw [dynBFsUExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL par t]
    exact clamped_B_fs_u_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q stage la j tL par t

end ConcreteCodeCapRedOps

/-! ### §3.2 Cost-Light `sessPureOpWK`, `compOpW ≤ W₀ * compNodes`, and Lifted `RedOps` -/

/-- Cost-light `.op` wide-bit bound (`6922 + 2 * cost`) lifted along `.inl` to `atomicSessionOps`. -/
@[expose] def sessPureOpWK (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) (fun _ => 0))
    (fun _ => 0)) (fun _ => 0)) (fun _ => 0)


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {S : Sig} {ι : Type} {T : OracleSpec ι}
  {I : Iface S T}

local notation "sSig" => atomicSig ℓ Pt

private theorem sessPureExtCode_extWOp_K {w N : ℕ} [BitCodec Pt]
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (hw : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (sessPureOpWK ℓ Pt) (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (compEMF_extWOp_K ℓ Pt w hw hN hwN))))

private theorem exprOpW_le_mul_nodes {O : Ops S} {opW : O.Op → ℕ} {W₀ : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprOps (fun o => opW o ≤ W₀) e → exprOpW opW e ≤ W₀ * exprNodes e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => Nat.zero_le _
  | _, _, .op _ a, h => by
      have ho := h.1
      have ih := exprOpW_le_mul_nodes a h.2
      dsimp only [exprOpW, exprNodes]
      rw [Nat.mul_add, Nat.mul_one]
      omega
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => by
      have ih := exprOpW_le_mul_nodes a h
      dsimp only [exprOpW, exprNodes]
      rw [Nat.mul_add]
      omega
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h
  | _, _, .eqN a b, h | _, _, .and a b, h | _, _, .pair a b, h
  | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h
  | _, _, .tget a b, h | _, _, .letE a b, h => by
      have iha := exprOpW_le_mul_nodes a h.1
      have ihb := exprOpW_le_mul_nodes b h.2
      dsimp only [exprOpW, exprNodes]
      rw [Nat.mul_add, Nat.mul_add]
      omega
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h
  | _, _, .caseSum a b c, h | _, _, .foldrB _ a b c, h
  | _, _, .tset a b c, h => by
      have iha := exprOpW_le_mul_nodes a h.1
      have ihb := exprOpW_le_mul_nodes b h.2.1
      have ihc := exprOpW_le_mul_nodes c h.2.2
      dsimp only [exprOpW, exprNodes]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega

private theorem compOpW_le_mul_nodes {O : Ops S}
 {opW : O.Op → ℕ} {W₀ : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => opW o ≤ W₀) c → compOpW opW c ≤ W₀ * compNodes c
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => by
      have ih := exprOpW_le_mul_nodes e h
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add]
      omega
  | _, _, .bind c k, h => by
      have ihc := compOpW_le_mul_nodes c h.1
      have ihk := compOpW_le_mul_nodes k h.2
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add]
      omega
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h
  | _, _, .caseSum b c d, h => by
      have ihb := exprOpW_le_mul_nodes b h.1
      have ihc := compOpW_le_mul_nodes c h.2.1
      have ihd := compOpW_le_mul_nodes d h.2.2
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h
  | _, _, .anyM _ e body, h | _, _, .mapM _ e body, h => by
      have ihe := exprOpW_le_mul_nodes e h.1
      have ihb := compOpW_le_mul_nodes body h.2
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add]
      omega
  | _, _, .consumeFirstM _ l p mk, h => by
      have ihl := exprOpW_le_mul_nodes l h.1
      have ihp := compOpW_le_mul_nodes p h.2.1
      have ihmk := exprOpW_le_mul_nodes mk h.2.2
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
  | _, _, .foldM _ l z f, h => by
      have ihl := exprOpW_le_mul_nodes l h.1
      have ihz := exprOpW_le_mul_nodes z h.2.1
      have ihf := compOpW_le_mul_nodes f h.2.2
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega

private theorem exprOps_inlOps_vac {O₁ O₂ : Ops S} {P : O₁.Op → Prop}
 {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      ExprOps P e → ExprOps Q (e.inlOps (O₂ := O₂))
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => ⟨hPQ o h.1, exprOps_inlOps_vac hPQ a h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprOps_inlOps_vac hPQ a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h =>
      ⟨exprOps_inlOps_vac hPQ a h.1, exprOps_inlOps_vac hPQ b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h =>
      ⟨exprOps_inlOps_vac hPQ a h.1, exprOps_inlOps_vac hPQ b h.2.1, exprOps_inlOps_vac hPQ c h.2.2⟩

private theorem exprOps_inrOps_vac {O₁ O₂ : Ops S} {P : O₂.Op → Prop}
 {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inr o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₂ Γ t),
      ExprOps P e → ExprOps Q (e.inrOps (O₁ := O₁))
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => ⟨hPQ o h.1, exprOps_inrOps_vac hPQ a h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprOps_inrOps_vac hPQ a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h =>
      ⟨exprOps_inrOps_vac hPQ a h.1, exprOps_inrOps_vac hPQ b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h =>
      ⟨exprOps_inrOps_vac hPQ a h.1, exprOps_inrOps_vac hPQ b h.2.1, exprOps_inrOps_vac hPQ c h.2.2⟩

private theorem opQ_map_inl_ops {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
 {P : (Ops.sum O₁ O₂).Op → Prop} {o : O₁.Op} :
    ∀ (opt : Option (OpQ O₁ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).isSome = true),
      ExprOps (fun x => P (.inl x)) ((opt.get h).post) →
      ExprOps P (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).get hm).post)
  | some _, _, _, hp => exprOps_inlOps_vac (fun _ hx => hx) _ hp

private theorem opQ_map_inr_ops {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
 {P : (Ops.sum O₁ O₂).Op → Prop} {o : O₂.Op} :
    ∀ (opt : Option (OpQ O₂ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).isSome = true),
      ExprOps (fun x => P (.inr x)) ((opt.get h).post) →
      ExprOps P (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).get hm).post)
  | some _, _, _, hp => exprOps_inrOps_vac (fun _ hx => hx) _ hp

private theorem opQTbl_sum_tblPostOps {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
 {P : (Ops.sum O₁ O₂).Op → Prop} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
 (h₁ : TblPostOps (fun o => P (.inl o)) t₁) (h₂ : TblPostOps (fun o => P (.inr o)) t₂) :
    TblPostOps P (OpQTbl.sum t₁ t₂)
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by simpa [OpQTbl.sum] using h
      exact opQ_map_inl_ops (t₁ o) ho h (h₁ o ho)
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by simpa [OpQTbl.sum] using h
      exact opQ_map_inr_ops (t₂ o) ho h (h₂ o ho)

private theorem sessTbl_tblPostOps_any
 {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (P : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop) :
    TblPostOps P (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) :=
  opQTbl_sum_tblPostOps _ _
    (opQTbl_sum_tblPostOps _ _ (opQTbl_sum_tblPostOps _ _ (opQTbl_sum_tblPostOps _ _ (fun _ h => nomatch h)
          (opQTbl_sum_tblPostOps _ _ (fun o _ => by cases o; trivial) (fun o _ => by cases o <;> trivial)))
        (fun o _ => by cases o <;> trivial))
      (opQTbl_sum_tblPostOps _ _ (fun o _ => by cases o; trivial) (fun o _ => by cases o <;> trivial)))
    (fun o _ => by cases o <;> trivial)

private theorem exprOps_inlOpsE_local {O₁ O₂ : Ops S} {P : O₁.Op → Prop}
 {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      ExprOps P e → ExprOps Q (inlOpsE (O₂ := O₂) e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => ⟨hPQ o h.1, exprOps_inlOpsE_local hPQ a h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprOps_inlOpsE_local hPQ a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h =>
      ⟨exprOps_inlOpsE_local hPQ a h.1, exprOps_inlOpsE_local hPQ b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h =>
      ⟨exprOps_inlOpsE_local hPQ a h.1, exprOps_inlOpsE_local hPQ b h.2.1, exprOps_inlOpsE_local hPQ c h.2.2⟩

private theorem compOps_inlOpsC_local {O₁ O₂ : Ops S}
 {P : O₁.Op → Prop} {Q : (Ops.sum O₁ O₂).Op → Prop}
 (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      CompOps P c → CompOps Q (inlOpsC (O₂ := O₂) c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h =>
      exprOps_inlOpsE_local hPQ e h
  | _, _, .bind c k, h => ⟨compOps_inlOpsC_local hPQ c h.1, compOps_inlOpsC_local hPQ k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_inlOpsE_local hPQ b h.1, compOps_inlOpsC_local hPQ c h.2.1, compOps_inlOpsC_local hPQ d h.2.2⟩
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h =>
      ⟨exprOps_inlOpsE_local hPQ e h.1, compOps_inlOpsC_local hPQ body h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_inlOpsE_local hPQ l h.1, compOps_inlOpsC_local hPQ p h.2.1, exprOps_inlOpsE_local hPQ mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_inlOpsE_local hPQ l h.1, exprOps_inlOpsE_local hPQ z h.2.1, compOps_inlOpsC_local hPQ f h.2.2⟩

omit [DecidableEq Pt] [Zero Pt] in
private theorem compOps_dropSamplePtC_local [SampleableType Pt]
 {O : Ops (sSig)} {J : Iface (sSig) T}
 {P : O.Op → Prop} :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨compOps_dropSamplePtC_local c h.1 hc.1, compOps_dropSamplePtC_local k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨hc.1, compOps_dropSamplePtC_local c h.1 hc.2.1, compOps_dropSamplePtC_local d h.2 hc.2.2⟩
  | _, _, .iter _ _ b, h, hc | _, _, .findM _ _ b, h, hc | _, _, .anyM _ _ b, h, hc
  | _, _, .mapM _ _ b, h, hc =>
      ⟨hc.1, compOps_dropSamplePtC_local b h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc =>
      ⟨hc.1, compOps_dropSamplePtC_local p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ fn, h, hc =>
      ⟨hc.1, hc.2.1, compOps_dropSamplePtC_local fn h hc.2.2⟩

end AutoVars


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]

local notation "sSig" => atomicSig ℓ Pt

omit [BitCodec Pt] in
private theorem reSamp_liftFig8_opWK_le [DecidableEq Pt]
 [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
 {ιW : Type} {W : OracleSpec ιW}
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {I : Iface (sSig) (unifSpec + W)}
 (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (sSig) G}
 {rIn aIn aOut out : Ty (sSig)}
 {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
 G Cd rIn aIn aOut out}
 (hOps : RedOps (fun o => fig8CodeCapOpB o = true) R₀) :
    RedOps
      (fun o => sessPureOpWK ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) o ≤ 160000)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))) := by
  let P_sess : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    fun o => sessPureOpWK ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o ≤ 160000
  have hStep : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
      (hNS : noSamp isSamplePt (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c))) = true),
      CompOps (fun o => fig8CodeCapOpB o = true) c →
      CompOps P_sess
        (reSampC f (dropSamplePtC
          (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ hNS)) := by
    intro Γ t c hNS hc
    refine (compOps_reSampC f P_sess _).2 (compOps_dropSamplePtC_local _ hNS ?_)
    refine compOps_liftC (sessTbl_tblPostOps_any _ C K Dh encPt encT decT lam P_sess) _
      (CompOps.mono (fun _ hx => Or.inr hx) _ ?_)
    refine compOps_inlOpsC_local (P := fun o => P_sess (.inl o)) (fun _ hx => hx) _ ?_
    refine compOps_inlOpsC_local (fun o ho => ?_) c hc
    rcases o with (p | _) | _
    · have hp := pureCodeCapB_cost_le (Pt := Pt) hℓ ho
      change 6922 + 2 * (atomicPureOps ℓ Pt).cost p ≤ 160000
      omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  exact ⟨hStep R₀.init _ hOps.1, hStep R₀.handle _ hOps.2.1, hStep R₀.finish _ hOps.2.2⟩

/-! ### §3.3 `CodecSmall` & `cP = 4300` for `dynFig8SmCodecCode`, plus `Fig8BaseQCCaps` -/

private theorem dynFig8SmDFCodecCode_des_cases {tD tS : ℕ}
 (hw0 : 0 < w) (t : Ty (sSig)) :
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    (t = .unit ∧ cc.des t = Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
        (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial) ∨
    (t = .bool ∧ cc.des t = Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
        (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial) ∨
    (t = dynInTy .unit ∧ cc.des t = Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
        (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ∧
      cc.desLen t =
        phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) ∨
    (cc.des t = fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw0 ∧
      cc.desLen t = fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw0) := by
  intro cc
  cases t with
  | unit => exact Or.inl ⟨rfl, rfl, rfl⟩
  | bool => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | prod a b =>
      cases a with
      | prod a1 a2 =>
          cases a1 with
          | base s1 =>
              cases s1 with
              | idKey =>
                  cases a2 with
                  | base s2 =>
                      cases s2 with
                      | idKey =>
                          cases b with
                          | unit => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                          | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                      | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                  | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem dynFig8SmDFCodecCode_small {tD tS N : ℕ}
 (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS) N := by
  refine ⟨fun t o ho => ?_, (fig8SmDFCodecCode_small (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN).2⟩
  rcases dynFig8SmDFCodecCode_des_cases (tD := tD) (tS := tS) hw0 t with
      ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨hd, hl⟩
  · rw [hd]; rw [hl] at ho
    exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
  · rw [hd]; rw [hl] at ho
    exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
  · rw [hd]; rw [hl] at ho
    exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
  · rw [hd]; rw [hl] at ho
    exact sp_fig8SmDFQDesCode hw0 hwN h512 hPtN hℓN o ho

private theorem dynFig8SmDFCodecCode_desLen_le {tD tS : ℕ}
 (hw0 : 0 < w) (t : Ty (sSig)) :
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).desLen t ≤ 3600 := by
  rcases dynFig8SmDFCodecCode_des_cases (tD := tD) (tS := tS) hw0 t with
      ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hl⟩
  · refine hl.le.trans
      ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .unit trivial)).le.trans ?_)
    dsimp only [sLayPtPlainLen]
    omega
  · refine hl.le.trans
      ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .bool trivial)).le.trans ?_)
    dsimp only [sLayPtPlainLen]
    omega
  · refine hl.le.trans
      ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 (dynInTy .unit)
          ⟨⟨trivial, trivial⟩, trivial⟩)).le.trans ?_)
    dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]
    omega
  · rw [hl]
    exact fig8SmDFDesLen_le (ℓ := ℓ) (Pt := Pt) hw0 (.sum .unit .unit)

private theorem dynFig8SmDFCodecCode_serLen_le {tD tS : ℕ}
 (hw0 : 0 < w) (t : Ty (sSig)) :
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).serLen t ≤ 2000 :=
  fig8SmSerLen_le (ℓ := ℓ) (Pt := Pt) (w := w) t

end AutoVars

/-- Bundled `QueryW (2 ^ 192)`, `QueryL 4225` (on `clampQueryCode sessSmallTag qc`), and
`QueryR 32` hypotheses on `qc : QueryCode (sessBaseIface …)`. -/
structure Fig8BaseQCCaps {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) : Prop where
  qW : QueryW (2 ^ 192)
    (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) qc)
  qL : QueryL 4225
    (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (clampQueryCode sessSmallTag qc))
  qR : QueryR 32
    (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) qc)

private theorem sessOpAnsCap_le_192 {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (o : SessOp) : sessOpAnsCap ℓ o ≤ 2 ^ 192 := by
  have h1 := sessOpAnsCap_le_primCap ℓ o
  have h2 : 18 * 10 ^ 6 + 2 ^ 23 ≤ 2 ^ 192 := by norm_num
  omega

private theorem fig8_hWidth_consequences {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) : dynFig8FB ℓ n ≤ 2 ^ 192 ∧ dynFig8HB ℓ n ≤ 2 ^ 192 ∧
    (∀ g₀, fsAnsCap ℓ q n g₀ ≤ 2 ^ 192) ∧ (∀ g₀, fig8AnsCap ℓ q n g₀ ≤ 2 ^ 192) := by
  have hfit : Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q < 2 ^ w := fig8_hWidth hWin hℓ hW
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have htot : Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le hfit hw2).le
  have hHB_hmax : fig8HB ℓ n ≤ Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q := by
    unfold Hmax; exact Nat.le_add_right _ _
  have hHB : dynFig8HB ℓ n ≤ 2 ^ 192 := by
    change fig8HB ℓ n ≤ 2 ^ 192
    exact (hHB_hmax.trans (Nat.le_add_right _ _)).trans htot
  have hFB : dynFig8FB ℓ n ≤ 2 ^ 192 := by
    change fig8FB ℓ n ≤ 2 ^ 192
    exact (Nat.le_add_right (fig8FB ℓ n) (2 ^ 36)).trans hHB
  have hQM : sessQueryMaxF8 ℓ n ≤ fig8HB ℓ n := by
    dsimp only [fig8HB, fig8FB]
    exact (Nat.le_add_right _ 64).trans (Nat.le_add_right _ _)
  have hTS : 48 * ℓ + 2 ^ 28 * (q + 2) ≤ fig8TS ℓ w n q := by
    dsimp only [fig8TS, fig8StepTS]
    have hk : 0 < 2 * (9 * w + 160) := Nat.mul_pos (by decide) (Nat.add_pos_right (9 * w) (by decide))
    exact (Nat.le_mul_of_pos_left (48 * ℓ + 2 ^ 28 * (q + 2)) hk).trans
      ((Nat.le_add_left _ (192 * n)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2048)))
  have hBound : sessQueryMaxF8 ℓ n + (48 * ℓ + 2 ^ 28 * (q + 2)) ≤ 2 ^ 192 :=
    (Nat.add_le_add hQM hTS).trans ((Nat.add_le_add_right hHB_hmax _).trans htot)
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  refine ⟨hFB, hHB, fun g₀ => ?_, fun g₀ => ?_⟩
  · refine le_trans ?_ hBound
    clear hWin hW hfit hw2 htot hHB_hmax hHB hFB hQM hTS hBound
    cases g₀ <;> dsimp only [fsAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega
  · refine le_trans ?_ hBound
    clear hWin hW hfit hw2 htot hHB_hmax hHB hFB hQM hTS hBound
    cases g₀ <;> dsimp only [fig8AnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

private theorem outerDF_hWidth_consequences {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) : outerFB ℓ n ≤ 2 ^ 192 ∧ outerHB ℓ n ≤ 2 ^ 192 ∧
    (∀ g₀, fig8DFAnsCap ℓ q n g₀ ≤ 2 ^ 192) := by
  have hfit := outerDF_hWidth (qep := qep) hWin hℓ hW
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have htot : Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le hfit hw2).le
  have hD : outerDFDelta ℓ n q ≤ (q + 2) * outerDFDelta ℓ n q := Nat.le_mul_of_pos_left _ (by omega)
  have hHD : outerHB ℓ n + outerDFDelta ℓ n q ≤ 2 ^ 192 := by unfold Hmax at htot; omega
  have hDl : 4096 * ℓ + 35 * (2 ^ 40 * (q + 2)) ≤ outerDFDelta ℓ n q := by
    dsimp only [outerDFDelta, outerDFTD, outerPhaseCostCap]; omega
  have hHB : outerHB ℓ n ≤ 2 ^ 192 := le_trans (Nat.le_add_right _ _) hHD
  refine ⟨le_trans (by dsimp only [outerHB]; omega) hHB, hHB, fun g₀ => ?_⟩
  have hBound : sessQueryMaxF8 ℓ n + (4096 * ℓ + 35 * (2 ^ 40 * (q + 2))) ≤ 2 ^ 192 := by
    have h1 : sessQueryMaxF8 ℓ n ≤ outerHB ℓ n := by dsimp only [outerHB, outerFB]; omega
    exact (Nat.add_le_add h1 hDl).trans hHD
  refine le_trans ?_ hBound
  clear hWin hW hfit hw2 htot hD hHD hDl hHB hBound
  cases g₀ <;> dsimp only [fig8DFAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

private theorem ckaOpCapQC_caps {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) : Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
        ckaPrngAnsCap) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  let capAt (g : (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  let capFor (g : (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)).Tag) : ℕ :=
    match g with
    | .inr (.inr _) => ckaPrngAnsCap
    | _ => capAt g
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g
    dsimp only [capAt]
    cases sessOpOfBaseTag g with
    | none => exact Nat.zero_le _
    | some o => exact sessOpAnsCap_le_192 hℓ o
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := by
    intro g
    rcases g with g₁ | (g₂ | _)
    · exact hcapAt (.inl g₁)
    · exact hcapAt (.inr (.inl g₂))
    · change 2048 ≤ 2 ^ 192; norm_num
  have hEq : ∀ g, (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap).gQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).gQ g ∧
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap).lQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).lQ g ∧
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap).rQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).rQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · obtain ⟨hg, hl, hr⟩ := hEq g
    have hBase := (ckaSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      hw0 hwN h512 hPtN hℓN (hcapFor g)).primW g
    dsimp only [reSampQC] at hBase ⊢
    rw [hg, hl, hr]
    exact hBase
  · obtain ⟨_, hl, _⟩ := hEq g
    have hBase := (ckaSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hBase ⊢
    rw [hl]
    exact hBase
  · obtain ⟨_, _, hr⟩ := hEq g
    have hBase := (ckaSessQueryCode_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 (by decide : 3 ≤ 32)).req_le g
    dsimp only [reSampQC] at hBase ⊢
    rw [hr]
    exact hBase

private theorem prngQC_caps {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) : Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  let capAt (g : (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  let capFor (g : (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)).Tag) : ℕ :=
    match g with
    | .inr (.inr _) => ckaPrngAnsCap
    | _ => capAt g
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g
    dsimp only [capAt]
    cases sessOpOfBaseTag g with
    | none => exact Nat.zero_le _
    | some o => exact sessOpAnsCap_le_192 hℓ o
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := by
    intro g
    rcases g with g₁ | (g₂ | _)
    · exact hcapAt (.inl g₁)
    · exact hcapAt (.inr (.inl g₂))
    · change 2048 ≤ 2 ^ 192; norm_num
  have hEq : ∀ g, (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).gQ g =
        (prngSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).gQ g ∧
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).lQ g =
        (prngSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).lQ g ∧
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).rQ g =
        (prngSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).rQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · obtain ⟨hg, hl, hr⟩ := hEq g
    have hBase := (prngSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      hw0 hwN h512 hPtN hℓN (hcapFor g)).primW g
    dsimp only [reSampQC] at hBase ⊢
    rw [hg, hl, hr]
    exact hBase
  · obtain ⟨_, hl, _⟩ := hEq g
    have hBase := (prngSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hBase ⊢
    rw [hl]
    exact hBase
  · obtain ⟨_, _, hr⟩ := hEq g
    have hBase := (prngSessQueryCode_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 (by decide : 3 ≤ 32)).req_le g
    dsimp only [reSampQC] at hBase ⊢
    rw [hr]
    exact hBase

private theorem fsQC_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) : Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  have hfsCap : fsCapNat ≤ 2 ^ 192 := by dsimp only [fsCapNat]; norm_num
  obtain ⟨_, _, hfsAns, _⟩ := fig8_hWidth_consequences hWin hℓ hW
  let capAt (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g
    dsimp only [capAt]
    cases sessOpOfBaseTag g with
    | none => exact Nat.zero_le _
    | some o => exact sessOpAnsCap_le_192 hℓ o
  have hEq : ∀ g, (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q).gQ g =
        (fsSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capAt g) (fsAnsCap ℓ q n) fsCapNat).gQ g ∧
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q).lQ g =
        (fsSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capAt g) (fsAnsCap ℓ q n) fsCapNat).lQ g ∧
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q).rQ g =
        (fsSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capAt g) (fsAnsCap ℓ q n) fsCapNat).rQ g :=
    fun _ => ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · obtain ⟨hg, hl, hr⟩ := hEq g
    have hBase := (fsSessQueryCode_tight_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      hw0 hwN h512 hPtN hℓN (hcapAt g) hfsAns hfsCap).primW g
    dsimp only [reSampQC] at hBase ⊢
    rw [hg, hl, hr]
    exact hBase
  · obtain ⟨_, hl, _⟩ := hEq g
    have hBase := (fsSessQueryCode_tight_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (capPrim := capAt g) (capTag := fsAnsCap ℓ q n) (capNat := fsCapNat) hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hBase ⊢
    rw [hl]
    exact hBase
  · obtain ⟨_, _, hr⟩ := hEq g
    have hBase := (fsSessQueryCode_tight_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (capPrim := capAt g) (capTag := fsAnsCap ℓ q n) (capNat := fsCapNat)
      hw0 (by decide : 3 ≤ 32)).req_le g
    dsimp only [reSampQC] at hBase ⊢
    rw [hr]
    exact hBase

open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (dfChalQC) in
private theorem dfChalQC_tight_fields {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (capTag : ReductionDsl.SMTagDF → ℕ) (capNat : ℕ)
    (g₀ : ReductionDsl.SMTagDF) : (SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).gQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).gQ g₀ ∧
      (SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).lQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).lQ g₀ ∧
      (SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).rQ g₀ := by
  cases g₀ <;> exact ⟨rfl, rfl, rfl⟩

section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {S : Sig} {ι : Type}
  {T : OracleSpec ι} {I : Iface S T}

local notation "sSig" => atomicSig ℓ Pt

open Computational.Proofs.WordRAM.Session.SessOpAnsCap (mkSessQueryCodeOfChal_opCap) in
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeOfChal_cap) in
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessQueryCodeOfChal) in
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (dfSessQueryCode) in
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (dfSessQueryCode_queryW
  dfSessQueryCode_queryL) in
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCode_opCap_queryR) in
private theorem dfQC_caps {w n qep q : ℕ} [BitCodec Pt] [Inhabited Pt]
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
        (fig8DFAnsCap ℓ q n) fig8CapNat) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  obtain ⟨_, _, hdfAns⟩ := outerDF_hWidth_consequences (qep := qep) hWin hℓ hW
  let capAt (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  let capFor (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag) : ℕ :=
    match g with
    | .inr (.inr g₀) => fig8DFAnsCap ℓ q n g₀
    | _ => capAt g
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g
    dsimp only [capAt]
    cases sessOpOfBaseTag g with
    | none => exact Nat.zero_le _
    | some o => exact sessOpAnsCap_le_192 hℓ o
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := by
    intro g
    rcases g with g₁ | (g₂ | g₀)
    · exact hcapAt (.inl g₁)
    · exact hcapAt (.inr (.inl g₂))
    · exact hdfAns g₀
  have hEq : ∀ g,
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
          fig8CapNat).gQ g =
        (dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g) fig8CapNat).gQ g ∧
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
          fig8CapNat).lQ g =
        (dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g) fig8CapNat).lQ g ∧
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
          fig8CapNat).rQ g =
        (dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g) fig8CapNat).rQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact ⟨rfl, rfl, rfl⟩
    · have hc := dfChalQC_tight_fields (ℓ := ℓ) (Pt := Pt) hw0 (fig8DFAnsCap ℓ q n)
        fig8CapNat g₀
      dsimp only [dfSessQueryCode_opCap, mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap,
        dfSessQueryCode, mkSessQueryCodeOfChal]
      exact hc
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ?_⟩
  · obtain ⟨hg, hl, hr⟩ := hEq g
    have hBase := (dfSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      hw0 hwN h512 hPtN hℓN (hcapFor g) hf8Cap).primW g
    dsimp only [reSampQC] at hBase ⊢
    rw [hg, hl, hr]
    exact hBase
  · obtain ⟨_, hl, _⟩ := hEq g
    have hBase := (dfSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) (capNat := fig8CapNat)
      hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hBase ⊢
    rw [hl]
    exact hBase
  · exact dfSessQueryCode_opCap_queryR hw0 le_rfl _ _

/-! ### §3.4 Sum-of-3-Phases `compNodes` (`≤ 32 * (fig8SrcNodes + 9)`) & `compLitW` (`≤ 12 * fig8SrcNodes`) -/

private theorem exprLitW_renameM {O : Ops S} {Γ Δ : List (Ty S)}
 (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∀ {t : Ty S} (e : Expr O Γ t), exprLitW (e.renameM ξ) = exprLitW e
  | _, .var _ | _, .unit | _, .bool _ | _, .nat _ | _, .none | _, .nil => rfl
  | _, .op _ a | _, .mulK _ a | _, .divK _ a | _, .modK _ a | _, .not a | _, .fst a
  | _, .snd a | _, .inl a | _, .inr a | _, .some a | _, .len a | _, .tconst a => by
      simp only [Expr.renameM, exprLitW, exprLitW_renameM _ a]
  | _, .add a b | _, .sub a b | _, .lt a b | _, .eqN a b | _, .and a b | _, .pair a b
  | _, .cons a b | _, .take a b | _, .appendL _ a b | _, .findB _ a b | _, .anyB _ a b
  | _, .mapB _ a b | _, .tget a b | _, .letE a b => by
      simp only [Expr.renameM, exprLitW, exprLitW_renameM _ a, exprLitW_renameM _ b]
  | _, .ite a b c | _, .caseOpt a b c | _, .caseSum a b c | _, .foldrB _ a b c
  | _, .tset a b c => by
      simp only [Expr.renameM, exprLitW, exprLitW_renameM _ a, exprLitW_renameM _ b, exprLitW_renameM _ c]

private theorem compLitW_renameM {O : Ops S}
 {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∀ {t : Ty S} (c : Comp O I Γ t), compLitW (c.renameM ξ) = compLitW c
  | _, .ret e | _, .sample _ e | _, .query _ e => exprLitW_renameM ξ e
  | _, .bind c k => by simp only [Comp.renameM, compLitW, compLitW_renameM _ c, compLitW_renameM _ k]
  | _, .ite b c d | _, .caseOpt b c d | _, .caseSum b c d => by
      simp only [Comp.renameM, compLitW, exprLitW_renameM _ b, compLitW_renameM _ c, compLitW_renameM _ d]
  | _, .iter _ e body | _, .findM _ e body | _, .anyM _ e body | _, .mapM _ e body => by
      simp only [Comp.renameM, compLitW, exprLitW_renameM _ e, compLitW_renameM _ body]
  | _, .consumeFirstM _ l p mk => by
      simp only [Comp.renameM, compLitW, exprLitW_renameM _ l, compLitW_renameM _ p, exprLitW_renameM _ mk]
  | _, .foldM _ l z f => by
      simp only [Comp.renameM, compLitW, exprLitW_renameM _ l, exprLitW_renameM _ z, compLitW_renameM _ f]

private theorem exprLitW_inlOps {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
 (e : Expr O₁ Γ t) : exprLitW (e.inlOps (O₂ := O₂)) = exprLitW e := by
  induction e with
  | op _ _ ih => exact ih
  | _ => simp only [Expr.inlOps, exprLitW, *]

private theorem exprLitW_inrOps {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
 (e : Expr O₂ Γ t) : exprLitW (e.inrOps (O₁ := O₁)) = exprLitW e := by
  induction e with
  | op _ _ ih => exact ih
  | _ => simp only [Expr.inrOps, exprLitW, *]

private theorem exprLitW_inlOpsE {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
 (e : Expr O₁ Γ t) : exprLitW (inlOpsE (O₂ := O₂) e) = exprLitW e := by
  induction e with
  | op _ _ ih => exact ih
  | _ => simp only [inlOpsE, exprLitW, *]

private theorem compLitW_inlOpsC {O₁ O₂ : Ops S}
 {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) :
    compLitW (inlOpsC (O₂ := O₂) c) = compLitW c := by
  induction c <;> simp only [inlOpsC, compLitW, exprLitW_inlOpsE, *]

private theorem compLitW_reSampC {O : Ops S}
 (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compLitW (reSampC f c) = compLitW c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | _ => simp only [reSampC, compLitW, *]

omit [DecidableEq Pt] [Zero Pt] in
private theorem compLitW_dropSamplePtC
 {O : Ops (sSig)} {J : Iface (sSig) T} :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      compLitW (dropSamplePtC c h) = compLitW c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h => by
      simp only [noSamp, Bool.and_eq_true] at h
      simp only [dropSamplePtC, compLitW, compLitW_dropSamplePtC c h.1, compLitW_dropSamplePtC k h.2]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      simp only [noSamp, Bool.and_eq_true] at h
      simp only [dropSamplePtC, compLitW, compLitW_dropSamplePtC c h.1, compLitW_dropSamplePtC d h.2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h => by
      simp only [dropSamplePtC, compLitW, compLitW_dropSamplePtC b h]
  | _, _, .consumeFirstM _ _ p _, h => by
      simp only [dropSamplePtC, compLitW, compLitW_dropSamplePtC p h]
  | _, _, .foldM _ _ _ fn, h => by
      simp only [dropSamplePtC, compLitW, compLitW_dropSamplePtC fn h]

private theorem opQ_map_inl_litW {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
 {o : O₁.Op} :
    ∀ (opt : Option (OpQ O₁ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).isSome = true),
      exprLitW (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).get hm).post) =
        exprLitW ((opt.get h).post)
  | some _, _, _ => exprLitW_inlOps _

private theorem opQ_map_inr_litW {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
 {o : O₂.Op} :
    ∀ (opt : Option (OpQ O₂ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).isSome = true),
      exprLitW (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).get hm).post) =
        exprLitW ((opt.get h).post)
  | some _, _, _ => exprLitW_inrOps _

private theorem opQTbl_sum_post_litW_zero {O₁ O₂ : Ops S} {ι' : Type}
 {T' : OracleSpec ι'} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
 (h₁ : ∀ o (h : (t₁ o).isSome = true), exprLitW (((t₁ o).get h).post) = 0)
 (h₂ : ∀ o (h : (t₂ o).isSome = true), exprLitW (((t₂ o).get h).post) = 0) :
    ∀ (o : (Ops.sum O₁ O₂).Op) (h : (OpQTbl.sum t₁ t₂ o).isSome = true),
      exprLitW (((OpQTbl.sum t₁ t₂ o).get h).post) = 0
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by simpa [OpQTbl.sum] using h
      exact (opQ_map_inl_litW (t₁ o) ho h).trans (h₁ o ho)
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by simpa [OpQTbl.sum] using h
      exact (opQ_map_inr_litW (t₂ o) ho h).trans (h₂ o ho)

omit [SampleableType Pt] in
private theorem sessTbl_post_litW_zero
 {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprLitW (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) = 0 :=
  opQTbl_sum_post_litW_zero _ _
    (opQTbl_sum_post_litW_zero _ _ (opQTbl_sum_post_litW_zero _ _ (opQTbl_sum_post_litW_zero _ _
          (fun _ h => nomatch h)
          (opQTbl_sum_post_litW_zero _ _ (fun o _ => by cases o; rfl) (fun o _ => by cases o <;> rfl)))
        (fun o _ => by cases o <;> rfl))
      (opQTbl_sum_post_litW_zero _ _ (fun o _ => by cases o; rfl) (fun o _ => by cases o <;> rfl)))
    (fun o _ => by cases o <;> rfl)

private theorem compLitW_guardQ_le {O : Ops S} {ι₀ : Type} {T₀ : OracleSpec ι₀}
 {I' : Iface S T₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
 {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t) :
    compLitW (guardQ tbl e c) ≤ max (exprLitW e) (compLitW c) := by
  unfold guardQ
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

end AutoVars

private theorem compLitW_liftE_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), exprLitW (((tbl o).get h).post) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compLitW (liftE I Emb tbl stbl e) ≤ 2 * exprLitW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => by
      simp [liftE, compLitW, exprLitW]
  | Γ, _, .op o a => by
      have iha := compLitW_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      split_ifs with h
      · have hp : exprLitW (((tbl o).get h).postE Γ) = 0 :=
          (exprLitW_renameM _ (((tbl o).get h).post)).trans (hpost o h)
        dsimp only [compLitW, exprLitW]
        exact (Nat.add_le_add iha (Nat.add_le_add le_rfl hp.le)).trans (by omega)
      · refine (compLitW_guardQ_le tbl (.op o a) _).trans ?_
        simp only [compLitW, exprLitW]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      have iha := compLitW_liftE_le I Emb tbl stbl hpost a
      refine (compLitW_guardQ_le tbl _ _).trans ?_; simp only [compLitW, exprLitW]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => by
      have iha := compLitW_liftE_le I Emb tbl stbl hpost a
      have ihb := compLitW_liftE_le I Emb tbl stbl hpost b
      refine (compLitW_guardQ_le tbl _ _).trans ?_
      simp only [Comp.wk1, compLitW_renameM, compLitW, exprLitW]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      have iha := compLitW_liftE_le I Emb tbl stbl hpost a
      have ihb := compLitW_liftE_le I Emb tbl stbl hpost b
      have ihc := compLitW_liftE_le I Emb tbl stbl hpost c
      refine (compLitW_guardQ_le tbl _ _).trans ?_
      simp only [Comp.wk1, Comp.wk2, compLitW_renameM, compLitW, exprLitW]; omega

private theorem compLitW_liftC_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), exprLitW (((tbl o).get h).post) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compLitW (liftC I Emb tbl stbl c) ≤ 3 * compLitW c
  | _, _, .ret e => by
      have he := compLitW_liftE_le I Emb tbl stbl hpost e; simp only [liftC, compLitW]; omega
  | _, _, .bind c k => by
      have ihc := compLitW_liftC_le I Emb tbl stbl hpost c
      have ihk := compLitW_liftC_le I Emb tbl stbl hpost k; simp only [liftC, compLitW]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := compLitW_liftE_le I Emb tbl stbl hpost b
      have ihc := compLitW_liftC_le I Emb tbl stbl hpost c
      have ihd := compLitW_liftC_le I Emb tbl stbl hpost d
      dsimp only [liftC]
      split_ifs <;> simp only [Comp.wk1, compLitW_renameM, compLitW, exprLitW] <;> omega
  | _, _, .sample s e => by
      have he := compLitW_liftE_le I Emb tbl stbl hpost e
      simp only [liftC]
      by_cases hs : (stbl s).isSome = true <;> by_cases hq : qFree tbl e = true
      · simp only [hs, ↓reduceDIte, hq, ↓reduceIte, compLitW]; dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim]; omega
      · simp only [hs, ↓reduceDIte, hq, Bool.false_eq_true, ↓reduceIte, compLitW, exprLitW]; omega
      · simp only [hs, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte, compLitW]; dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim]; omega
      · simp only [hs, Bool.false_eq_true, ↓reduceDIte, hq, Bool.false_eq_true, ↓reduceIte, compLitW, exprLitW]; omega
  | _, _, .query g e => by
      have he := compLitW_liftE_le I Emb tbl stbl hpost e
      simp only [liftC]; by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, compLitW]; dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, compLitW, exprLitW]; omega
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body => by
      have he := compLitW_liftE_le I Emb tbl stbl hpost e
      have ihb := compLitW_liftC_le I Emb tbl stbl hpost body
      dsimp only [liftC]
      split_ifs <;> simp only [compLitW_renameM, compLitW, exprLitW] <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := compLitW_liftE_le I Emb tbl stbl hpost l
      have ihp := compLitW_liftC_le I Emb tbl stbl hpost p
      have hmk := compLitW_liftE_le I Emb tbl stbl hpost mk
      dsimp only [liftC]
      split_ifs <;> simp only [compLitW_renameM, compLitW, exprLitW] <;> omega
  | _, _, .foldM _ l z fn => by
      have hl := compLitW_liftE_le I Emb tbl stbl hpost l
      have hz := compLitW_liftE_le I Emb tbl stbl hpost z
      have ihf := compLitW_liftC_le I Emb tbl stbl hpost fn
      dsimp only [liftC]
      split_ifs <;> simp only [Comp.wk1, compLitW_renameM, compLitW, exprLitW] <;> omega

private theorem dslExprSize_le_size {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), dslExprSize e ≤ e.size
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op _ a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      have iha := dslExprSize_le_size a
      dsimp only [dslExprSize, Expr.size]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      have iha := dslExprSize_le_size a
      have ihb := dslExprSize_le_size b
      dsimp only [dslExprSize, Expr.size]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      have iha := dslExprSize_le_size a
      have ihb := dslExprSize_le_size b
      have ihc := dslExprSize_le_size c
      dsimp only [dslExprSize, Expr.size]; omega


section AutoVars

variable {ℓ : ℕ} {Pt : Type} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

local notation "sSig" => atomicSig ℓ Pt

private theorem dslCompSize_le_size
 :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), dslCompSize c ≤ c.size
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      have ihe := dslExprSize_le_size e
      dsimp only [dslCompSize, Comp.size]; omega
  | _, _, .bind c k => by
      have ihc := dslCompSize_le_size c
      have ihk := dslCompSize_le_size k
      dsimp only [dslCompSize, Comp.size]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have ihb := dslExprSize_le_size b
      have ihc := dslCompSize_le_size c
      have ihd := dslCompSize_le_size d
      dsimp only [dslCompSize, Comp.size]; omega
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body => by
      have ihe := dslExprSize_le_size e
      have ihb := dslCompSize_le_size body
      dsimp only [dslCompSize, Comp.size]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have ihl := dslExprSize_le_size l
      have ihp := dslCompSize_le_size p
      have ihmk := dslExprSize_le_size mk
      dsimp only [dslCompSize, Comp.size]; omega
  | _, _, .foldM _ l z f => by
      have ihl := dslExprSize_le_size l
      have ihz := dslExprSize_le_size z
      have ihf := dslCompSize_le_size f
      dsimp only [dslCompSize, Comp.size]; omega

private theorem compLitW_le_four_size
 {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compLitW c ≤ 4 * c.size := by
  have h1 := compLitW_le c
  have h2 := compSize_le_two_dslCompSize c
  have h3 := dslCompSize_le_size c
  omega

private theorem compNodes_renameM_local
 {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∀ {t : Ty S} (c : Comp O I Γ t), compNodes (c.renameM ξ) = compNodes c
  | _, .ret e | _, .sample _ e | _, .query _ e => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM ξ e]
  | _, .bind c k => by
      simp only [Comp.renameM, compNodes, compNodes_renameM_local _ c, compNodes_renameM_local _ k]
  | _, .ite b c d | _, .caseOpt b c d | _, .caseSum b c d => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM ξ b, compNodes_renameM_local _ c,
        compNodes_renameM_local _ d]
  | _, .iter _ e body | _, .findM _ e body | _, .anyM _ e body | _, .mapM _ e body => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM ξ e, compNodes_renameM_local _ body]
  | _, .consumeFirstM _ l p mk => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM ξ l, compNodes_renameM_local _ p,
        exprNodes_renameM (liftRen ξ) mk]
  | _, .foldM _ l z f => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM ξ l, exprNodes_renameM ξ z,
        compNodes_renameM_local _ f]

private theorem compNodes_dynPureAuxInit_le
 {O₂ : Ops (sSig)} {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (sSig) T₂}
 {t : Ty (sSig)} (c : Comp O₂ I₂ [.unit] t) :
    compNodes (dynPureAuxInit c) ≤ compNodes c + 9 := by
  cases c with
  | bind c₁ tail =>
      cases c₁ with
      | ret e₁ =>
          dsimp only [dynPureAuxInit]
          unfold dynPureAuxBind
          split
          · simp only [compNodes, exprNodes, Expr.v0, compNodes_renameM_local]
            omega
          · simp only [compNodes, exprNodes, Expr.v0, compNodes_renameM_local]
            omega
      | _ =>
          simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, compNodes_renameM_local]
          omega
  | _ =>
      simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, compNodes_renameM_local]
      omega

private theorem compLitW_dynPureAuxInit_le
 {O₂ : Ops (sSig)} {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (sSig) T₂}
 {t : Ty (sSig)} (c : Comp O₂ I₂ [.unit] t) :
    compLitW (dynPureAuxInit c) ≤ compLitW c := by
  cases c with
  | bind c₁ tail =>
      cases c₁ with
      | ret e₁ =>
          dsimp only [dynPureAuxInit]
          unfold dynPureAuxBind
          split
          · simp only [compLitW, exprLitW, Expr.v0, compLitW_renameM]
            omega
          · simp only [compLitW, exprLitW, Expr.v0, compLitW_renameM]
            omega
      | _ =>
          simp only [dynPureAuxInit, compLitW, exprLitW, Expr.v0, compLitW_renameM]
          omega
  | _ =>
      simp only [dynPureAuxInit, compLitW, exprLitW, Expr.v0, compLitW_renameM]
      omega

private theorem gRedBounded_src_sums {w n qep q qep' : ℕ}
 (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 {κ : Type}
 {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
 {R : CostedReduction O I G Cd rIn aIn aOut out} {wT : I.Tag → ℕ} {wS : I.smp.Samp → ℕ}
 {qOut : ℕ} (h : GRedBounded R wT wS q qOut (ratchetCostBudget q qep')) :
    compNodes R.init + compNodes R.handle + compNodes R.finish ≤ fig8SrcNodes ∧
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 4 * fig8SrcNodes := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have hr := ratchetCostBudget_le_sessionRAMTimeMax_of_le (ℓ := ℓ) (n := n) (q := q) hle
  have hb : bits (ratchetCostBudget q qep') ≤ 192 :=
    (bits_le_of_lt_two_pow (pos_of_ramWordWindow hWin) (by omega)).trans hWin.2
  have hs := h.2.1
  simp only [CostedReduction.size, reductionSizeBudget] at hs
  have hnI := Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_le_size R.init
  have hnH := Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_le_size R.handle
  have hnF := Computational.Proofs.WordRAM.Session.SpkSessQuery.compNodes_le_size R.finish
  have hlI := compLitW_le_four_size R.init
  have hlH := compLitW_le_four_size R.handle
  have hlF := compLitW_le_four_size R.finish
  dsimp only [fig8SrcNodes]
  exact ⟨by omega, by omega⟩

end AutoVars

private theorem dynFig8SingleRed_lifted_sums {ℓ w n qep q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded R_stat wT wS q qOut (ratchetCostBudget q qep')) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_stat)))
    compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
    compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤
      12 * fig8SrcNodes := by
  intro hw0 f R_re
  obtain ⟨hnSum, hlSum⟩ := gRedBounded_src_sums hle hWin hW hB
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W) hw0
    (dynFig8SingleRed R_stat)
  have hInitN := compNodes_dynPureAuxInit_le R_stat.init
  have hLitStep : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
      (h : noSamp isSamplePt (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c))) = true),
      compLitW (reSampC f (dropSamplePtC
        (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ h)) ≤ 3 * compLitW c := by
    intro Γ t c h
    rw [compLitW_reSampC]
    refine le_of_eq_of_le (compLitW_dropSamplePtC _ h) ?_
    exact (compLitW_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans
      (by rw [compLitW_inlOpsC, compLitW_inlOpsC])
  have hLI : compLitW R_re.init ≤ 3 * compLitW R_stat.init :=
    (hLitStep _ _).trans (Nat.mul_le_mul_left 3 (compLitW_dynPureAuxInit_le R_stat.init))
  have hLH : compLitW R_re.handle ≤ 3 * compLitW R_stat.handle := hLitStep _ _
  have hLF : compLitW R_re.finish ≤ 3 * compLitW R_stat.finish := hLitStep _ _
  dsimp only [R_re, f, dynFig8SingleRed, mkInitOnlyDynRed] at hNI hNH hNF hLI hLH hLF ⊢
  exact ⟨by omega, by omega⟩

section ElimDynSums


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} {S : Sig}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

private theorem exprNodes_mkPure_fig8
 {Γ : List (Ty (sSig))} (p : AtomicPureOp)
 (e : Expr (aFig8Ops) Γ ((atomicPureOps ℓ Pt).dom p)) :
    exprNodes ((pureOpLiftFig8 ℓ Pt C Dh encPt encT lam).mkPure p e) = 1 + exprNodes e :=
  rfl

private theorem exprLitW_mkPure_fig8
 {Γ : List (Ty (sSig))} (p : AtomicPureOp)
 (e : Expr (aFig8Ops) Γ ((atomicPureOps ℓ Pt).dom p)) :
    exprLitW ((pureOpLiftFig8 ℓ Pt C Dh encPt encT lam).mkPure p e) = exprLitW e :=
  rfl

private theorem exprNodes_elimDynExpr_le
 (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (e : Expr (dynExtOps (aFig8Ops)) Γ t),
      exprNodes (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) ≤
        9 * exprNodes (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => by
      simp [elimDynExpr, instDynExpr, exprNodes]
  | _, _, .op (Sum.inl _) a => by
      have iha := exprNodes_elimDynExpr_le idA idB a
      simp only [elimDynExpr, instDynExpr, exprNodes]; omega
  | _, _, .op (Sum.inr (.idKey isB)) a => by
      have iha := exprNodes_elimDynExpr_le idA idB a
      cases isB <;>
        (simp only [elimDynExpr, instDynExpr, exprNodes_mkPure_fig8, exprNodes, ↓reduceIte, Bool.false_eq_true]
         omega)
  | _, _, .op (Sum.inr (.lIds66 odd)) a => by
      have iha := exprNodes_elimDynExpr_le idA idB a
      cases odd <;>
        (simp only [elimDynExpr, instDynExpr, exprNodes_mkPure_fig8, exprNodes, ↓reduceIte, Bool.false_eq_true]
         dsimp only [pureOpLiftFig8] at iha
         dsimp only [pureOpLiftFig8, exprNodes]
         omega)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      have iha := exprNodes_elimDynExpr_le idA idB a
      simp only [elimDynExpr, instDynExpr, exprNodes]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      have iha := exprNodes_elimDynExpr_le idA idB a
      have ihb := exprNodes_elimDynExpr_le idA idB b
      simp only [elimDynExpr, instDynExpr, exprNodes]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      have iha := exprNodes_elimDynExpr_le idA idB a
      have ihb := exprNodes_elimDynExpr_le idA idB b
      have ihc := exprNodes_elimDynExpr_le idA idB c
      simp only [elimDynExpr, instDynExpr, exprNodes]; omega

private theorem exprLitW_elimDynExpr_eq
 (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (e : Expr (dynExtOps (aFig8Ops)) Γ t),
      exprLitW (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) =
        exprLitW (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op (Sum.inl _) a => by
      simp only [elimDynExpr, instDynExpr, exprLitW, exprLitW_elimDynExpr_eq idA idB a]
  | _, _, .op (Sum.inr (.idKey isB)) a => by
      have iha := exprLitW_elimDynExpr_eq idA idB a
      cases isB <;>
        (simp only [elimDynExpr, instDynExpr, exprLitW_mkPure_fig8, exprLitW, ↓reduceIte, Bool.false_eq_true]
         omega)
  | _, _, .op (Sum.inr (.lIds66 odd)) a => by
      have iha := exprLitW_elimDynExpr_eq idA idB a
      cases odd <;>
        (simp only [elimDynExpr, instDynExpr, exprLitW_mkPure_fig8, exprLitW, ↓reduceIte, Bool.false_eq_true]
         dsimp only [pureOpLiftFig8] at iha
         dsimp only [pureOpLiftFig8, exprLitW]
         omega)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      simp only [elimDynExpr, instDynExpr, exprLitW, exprLitW_elimDynExpr_eq idA idB a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      simp only [elimDynExpr, instDynExpr, exprLitW, exprLitW_elimDynExpr_eq idA idB a,
        exprLitW_elimDynExpr_eq idA idB b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      simp only [elimDynExpr, instDynExpr, exprLitW, exprLitW_elimDynExpr_eq idA idB a,
        exprLitW_elimDynExpr_eq idA idB b, exprLitW_elimDynExpr_eq idA idB c]

private theorem compLitW_elimDynComp_eq
 {ι : Type} {T : OracleSpec ι} {I : Iface (sSig) T}
 (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (c : Comp (dynExtOps (aFig8Ops)) I Γ t),
      compLitW (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) =
        compLitW (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c)
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLitW_elimDynExpr_eq idA idB e
  | _, _, .bind c k => by
      simp only [elimDynComp, instDynComp, compLitW, compLitW_elimDynComp_eq idA idB c,
        compLitW_elimDynComp_eq idA idB k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_eq idA idB b,
        compLitW_elimDynComp_eq idA idB c, compLitW_elimDynComp_eq idA idB d]
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body => by
      simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_eq idA idB e,
        compLitW_elimDynComp_eq idA idB body]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_eq idA idB l,
        compLitW_elimDynComp_eq idA idB p, exprLitW_elimDynExpr_eq idA idB mk]
  | _, _, .foldM _ l z f => by
      simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_eq idA idB l,
        exprLitW_elimDynExpr_eq idA idB z, compLitW_elimDynComp_eq idA idB f]

private theorem compNodes_guardQ_le_local {O : Ops S} {ι₀ : Type} {T₀ : OracleSpec ι₀}
 {I' : Iface S T₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
 {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t) :
    compNodes (guardQ tbl e c) ≤ max (1 + exprNodes e) (compNodes c) := by
  unfold guardQ
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem opQ_map_inl_nodes_local {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
 {o : O₁.Op} :
    ∀ (opt : Option (OpQ O₁ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).isSome = true),
      exprNodes (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inlOps _

private theorem opQ_map_inr_nodes_local {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
 {o : O₂.Op} :
    ∀ (opt : Option (OpQ O₂ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).isSome = true),
      exprNodes (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inrOps _

private theorem opQTbl_sum_post_nodes_le4 {O₁ O₂ : Ops S} {ι' : Type}
 {T' : OracleSpec ι'} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
 (h₁ : ∀ o (h : (t₁ o).isSome = true), exprNodes (((t₁ o).get h).post) ≤ 4)
 (h₂ : ∀ o (h : (t₂ o).isSome = true), exprNodes (((t₂ o).get h).post) ≤ 4) :
    ∀ (o : (Ops.sum O₁ O₂).Op) (h : (OpQTbl.sum t₁ t₂ o).isSome = true),
      exprNodes (((OpQTbl.sum t₁ t₂ o).get h).post) ≤ 4
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by simpa [OpQTbl.sum] using h
      exact (opQ_map_inl_nodes_local (t₁ o) ho h).le.trans (h₁ o ho)
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by simpa [OpQTbl.sum] using h
      exact (opQ_map_inr_nodes_local (t₂ o) ho h).le.trans (h₂ o ho)

end AutoVars

private theorem sessTbl_post_nodes_le4 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) ≤ 4 :=
  opQTbl_sum_post_nodes_le4 _ _
    (opQTbl_sum_post_nodes_le4 _ _ (opQTbl_sum_post_nodes_le4 _ _ (opQTbl_sum_post_nodes_le4 _ _
          (fun _ h => nomatch h)
          (opQTbl_sum_post_nodes_le4 _ _
            (fun o _ => by cases o; dsimp only [ptEncTbl, Option.get, exprNodes]; omega)
            (fun _ _ => by dsimp only [symTbl, Option.get, exprNodes]; omega)))
        (fun _ _ => by dsimp only [grpTbl, Option.get, exprNodes]; omega))
      (opQTbl_sum_post_nodes_le4 _ _ (fun o _ => by cases o; dsimp only [ptDecTbl, Option.get, exprNodes]; omega)
        (fun o _ => by cases o <;> (dsimp only [curveTbl, Option.get, exprNodes]; omega))))
    (fun _ _ => by dsimp only [spqrTbl, Option.get, exprNodes]; omega)

private theorem compNodes_liftE_op_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), exprNodes (((tbl o).get h).post) ≤ 4)
    {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)) : compNodes (liftE I Emb tbl stbl (.op o a)) ≤
      max (2 + exprNodes a) (compNodes (liftE I Emb tbl stbl a) + 9) := by
  dsimp only [liftE]
  split_ifs with h
  · have hp : exprNodes (((tbl o).get h).postE Γ) ≤ 4 :=
      (exprNodes_renameM _ (((tbl o).get h).post)).le.trans (hpost o h)
    dsimp only [compNodes, exprNodes]
    exact ((Nat.add_le_add (Nat.add_le_add le_rfl le_rfl)
      (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl hp))).trans (by omega)).trans
      (le_max_right _ _)
  · refine (compNodes_guardQ_le_local tbl (.op o a) _).trans ?_
    simp only [compNodes, exprNodes]
    omega


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} {ιW : Type}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

private theorem compNodes_liftE_elimDynExpr_le
 (W : OracleSpec ιW)
 (K : MlKem)
 (decT : PublicKey → Option Pt)
 (I : Iface (sSig) (unifSpec + W)) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (e : Expr (dynExtOps (aFig8Ops)) Γ t),
      compNodes
        (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
              (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e)))) ≤
        16 * exprNodes (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => by
      simp [elimDynExpr, instDynExpr, inlOpsE, liftE, compNodes, exprNodes]
  | _, _, .op (Sum.inl o) a => by
      have iha := compNodes_liftE_elimDynExpr_le W K decT I idA idB a
      have hexa := exprNodes_elimDynExpr_le idA idB a
      have hpost : ∀ o' (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam o').isSome = true),
          exprNodes (((sessTblL ℓ Pt W C K Dh encPt encT decT lam o').get h).post) ≤ 4 :=
        sessTbl_post_nodes_le4 (TEmbed.primL (sessPrimSpec ℓ Pt) W) C K Dh encPt encT decT lam
      have hinl : exprNodes (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
              (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a))) =
          exprNodes (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a) :=
        (exprNodes_inlOpsE_eq _).trans (exprNodes_inlOpsE_eq _)
      change _ ≤ 16 * (1 + exprNodes (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB a))
      dsimp only [elimDynExpr, inlOpsE]
      refine (compNodes_liftE_op_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) hpost _ _).trans ?_
      exact Nat.max_le.mpr
        ⟨(Nat.add_le_add_left (hinl.le.trans hexa) 2).trans (by omega),
         (Nat.add_le_add_right iha 9).trans (by omega)⟩
  | _, _, .op (Sum.inr (.idKey isB)) a => by
      have iha := compNodes_liftE_elimDynExpr_le W K decT I idA idB a
      have hexa := exprNodes_elimDynExpr_le idA idB a
      have hinl : exprNodes (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
              (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a))) =
          exprNodes (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a) :=
        (exprNodes_inlOpsE_eq _).trans (exprNodes_inlOpsE_eq _)
      cases isB <;>
        (simp only [elimDynExpr, instDynExpr, exprNodes_mkPure_fig8, ↓reduceIte, Bool.false_eq_true]; generalize
           inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
             (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
               (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a)) = ea_l,
           elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a = ea,
           instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB a = ia at iha hexa hinl ⊢
         dsimp only [inlOpsE, liftE]
         refine (compNodes_guardQ_le_local _ _ _).trans ?_
         simp only [guardQ, qFree, ↓reduceIte, compNodes, exprNodes]
         omega)
  | _, _, .op (Sum.inr (.lIds66 odd)) a => by
      have iha := compNodes_liftE_elimDynExpr_le W K decT I idA idB a
      have hexa := exprNodes_elimDynExpr_le idA idB a
      have hinl : exprNodes (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
              (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a))) =
          exprNodes (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a) :=
        (exprNodes_inlOpsE_eq _).trans (exprNodes_inlOpsE_eq _)
      cases odd <;>
        (simp only [elimDynExpr, instDynExpr, exprNodes_mkPure_fig8, ↓reduceIte, Bool.false_eq_true]
         conv_lhs => dsimp only [pureOpLiftFig8, inlOpsE, liftE]
         refine (compNodes_guardQ_le_local _ _ _).trans (Nat.max_le.mpr ⟨?_, ?_⟩)
         · dsimp only [exprNodes]
           exact (Nat.add_le_add_left
             (Nat.add_le_add_right (Nat.add_le_add_left (hinl.le.trans hexa) 1) _) 1).trans
             (by omega)
         · dsimp only [compNodes]
           refine (Nat.add_le_add (Nat.add_le_add_left iha 1) (?_ : _ ≤ 9)).trans (by omega)
           simp only [guardQ, qFree, sessTblL, sessTbl, Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
             Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
             Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
             OpQTbl.sum, Option.map, Option.isSome, Bool.false_eq_true,
             ↓reduceDIte, ↓reduceIte, Bool.not_false, Bool.and_self,
             compNodes, exprNodes]
           omega)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      have iha := compNodes_liftE_elimDynExpr_le W K decT I idA idB a
      have hexa := exprNodes_elimDynExpr_le idA idB a
      dsimp only [elimDynExpr, instDynExpr, inlOpsE, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_
      simp [compNodes, exprNodes, exprNodes_inlOpsE_eq]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => by
      have iha := compNodes_liftE_elimDynExpr_le W K decT I idA idB a
      have ihb := compNodes_liftE_elimDynExpr_le W K decT I idA idB b
      have hexa := exprNodes_elimDynExpr_le idA idB a
      have hexb := exprNodes_elimDynExpr_le idA idB b
      dsimp only [elimDynExpr, instDynExpr, inlOpsE, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_
      simp [Comp.wk1, compNodes_renameM_local, compNodes, exprNodes, exprNodes_inlOpsE_eq]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      have iha := compNodes_liftE_elimDynExpr_le W K decT I idA idB a
      have ihb := compNodes_liftE_elimDynExpr_le W K decT I idA idB b
      have ihc := compNodes_liftE_elimDynExpr_le W K decT I idA idB c
      have hexa := exprNodes_elimDynExpr_le idA idB a
      have hexb := exprNodes_elimDynExpr_le idA idB b
      have hexc := exprNodes_elimDynExpr_le idA idB c
      dsimp only [elimDynExpr, instDynExpr, inlOpsE, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_
      simp [Comp.wk1, Comp.wk2, compNodes_renameM_local, compNodes, exprNodes, exprNodes_inlOpsE_eq]; omega

private theorem compNodes_liftC_elimDynComp_le
 (W : OracleSpec ιW)
 (K : MlKem)
 (decT : PublicKey → Option Pt)
 (I : Iface (sSig) (unifSpec + W)) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (c : Comp (dynExtOps (aFig8Ops)) (withAtomicSmp I) Γ t),
      compNodes
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
              (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c)))) ≤
        32 * compNodes (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c)
  | _, _, .ret e => by
      have he := compNodes_liftE_elimDynExpr_le W K decT I idA idB e
      simp only [elimDynComp, instDynComp, inlOpsC, liftC, compNodes]; omega
  | _, _, .bind c k => by
      have ihc := compNodes_liftC_elimDynComp_le W K decT I idA idB c
      have ihk := compNodes_liftC_elimDynComp_le W K decT I idA idB k
      simp only [elimDynComp, instDynComp, inlOpsC, liftC, compNodes]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := compNodes_liftE_elimDynExpr_le W K decT I idA idB b
      have hexb := exprNodes_elimDynExpr_le idA idB b
      have ihc := compNodes_liftC_elimDynComp_le W K decT I idA idB c
      have ihd := compNodes_liftC_elimDynComp_le W K decT I idA idB d
      dsimp only [elimDynComp, instDynComp, inlOpsC]
      unfold liftC
      split_ifs <;>
        simp [Comp.wk1, compNodes_renameM_local, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;>
        omega
  | _, _, .sample s e => by
      have he := compNodes_liftE_elimDynExpr_le W K decT I idA idB e
      have hexe := exprNodes_elimDynExpr_le idA idB e
      have hinl : exprNodes (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
              (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e))) =
          exprNodes (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) :=
        (exprNodes_inlOpsE_eq _).trans (exprNodes_inlOpsE_eq _)
      let e' := inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
        (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
          (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e))
      let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam
      let stbl := ptStbl ℓ Pt W I
      change compNodes (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl stbl (.sample s e')) ≤
        32 * (1 + exprNodes (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e))
      simp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · rw [dite_eq_left_of_eq_true (eq_true hs)]
        by_cases hq : qFree tbl e' = true
        · simp only [hq, ↓reduceIte, compNodes]
          dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim, e']
          omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          change 1 + compNodes (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              tbl stbl e') + (1 + 1) ≤ _
          dsimp only [tbl, stbl, e']
          omega
      · rw [dite_eq_right_of_eq_false (eq_false hs)]
        by_cases hq : qFree tbl e' = true
        · simp only [hq, ↓reduceIte, compNodes]
          dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim, e']
          omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          change 1 + compNodes (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              tbl stbl e') + (1 + 1) ≤ _
          dsimp only [tbl, stbl, e']
          omega
  | _, _, .query g e => by
      have he := compNodes_liftE_elimDynExpr_le W K decT I idA idB e
      have hexe := exprNodes_elimDynExpr_le idA idB e
      have hinl : exprNodes (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
              (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e))) =
          exprNodes (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) :=
        (exprNodes_inlOpsE_eq _).trans (exprNodes_inlOpsE_eq _)
      let e' := inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
        (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
          (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e))
      let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam
      let stbl := ptStbl ℓ Pt W I
      change compNodes (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl stbl (.query g e')) ≤
        32 * (1 + exprNodes (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e))
      simp only [liftC]
      by_cases hq : qFree tbl e' = true
      · simp only [hq, ↓reduceIte, compNodes]
        dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim, e']
        omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        change 1 + compNodes (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl stbl e') + (1 + 1) ≤ _
        dsimp only [tbl, stbl, e']
        omega
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body
  | _, _, .mapM n e body => by
      have he := compNodes_liftE_elimDynExpr_le W K decT I idA idB e
      have hexe := exprNodes_elimDynExpr_le idA idB e
      have ihb := compNodes_liftC_elimDynComp_le W K decT I idA idB body
      dsimp only [elimDynComp, instDynComp, inlOpsC]
      unfold liftC
      split_ifs <;>
        simp [compNodes_renameM_local, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;> omega
  | _, _, .consumeFirstM K₀ l p mk => by
      have hl := compNodes_liftE_elimDynExpr_le W K decT I idA idB l
      have hexl := exprNodes_elimDynExpr_le idA idB l
      have hmk := compNodes_liftE_elimDynExpr_le W K decT I idA idB mk
      have hexmk := exprNodes_elimDynExpr_le idA idB mk
      have ihp := compNodes_liftC_elimDynComp_le W K decT I idA idB p
      dsimp only [elimDynComp, instDynComp, inlOpsC]
      unfold liftC
      split_ifs <;>
        simp [compNodes_renameM_local, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;> omega
  | _, _, .foldM K₀ l z fn => by
      have hl := compNodes_liftE_elimDynExpr_le W K decT I idA idB l
      have hexl := exprNodes_elimDynExpr_le idA idB l
      have hz := compNodes_liftE_elimDynExpr_le W K decT I idA idB z
      have hexz := exprNodes_elimDynExpr_le idA idB z
      have ihf := compNodes_liftC_elimDynComp_le W K decT I idA idB fn
      dsimp only [elimDynComp, instDynComp, inlOpsC]
      unfold liftC
      split_ifs <;>
        simp [Comp.wk1, compNodes_renameM_local, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;>
        omega

private theorem inlOpsE_renameM_comm {S : Sig} {O₁ O₂ : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O₁ Γ t) :
    inlOpsE (O₂ := O₂) (e.renameM ξ) = (inlOpsE (O₂ := O₂) e).renameM ξ := by
  induction e generalizing Δ with
  | op o a ih => exact congrArg (Expr.op (O := Ops.sum O₁ O₂) (Sum.inl o)) (ih _)
  | _ => simp only [Expr.renameM, inlOpsE, *]

end AutoVars

private theorem inlOpsC_renameM_comm {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O₁ I Γ t) :
    inlOpsC (O₂ := O₂) (c.renameM ξ) = (inlOpsC (O₂ := O₂) c).renameM ξ := by
  induction c generalizing Δ <;> simp only [Comp.renameM, inlOpsC, inlOpsE_renameM_comm, *]

private theorem qFree_renameM_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∀ {t : Ty S} (e : Expr O Γ t), qFree tbl (e.renameM ξ) = qFree tbl e
  | _, .var _ | _, .unit | _, .bool _ | _, .nat _ | _, .none | _, .nil => rfl
  | _, .op o a => by simp only [Expr.renameM, qFree, qFree_renameM_eq tbl _ a]
  | _, .mulK _ a | _, .divK _ a | _, .modK _ a | _, .not a | _, .fst a | _, .snd a
  | _, .inl a | _, .inr a | _, .some a | _, .len a | _, .tconst a =>
      qFree_renameM_eq tbl ξ a
  | _, .add a b | _, .sub a b | _, .lt a b | _, .eqN a b | _, .and a b | _, .pair a b
  | _, .cons a b | _, .take a b | _, .appendL _ a b | _, .findB _ a b | _, .anyB _ a b
  | _, .mapB _ a b | _, .tget a b | _, .letE a b => by
      simp only [Expr.renameM, qFree, qFree_renameM_eq tbl _ a, qFree_renameM_eq tbl _ b]
  | _, .ite a b c | _, .caseOpt a b c | _, .caseSum a b c | _, .foldrB _ a b c
  | _, .tset a b c => by
      simp only [Expr.renameM, qFree, qFree_renameM_eq tbl _ a, qFree_renameM_eq tbl _ b, qFree_renameM_eq tbl _ c]

private theorem compNodes_liftE_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      compNodes (liftE I Emb tbl stbl (e.renameM ξ)) = compNodes (liftE I Emb tbl stbl e)
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | Γ, Δ, ξ, _, .op o a => by
      have iha := compNodes_liftE_renameM I Emb tbl stbl ξ a
      dsimp only [Expr.renameM, liftE]
      split_ifs with h
      · have hp1 : exprNodes (((tbl o).get h).postE Δ) = exprNodes (((tbl o).get h).post) :=
          exprNodes_renameM _ (((tbl o).get h).post)
        have hp2 : exprNodes (((tbl o).get h).postE Γ) = exprNodes (((tbl o).get h).post) :=
          exprNodes_renameM _ (((tbl o).get h).post)
        dsimp only [compNodes, exprNodes]
        exact congrArg₂ (· + ·) (congrArg (1 + ·) iha)
          (congrArg (1 + (1 + 1) + ·) (congrArg (1 + ·) (hp1.trans hp2.symm)))
      · unfold guardQ
        rw [show qFree tbl (.op o (a.renameM ξ)) = qFree tbl (.op o a) from qFree_renameM_eq tbl ξ (.op o a)]
        split_ifs <;> simp_all [compNodes, exprNodes, exprNodes_renameM]
  | _, _, ξ, _, .mulK _ a | _, _, ξ, _, .divK _ a | _, _, ξ, _, .modK _ a | _, _, ξ, _, .not a
  | _, _, ξ, _, .fst a | _, _, ξ, _, .snd a | _, _, ξ, _, .inl a | _, _, ξ, _, .inr a
  | _, _, ξ, _, .some a | _, _, ξ, _, .len a | _, _, ξ, _, .tconst a => by
      have iha := compNodes_liftE_renameM I Emb tbl stbl ξ a
      dsimp only [Expr.renameM, liftE]; unfold guardQ
      simp only [qFree, qFree_renameM_eq tbl ξ a]
      split_ifs <;> simp_all [compNodes, exprNodes, exprNodes_renameM]
  | _, _, ξ, _, .add a b | _, _, ξ, _, .sub a b | _, _, ξ, _, .lt a b | _, _, ξ, _, .eqN a b
  | _, _, ξ, _, .and a b | _, _, ξ, _, .pair a b | _, _, ξ, _, .cons a b | _, _, ξ, _, .take a b
  | _, _, ξ, _, .appendL _ a b | _, _, ξ, _, .tget a b => by
      have iha := compNodes_liftE_renameM I Emb tbl stbl ξ a
      have ihb := compNodes_liftE_renameM I Emb tbl stbl ξ b
      dsimp only [Expr.renameM, liftE]; unfold guardQ
      simp only [qFree, qFree_renameM_eq tbl ξ a, qFree_renameM_eq tbl ξ b]
      by_cases h : (qFree tbl a && qFree tbl b) = true
      · simp only [h, ↓reduceIte, compNodes, exprNodes, exprNodes_renameM]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Comp.wk1, compNodes_renameM_local, compNodes, exprNodes, iha, ihb]
  | _, _, ξ, _, .letE a b | _, _, ξ, _, .findB _ a b | _, _, ξ, _, .anyB _ a b | _, _, ξ, _, .mapB _ a b => by
      have iha := compNodes_liftE_renameM I Emb tbl stbl ξ a
      have ihb := compNodes_liftE_renameM I Emb tbl stbl (liftRen ξ) b
      dsimp only [Expr.renameM, liftE]; unfold guardQ
      simp only [qFree, qFree_renameM_eq tbl ξ a, qFree_renameM_eq tbl (liftRen ξ) b]
      by_cases h : (qFree tbl a && qFree tbl b) = true
      · simp only [h, ↓reduceIte, compNodes, exprNodes, exprNodes_renameM]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, compNodes_renameM_local, compNodes, exprNodes, iha, ihb]
  | _, _, ξ, _, .ite a b c | _, _, ξ, _, .tset a b c => by
      have iha := compNodes_liftE_renameM I Emb tbl stbl ξ a
      have ihb := compNodes_liftE_renameM I Emb tbl stbl ξ b
      have ihc := compNodes_liftE_renameM I Emb tbl stbl ξ c
      dsimp only [Expr.renameM, liftE]; unfold guardQ
      simp only [qFree, qFree_renameM_eq tbl ξ a, qFree_renameM_eq tbl ξ b, qFree_renameM_eq tbl ξ c]
      by_cases h : ((qFree tbl a && qFree tbl b) && qFree tbl c) = true
      · simp only [h, ↓reduceIte, compNodes, exprNodes, exprNodes_renameM]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Comp.wk1, Comp.wk2, compNodes_renameM_local, compNodes, exprNodes, iha, ihb, ihc]
  | _, _, ξ, _, .caseOpt a b c => by
      have iha := compNodes_liftE_renameM I Emb tbl stbl ξ a
      have ihb := compNodes_liftE_renameM I Emb tbl stbl ξ b
      have ihc := compNodes_liftE_renameM I Emb tbl stbl (liftRen ξ) c
      dsimp only [Expr.renameM, liftE]; unfold guardQ
      rw [show qFree tbl (.caseOpt (a.renameM ξ) (b.renameM ξ) (c.renameM (liftRen ξ))) = qFree tbl (.caseOpt a b c) from qFree_renameM_eq tbl ξ (.caseOpt a b c)]
      split_ifs <;> simp only [Comp.wk1, compNodes_renameM_local, compNodes, exprNodes, exprNodes_renameM, iha, ihb, ihc]
  | _, _, ξ, _, .caseSum a b c => by
      have iha := compNodes_liftE_renameM I Emb tbl stbl ξ a
      have ihb := compNodes_liftE_renameM I Emb tbl stbl (liftRen ξ) b
      have ihc := compNodes_liftE_renameM I Emb tbl stbl (liftRen ξ) c
      dsimp only [Expr.renameM, liftE]; unfold guardQ
      rw [show qFree tbl (.caseSum (a.renameM ξ) (b.renameM (liftRen ξ)) (c.renameM (liftRen ξ))) = qFree tbl (.caseSum a b c) from qFree_renameM_eq tbl ξ (.caseSum a b c)]
      split_ifs <;> simp only [compNodes_renameM_local, compNodes, exprNodes, exprNodes_renameM, iha, ihb, ihc]
  | _, _, ξ, _, .foldrB K₀ a b c => by
      have iha := compNodes_liftE_renameM I Emb tbl stbl ξ a
      have ihb := compNodes_liftE_renameM I Emb tbl stbl ξ b
      have ihc := compNodes_liftE_renameM I Emb tbl stbl (liftRen (liftRen ξ)) c
      dsimp only [Expr.renameM, liftE]; unfold guardQ
      rw [show qFree tbl (.foldrB K₀ (a.renameM ξ) (b.renameM ξ) (c.renameM (liftRen (liftRen ξ)))) = qFree tbl (.foldrB K₀ a b c) from qFree_renameM_eq tbl ξ (.foldrB K₀ a b c)]
      split_ifs <;> simp only [Comp.wk2, compNodes_renameM_local, compNodes, exprNodes, exprNodes_renameM, iha, ihb, ihc]

private theorem compNodes_liftC_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      compNodes (liftC I Emb tbl stbl (c.renameM ξ)) = compNodes (liftC I Emb tbl stbl c)
  | _, _, ξ, _, .ret e => compNodes_liftE_renameM I Emb tbl stbl ξ e
  | _, _, ξ, _, .bind c k => by
      simp only [Comp.renameM, liftC, compNodes, compNodes_liftC_renameM I Emb tbl stbl ξ c,
        compNodes_liftC_renameM I Emb tbl stbl (liftRen ξ) k]
  | _, _, ξ, _, .ite b c d => by
      have hb := compNodes_liftE_renameM I Emb tbl stbl ξ b
      have hc := compNodes_liftC_renameM I Emb tbl stbl ξ c
      have hd := compNodes_liftC_renameM I Emb tbl stbl ξ d
      dsimp only [Comp.renameM]; unfold liftC; rw [qFree_renameM_eq tbl ξ b]
      split_ifs <;> simp [Comp.wk1, compNodes_renameM_local, compNodes, exprNodes, exprNodes_renameM, hb, hc, hd]
  | _, _, ξ, _, .caseOpt b c d => by
      have hb := compNodes_liftE_renameM I Emb tbl stbl ξ b
      have hc := compNodes_liftC_renameM I Emb tbl stbl ξ c
      have hd := compNodes_liftC_renameM I Emb tbl stbl (liftRen ξ) d
      dsimp only [Comp.renameM]; unfold liftC; rw [qFree_renameM_eq tbl ξ b]
      split_ifs <;> simp [Comp.wk1, compNodes_renameM_local, compNodes, exprNodes, exprNodes_renameM, hb, hc, hd]
  | _, _, ξ, _, .caseSum b c d => by
      have hb := compNodes_liftE_renameM I Emb tbl stbl ξ b
      have hc := compNodes_liftC_renameM I Emb tbl stbl (liftRen ξ) c
      have hd := compNodes_liftC_renameM I Emb tbl stbl (liftRen ξ) d
      dsimp only [Comp.renameM]; unfold liftC; rw [qFree_renameM_eq tbl ξ b]
      split_ifs <;> simp [compNodes_renameM_local, compNodes, exprNodes, exprNodes_renameM, hb, hc, hd]
  | _, _, ξ, _, .sample s e => by
      have he := compNodes_liftE_renameM I Emb tbl stbl ξ e
      have hqf := qFree_renameM_eq tbl ξ e
      dsimp only [Comp.renameM]; simp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · rw [dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true hs), hqf]
        by_cases hq : qFree tbl e = true
        · simp only [hq, ↓reduceIte, compNodes]; exact congrArg (1 + ·) (exprNodes_renameM ξ e)
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes, he]
      · rw [dite_eq_right_of_eq_false (eq_false hs), dite_eq_right_of_eq_false (eq_false hs), hqf]
        by_cases hq : qFree tbl e = true
        · simp only [hq, ↓reduceIte, compNodes]; exact congrArg (1 + ·) (exprNodes_renameM ξ e)
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes, he]
  | _, _, ξ, _, .query g e => by
      have he := compNodes_liftE_renameM I Emb tbl stbl ξ e
      have hqf := qFree_renameM_eq tbl ξ e
      dsimp only [Comp.renameM]; simp only [liftC]; rw [hqf]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, compNodes]; exact congrArg (1 + ·) (exprNodes_renameM ξ e)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes, he]
  | _, _, ξ, _, .iter _ e body | _, _, ξ, _, .findM _ e body | _, _, ξ, _, .anyM _ e body
  | _, _, ξ, _, .mapM _ e body => by
      have he := compNodes_liftE_renameM I Emb tbl stbl ξ e
      have hb := compNodes_liftC_renameM I Emb tbl stbl (liftRen ξ) body
      dsimp only [Comp.renameM]; unfold liftC; rw [qFree_renameM_eq tbl ξ e]
      split_ifs <;> simp [compNodes_renameM_local, compNodes, exprNodes, exprNodes_renameM, he, hb]
  | _, _, ξ, _, .consumeFirstM _ l p mk => by
      have hl := compNodes_liftE_renameM I Emb tbl stbl ξ l
      have hp := compNodes_liftC_renameM I Emb tbl stbl (liftRen ξ) p
      have hmk := compNodes_liftE_renameM I Emb tbl stbl (liftRen ξ) mk
      dsimp only [Comp.renameM]; unfold liftC
      rw [qFree_renameM_eq tbl ξ l, qFree_renameM_eq tbl (liftRen ξ) mk]
      split_ifs <;> simp [compNodes_renameM_local, compNodes, exprNodes, exprNodes_renameM, hl, hp, hmk]
  | _, _, ξ, _, .foldM _ l z fn => by
      have hl := compNodes_liftE_renameM I Emb tbl stbl ξ l
      have hz := compNodes_liftE_renameM I Emb tbl stbl ξ z
      have hfn := compNodes_liftC_renameM I Emb tbl stbl (liftRen (liftRen ξ)) fn
      dsimp only [Comp.renameM]; unfold liftC
      rw [qFree_renameM_eq tbl ξ l, qFree_renameM_eq tbl ξ z]
      split_ifs <;> simp [Comp.wk1, compNodes_renameM_local, compNodes, exprNodes, exprNodes_renameM, hl, hz, hfn]

private theorem elimDynRed_lifted_sums {ℓ w n qep q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (idA idB : IdentityKey) {R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) G Cd .unit .unit .bool .bool}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ} (hB : GRedBounded
      (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext)
      wT wS q qOut (ratchetCostBudget q qep')) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT
        (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
    compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤
      12 * fig8SrcNodes := by
  intro hw0 f R_re
  obtain ⟨hnSum, hlSum⟩ := gRedBounded_src_sums hle hWin hW hB
  dsimp only [instDynRed] at hnSum hlSum
  have hNI_core := compNodes_liftC_elimDynComp_le W K decT I idA idB R_ext.init
  have hNH_core := compNodes_liftC_elimDynComp_le W K decT I idA idB R_ext.handle
  have hNF_core := compNodes_liftC_elimDynComp_le W K decT I idA idB R_ext.finish
  have hNI : compNodes R_re.init ≤
      19 + 32 * compNodes (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init) := by
    dsimp only [R_re, reSampR, liftSessBaseRed, fig8ToSessOps, elimDynRed,
      Computational.Proofs.ReductionDsl.OpQuery.liftRed,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [compNodes_reSampC_eq]
    refine le_of_eq_of_le (compNodes_dropSamplePtC_eq' _ _) ?_
    change compNodes (I := Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I)
      (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt W I)) _ ≤ _
    simp only [inlOpsC, liftC, liftE, guardQ, qFree, inlOpsE, Bool.and_self, ↓reduceIte,
      inlOpsC_renameM_comm, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2]
    rw [compNodes_liftC_renameM]
    omega
  have hNH : compNodes R_re.handle ≤
      22 + 32 * compNodes (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle) := by
    dsimp only [R_re, reSampR, liftSessBaseRed, fig8ToSessOps, elimDynRed,
      Computational.Proofs.ReductionDsl.OpQuery.liftRed,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [compNodes_reSampC_eq]
    refine le_of_eq_of_le (compNodes_dropSamplePtC_eq' _ _) ?_
    change compNodes (I := Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I)
      (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt W I)) _ ≤ _
    simp only [inlOpsC, liftC, liftE, guardQ, qFree, inlOpsE, Bool.and_self, ↓reduceIte,
      inlOpsC_renameM_comm, compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v3]
    rw [compNodes_liftC_renameM]
    omega
  have hNF : compNodes R_re.finish ≤
      12 + 32 * compNodes (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish) := by
    dsimp only [R_re, reSampR, liftSessBaseRed, fig8ToSessOps, elimDynRed,
      Computational.Proofs.ReductionDsl.OpQuery.liftRed,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [compNodes_reSampC_eq]
    refine le_of_eq_of_le (compNodes_dropSamplePtC_eq' _ _) ?_
    change compNodes (I := Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I)
      (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt W I)) _ ≤ _
    simp only [inlOpsC, liftC, liftE, guardQ, qFree, inlOpsE, ↓reduceIte,
      inlOpsC_renameM_comm, compNodes, exprNodes, Expr.v0, Expr.v2]
    rw [compNodes_liftC_renameM]
    omega
  have hLI : compLitW R_re.init ≤
      3 * compLitW (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init) := by
    dsimp only [R_re, reSampR, liftSessBaseRed, fig8ToSessOps, Computational.Proofs.ReductionDsl.OpQuery.liftRed,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [compLitW_reSampC]
    refine le_of_eq_of_le (compLitW_dropSamplePtC _ _)
      ((compLitW_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans ?_)
    rw [compLitW_inlOpsC, compLitW_inlOpsC]
    simp only [compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, compLitW_renameM, compLitW_elimDynComp_eq idA idB]
    omega
  have hLH : compLitW R_re.handle ≤
      3 * compLitW (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle) := by
    dsimp only [R_re, reSampR, liftSessBaseRed, fig8ToSessOps, Computational.Proofs.ReductionDsl.OpQuery.liftRed,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [compLitW_reSampC]
    refine le_of_eq_of_le (compLitW_dropSamplePtC _ _)
      ((compLitW_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans ?_)
    rw [compLitW_inlOpsC, compLitW_inlOpsC]
    simp only [compLitW, exprLitW, Expr.v0, Expr.v2, Expr.v3, compLitW_renameM, compLitW_elimDynComp_eq idA idB]
    omega
  have hLF : compLitW R_re.finish ≤
      3 * compLitW (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish) := by
    dsimp only [R_re, reSampR, liftSessBaseRed, fig8ToSessOps, Computational.Proofs.ReductionDsl.OpQuery.liftRed,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [compLitW_reSampC]
    refine le_of_eq_of_le (compLitW_dropSamplePtC _ _)
      ((compLitW_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans ?_)
    rw [compLitW_inlOpsC, compLitW_inlOpsC]
    simp only [compLitW, exprLitW, Expr.v0, Expr.v2, compLitW_renameM, compLitW_elimDynComp_eq idA idB]
    omega
  exact ⟨by omega, by omega⟩

end ElimDynSums

/-! ### §3.5 Master Generic `compileDynFig8Red_codeCaps` & All `10 / 10` Concrete Instances -/

private theorem compilePhase_caps_nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N w C : ℕ} {opW : O.Op → ℕ} (E : ExtCode O) (EC : ExtCodeC O I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (hEL : ExtL C E) (hECL : ExtLC C EC) (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ho : ∀ k ∈ pc.offs, k ≤ N) (hd : pc.dst + compReq E EC cm ≤ N)
    (hl : pc.pre.length + compLen E EC cm ≤ N) :
    (compilePhase w E EC pc cm).length ≤ pc.pre.length + pc.suf.length + C * compNodes cm + 1 ∧
      wideSum N (compilePhase w E EC pc cm) ≤
        wideSum N pc.pre + wideSum N pc.suf + compLitW cm + compOpW opW cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW_op E EC hN hw hEW hECW cm pc.offs pc.dst pc.pre.length ho
    hd hl
  have h4 := compLen_le_nodes E EC hC52 hEL hECL cm
  have hh : wideBits N (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := pc.ptr.isLt
    have hq : pc.len.val < 16 := pc.len.isLt
    unfold wideBits
    exact ite_eq_left (by simp only [fmax]; omega)
  have h0 : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl
  refine ⟨by rw [compilePhase_length]; omega, ?_⟩
  simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]
  omega

/-- **Generic `OuterDFTransducerCodeCaps` theorem for `compileDynOuterDFRed`** (`cP = 5700`,
`dynFig8SmDFCodecCode`, frozen `outerFB` / `outerHB` / `outerDst`). -/
theorem compileDynOuterDFRed_codeCaps {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8CodeCapOpB o = true) R₀) (hSums :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
      compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤
        12 * fig8SrcNodes) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc →
    OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n_red q qc
        R₀) := by
  intro hQC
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
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
  let R_re := reSampR f RL
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let qcC := clampQueryCode sessSmallTag qc
  let EC_c := reSampEC f (sessBaseExtCodeC w hw0 qcC)
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
  let rc := nativeRC E_sess EC_re R_re cc
    (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF
  have hTeq : compileDynOuterDFRed C K Dh encPt encT decT lam I w hw0 n_red q qc R₀ =
      compileRedB 35 w E_sess EC_c R_re rc := by
    dsimp only [compileDynOuterDFRed, compileFig8Adv, compileSessAdv, mkDynOuterDFRedParams, mkSessRedParams]
    rw [← nativeRC_reSampR f E_sess (sessBaseExtCodeC w hw0 qc) RL cc
      (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF]
    rw [← compileRedB_reSampR f 35 w E_sess (sessBaseExtCodeC w hw0 qc) RL rc]
    have hSmHmac : RedOps (fun o => fig8SmallHmacOpB o = true) R₀ :=
      ⟨CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.init hOps.1,
        CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.handle hOps.2.1,
        CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.finish hOps.2.2⟩
    exact compileRedB_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re rc
      (reSamp_liftFig8_queriesIn_small f hSmHmac)
  rw [hTeq]
  obtain ⟨hnSum, hlSum⟩ := hSums
  have hSmHmac : RedOps (fun o => fig8SmallHmacOpB o = true) R₀ :=
    ⟨CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.init hOps.1,
      CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.handle hOps.2.1,
      CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.finish hOps.2.2⟩
  have hSmall := reSamp_liftFig8_queriesIn_small f hSmHmac
  have hEW := sessPureExtCode_extWOp_K (ℓ := ℓ) C K Dh encPt encT decT lam hw64 hN15 hwN
  have hEL := sessPureExtCode_extL ℓ Pt C K Dh encPt encT decT lam w hw64 (C_L := 4225) le_rfl
  have hECW : ExtWC N EC_c := by
    dsimp only [EC_c]
    rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtWC _ _ concreteCompMapCfmCode (by omega) (sessBaseSampCode_W hw0 (by omega) hcap hN512)
      (clampQueryCode_queryW sessSmallTag _ hQC.qW)
      (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtLC 4225 EC_c := by
    dsimp only [EC_c]
    rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtLC _ _ concreteCompMapCfmCode (by decide)
      (sessBaseSampCode_L (by omega) (by decide)) hQC.qL (concreteCompMapCfmCode_L (by decide))
  have hLenI_c : compLen E_sess EC_c R_re.init ≤ 4225 * compNodes R_re.init :=
    compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.init
  have hLenH_c : compLen E_sess EC_c R_re.handle ≤ 4225 * compNodes R_re.handle :=
    compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.handle
  have hLenF_c : compLen E_sess EC_c R_re.finish ≤ 4225 * compNodes R_re.finish :=
    compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.finish
  have hLenI_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.init hSmall.init).1
  have hLenH_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.handle hSmall.handle).1
  have hLenF_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.finish hSmall.finish).1
  have hReqI_re : compReq E_sess EC_re R_re.init ≤ 32 * compNodes R_re.init :=
    sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.init
  have hReqH_re : compReq E_sess EC_re R_re.handle ≤ 32 * compNodes R_re.handle :=
    sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.handle
  have hReqF_re : compReq E_sess EC_re R_re.finish ≤ 32 * compNodes R_re.finish :=
    sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.finish
  have hReqI_c : compReq E_sess EC_c R_re.init ≤ 32 * compNodes R_re.init := by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.init]; exact hReqI_re
  have hReqH_c : compReq E_sess EC_c R_re.handle ≤ 32 * compNodes R_re.handle := by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.handle]; exact hReqH_re
  have hReqF_c : compReq E_sess EC_c R_re.finish ≤ 32 * compNodes R_re.finish := by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.finish]; exact hReqF_re
  obtain ⟨hFB, hHB, _⟩ := outerDF_hWidth_consequences hWin hℓ hW
  have hSrcVal : fig8SrcNodes = 17563648 := by dsimp only [fig8SrcNodes]; norm_num
  have hNSumNum : compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 562037024 := by
    rw [hSrcVal] at hnSum; omega
  have hLSumNum : compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 210763776 := by
    rw [hSrcVal] at hlSum; omega
  have hDesLe : ∀ t, cc.desLen t ≤ 3600 := fun t =>
    dynFig8SmDFCodecCode_desLen_le (ℓ := ℓ) (Pt := Pt) (tD := outerDFTD ℓ n_red) (tS := outerDFTS ℓ n_red q) hw0 t
  have hSerLe : ∀ t, cc.serLen t ≤ 2000 := fun t =>
    dynFig8SmDFCodecCode_serLen_le (ℓ := ℓ) (Pt := Pt) (tD := outerDFTD ℓ n_red) (tS := outerDFTS ℓ n_red q) hw0 t
  have hpcCaps := nativeRC_pcCaps (cP := 5700)
    (dst := outerDst) (xI := outerDFXI ℓ q) (xS := outerDFXS ℓ n_red q) (xF := outerDFXF)
    hN15 E_sess EC_re R_re cc
    (dynFig8SmDFCodecCode_small hw0 hwN hN512 hPtN hℓN) hFB hHB (by change 4 ≤ 2 ^ 192; norm_num)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; linarith)
    (by have := hDesLe (fig8SmCodecDF ℓ Pt).Q; have := hSerLe (fig8SmCodecDF ℓ Pt).R; linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; linarith)
    (by
      have := hDesLe (dynInTy .unit); have := hSerLe .unit
      rw [hLenI_eq]
      have : 1 + 3600 + 5 + 4225 * 562037024 + 7 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
      linarith)
    (by
      have := hDesLe (fig8SmCodecDF ℓ Pt).Q; have := hSerLe (fig8SmCodecDF ℓ Pt).R
      rw [hLenH_eq]
      have : 3600 + 5 + 4225 * 562037024 + 7 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
      linarith)
    (by
      have := hDesLe .bool; have := hSerLe .bool
      rw [hLenF_eq]
      have : 3600 + 5 + 4225 * 562037024 + 3 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
      linarith)
  obtain ⟨hi1, hi2, hi3⟩ := hpcCaps rc.init (by simp [rc, outerDst])
  obtain ⟨hs1, hs2, hs3⟩ := hpcCaps rc.step (by simp [rc, outerDst])
  obtain ⟨hf1, hf2, hf3⟩ := hpcCaps rc.fin (by simp [rc, outerDst])
  have hdstI : rc.init.dst = 4 := rfl
  have hdstS : rc.step.dst = 4 := rfl
  have hdstF : rc.fin.dst = 4 := rfl
  have hNbig1 : 4 + 32 * 562037024 ≤ N := by dsimp only [N]; norm_num
  have hNbig2 : 5700 + 4225 * 562037024 ≤ N := by dsimp only [N]; norm_num
  obtain ⟨ci1, ci2⟩ := compilePhase_caps_nodes E_sess EC_c hN15 hwN (by decide) hEW hECW hEL hECL
    rc.init R_re.init hi3 (by rw [hdstI]; omega) (by omega)
  obtain ⟨cs1, cs2⟩ := compilePhase_caps_nodes E_sess EC_c hN15 hwN (by decide) hEW hECW hEL hECL
    rc.step R_re.handle hs3 (by rw [hdstS]; omega) (by omega)
  obtain ⟨cf1, cf2⟩ := compilePhase_caps_nodes E_sess EC_c hN15 hwN (by decide) hEW hECW hEL hECL
    rc.fin R_re.finish hf3 (by rw [hdstF]; omega) (by omega)
  let L_i := 5700 + 4225 * compNodes R_re.init + 1
  let L_s := 5700 + 4225 * compNodes R_re.handle + 1
  let L_f := 5700 + 4225 * compNodes R_re.finish + 1
  have hpI_len : (compilePhase w E_sess EC_c rc.init R_re.init).length ≤ L_i := by dsimp only [L_i]; omega
  have hpS_len : (compilePhase w E_sess EC_c rc.step R_re.handle).length ≤ L_s := by dsimp only [L_s]; omega
  have hpF_len : (compilePhase w E_sess EC_c rc.fin R_re.finish).length ≤ L_f := by dsimp only [L_f]; omega
  have hProgSum : L_i + L_s + L_f ≤ 2 ^ 42 := by
    dsimp only [L_i, L_s, L_f]
    have : 3 * 5701 + 4225 * 562037024 ≤ 2 ^ 42 := by norm_num
    omega
  have hOpW := reSamp_liftFig8_opWK_le (K := K) (decT := decT) (W := W) hℓ f hOps
  have hWI := compOpW_le_mul_nodes R_re.init hOpW.1
  have hWS := compOpW_le_mul_nodes R_re.handle hOpW.2.1
  have hWF := compOpW_le_mul_nodes R_re.finish hOpW.2.2
  have hbI := ramProgramBits_le_caps hpI_len
    (show wideSum N (compilePhase w E_sess EC_c rc.init R_re.init) ≤
      compLitW R_re.init + compOpW (sessPureOpWK ℓ Pt) R_re.init by omega)
  have hbS := ramProgramBits_le_caps hpS_len
    (show wideSum N (compilePhase w E_sess EC_c rc.step R_re.handle) ≤
      compLitW R_re.handle + compOpW (sessPureOpWK ℓ Pt) R_re.handle by omega)
  have hbF := ramProgramBits_le_caps hpF_len
    (show wideSum N (compilePhase w E_sess EC_c rc.fin R_re.finish) ≤
      compLitW R_re.finish + compOpW (sessPureOpWK ℓ Pt) R_re.finish by omega)
  have hbitsI : bits (L_i + numRegs + N) ≤ 193 := by
    refine bits_le_of_lt_two_pow (by decide) ?_
    dsimp only [numRegs, N]
    have : 2 ^ 42 + 16 + 2 ^ 192 < 2 ^ 193 := by norm_num
    omega
  have hbitsS : bits (L_s + numRegs + N) ≤ 193 := by
    refine bits_le_of_lt_two_pow (by decide) ?_
    dsimp only [numRegs, N]
    have : 2 ^ 42 + 16 + 2 ^ 192 < 2 ^ 193 := by norm_num
    omega
  have hbitsF : bits (L_f + numRegs + N) ≤ 193 := by
    refine bits_le_of_lt_two_pow (by decide) ?_
    dsimp only [numRegs, N]
    have : 2 ^ 42 + 16 + 2 ^ 192 < 2 ^ 193 := by norm_num
    omega
  have hmI : 28 * (L_i + 2) * bits (L_i + numRegs + N) ≤ 28 * (L_i + 2) * 193 := Nat.mul_le_mul_left _ hbitsI
  have hmS : 28 * (L_s + 2) * bits (L_s + numRegs + N) ≤ 28 * (L_s + 2) * 193 := Nat.mul_le_mul_left _ hbitsS
  have hmF : 28 * (L_f + 2) * bits (L_f + numRegs + N) ≤ 28 * (L_f + 2) * 193 := Nat.mul_le_mul_left _ hbitsF
  refine OuterDFTransducerCodeCaps.mk' rfl ?_ ?_ ?_
  · dsimp only [compileRedB, mkTransducer]
    omega
  · dsimp only [OracleRAMTransducer.descBits, compileRedB, mkTransducer]
    have hDescCap : 28 * (3 * 5701 + 4225 * 562037024 + 6) * 193 +
          5 * (210763776 + 160000 * 562037024) ≤ 2 ^ 55 := by norm_num
    dsimp only [L_i, L_s, L_f] at hmI hmS hmF hbI hbS hbF
    linarith
  · dsimp only [compileRedB, mkTransducer]
    have qI := advQuerySitesAux_length_le 0 (compilePhase w E_sess EC_c rc.init R_re.init)
    have qS := advQuerySitesAux_length_le 0 (compilePhase w E_sess EC_c rc.step R_re.handle)
    have qF := advQuerySitesAux_length_le 0 (compilePhase w E_sess EC_c rc.fin R_re.finish)
    have h42_64 : (2 : ℕ) ^ 42 < 2 ^ 64 := by norm_num
    exact ⟨by omega, by omega, by omega⟩

/-! ### §5 Concrete `OuterDFTransducerCodeCaps` for the 7 compiled dynamic OuterDF fields -/

section ConcreteDynOuterDF

variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- Admissible `(tL, t)` index pairs of `B_cka` / `B_prng` / `B_fs` (the two `Finset.Ico` regimes of
`sessionCostedReductionsBounded` at `qep + 1`). -/
@[expose] def DFBankIdx (qep : ℕ) (tL : Option ℕ) (t : ℕ) : Prop :=
  (t ∈ Finset.Ico 2 ((qep + 1) + 2) ∧ tL = some (t - 2)) ∨
    (t ∈ Finset.Ico 3 ((qep + 1) + 2) ∧ tL = some (t - 3))

/-- **`challSimDF` `OuterDFTransducerCodeCaps`** (`dynOuterDFCompiled.challSimDF`). -/
theorem dynChallSimDF_codeCaps (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n_red q
        (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n_red) fig8CapNat)
        (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)) := by
  have hB := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.1
  exact compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed
      (clamped_challSimDF_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW hB) (dfQC_caps hWin hℓ hW hPt C K Dh encPt encT decT lam)

/-- **`B_cka tL t` `OuterDFTransducerCodeCaps`** (`DFBankIdx qep tL t`). -/
theorem dynBCka_codeCaps (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (t : ℕ) (hidx : DFBankIdx qep tL t) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q
        (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)
        (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)) := by
  have hR := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  have hB : GRedBounded ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).B_cka tL t) (fun _ => 1) (fun _ => 0) q (2 + 2 * q)
      (ratchetCostBudget q (qep + 1)) := by
    rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact (hR.2.2.2.2.2.2.2.2.1 t ht).1
    · exact (hR.2.2.2.2.2.2.2.2.2.1 t ht).1
  exact compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed
      (clamped_B_cka_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL t))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW hB) (ckaOpCapQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

/-- **`B_prng tL t` `OuterDFTransducerCodeCaps`** (`DFBankIdx qep tL t`). -/
theorem dynBPrng_codeCaps (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (t : ℕ) (hidx : DFBankIdx qep tL t) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n_red q
        (prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)
        (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)) := by
  have hR := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  have hB : GRedBounded ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).B_prng tL t) (fun _ => 1) (fun _ => 0) q (2 + 2 * q)
      (ratchetCostBudget q (qep + 1)) := by
    rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact (hR.2.2.2.2.2.2.2.2.1 t ht).2.1
    · exact (hR.2.2.2.2.2.2.2.2.2.1 t ht).2.1
  exact compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed
      (clamped_B_prng_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL t))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW hB) (prngQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

/-- **`B_fs stage la j tL t` `OuterDFTransducerCodeCaps`** (`DFBankIdx qep tL t`, `j < q`). -/
theorem dynBFs_codeCaps (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (hj : j < q) (tL : Option ℕ) (t : ℕ) (hidx : DFBankIdx qep tL t) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q
        (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat)
        (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)) := by
  have hR := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q
  have hB : GRedBounded ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).B_fs stage la j tL t) (fun _ => 1) (fun _ => 0) q (2 * q)
      (ratchetCostBudget q (qep + 1)) := by
    rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact (hR.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la
    · exact (hR.2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la
  rw [← dynBFsExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL t] at hB
  exact compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (dynBFs_capOps ℓ C K Dh encPt encT decT lam qep q stage la j tL t)
    (elimDynRed_lifted_sums le_rfl hWin hW defaultIdKey defaultIdKey hB)
    (fsQC_caps hWin hℓ hW hPt C K Dh encPt encT decT lam)

/-- **`B_cka_u tL par` `OuterDFTransducerCodeCaps`** (`tL ∈ admissibleLastLeakGuesses 4 (qep + 2)`). -/
theorem dynBCkaU_codeCaps (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1)) (par : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q
        (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)
        (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par)) := by
  have hB := ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).1
  exact compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed
      (clamped_B_cka_u_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW hB) (ckaOpCapQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

/-- **`B_prng_u tL par t` `OuterDFTransducerCodeCaps`** (`tL` admissible,
`t ∈ [healEpoch tL, qep + 3)`). -/
theorem dynBPrngU_codeCaps (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n_red q
        (prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)
        (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t)) := by
  have hB := (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).1
  exact compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed
      (clamped_B_prng_u_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par t))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW hB) (prngQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

/-- **`B_fs_u stage la j tL par t` `OuterDFTransducerCodeCaps`** (`tL` admissible,
`t ∈ [healEpoch tL, qep + 3)`, `j < q`). -/
theorem dynBFsU_codeCaps (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (hj : j < q)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q
        (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat)
        (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)) := by
  have hB := (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la
  rw [← dynBFsUExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL par t] at hB
  exact compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (dynBFsU_capOps ℓ C K Dh encPt encT decT lam qep q stage la j tL par t)
    (elimDynRed_lifted_sums le_rfl hWin hW defaultIdKey defaultIdKey hB)
    (fsQC_caps hWin hℓ hW hPt C K Dh encPt encT decT lam)

/-! ### §6 `DynOuterDFCodeCapsPkg` (all 7 compiled dynamic OuterDF fields) and Regime A/B witnesses -/

/-- **Code caps for all 7 compiled dynamic OuterDF fields of `dynOuterDFCompiled`**, at every
admissible index (the index sets of `sessionCostedReductionsBounded` at `qep + 1`). -/
structure DynOuterDFCodeCapsPkg (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ) : Prop where
  challSimDF : OuterDFTransducerCodeCaps
    (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).challSimDF
  B_cka : ∀ tL t, DFBankIdx qep tL t → OuterDFTransducerCodeCaps
    ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_cka tL t)
  B_prng : ∀ tL t, DFBankIdx qep tL t → OuterDFTransducerCodeCaps
    ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_prng tL t)
  B_fs : ∀ stage la j tL t, j < q → DFBankIdx qep tL t → OuterDFTransducerCodeCaps
    ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_fs stage la j tL t)
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    OuterDFTransducerCodeCaps ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_cka_u tL par)
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), OuterDFTransducerCodeCaps
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_prng_u tL par t)
  B_fs_u : ∀ stage la j, j < q → ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), OuterDFTransducerCodeCaps
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_fs_u stage la j tL par t)

/-- **`DynOuterDFCodeCapsPkg` from the session width premises** (`hWin`, `hℓ`, `hW`, `hPt`). -/
theorem dynOuterDFCodeCapsPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    DynOuterDFCodeCapsPkg ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n qep q where
  challSimDF := dynChallSimDF_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam
  B_cka tL t h := dynBCka_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL t h
  B_prng tL t h := dynBPrng_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL t h
  B_fs stage la j tL t hj h := dynBFs_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam stage la j hj tL t h
  B_cka_u tL htL par := dynBCkaU_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL par
  B_prng_u tL htL par t ht := dynBPrngU_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL par t ht
  B_fs_u stage la j hj tL htL par t ht :=
    dynBFsU_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam stage la j hj tL htL par t ht

end ConcreteDynOuterDF


end Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps
