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
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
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
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric
import Computational.Proofs.WordRAM.Session.SimDynCodeSums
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
  v1SessionRedsHaltedRaw_eq v1SessionRedsPaper vecU8)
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
  coinOnlyBaseIface fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadHeaderIface liftRen
  lpubT prngTargetIface reductionSizeBudget slotOtccaTargetIface top2Ren wireSaltCtT)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps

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
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro compileCkaDFAtomic
  compileFsDFAtomic compilePrngDFAtomic compileSmDFAtomic fig8AdaptQDF fig8AdaptRDF fig8SplitIn
  smOpMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic
  ensureSessInit exprWk1 hybSessStTy initHybSessStExpr initRealSessComp initSlotSessComp
  liftBaseSamp liftFsCoinComp liftFsExpr liftFsSlotComp liftNoQuerySlotComp liftSlotHybStep
  mapRrWithPubExpr realChStep realCrStep realCsStep realDlStep realIjStep realTrStep
  routerQueryMacro runLazyPubSess slotChStep slotCrStep slotCsStep slotDlStep slotIjStep
  slotOtccaImpl slotTrStep)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsStage2AtomicProg
  dummyPrngStage2AtomicProg redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (redFSAuthDFCasePaperMultiAtomicProg
  redFSAuthDFPaperMultiAtomicProg redFSAuthDFPaperMultiBucketAtomicProg
  redFSAuthDFShiftedDir2PaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampDFRed
  clampSessionCostedReductionFamily clampSessionCostedReductions)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps compOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF_extWOp_K compLitK compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW asmExtLC
  asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC
  compOps_renameM exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynExtOps dynInTy elimDynComp elimDynExpr
  elimDynRed instDynComp instDynExpr instDynRed pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynBCka dynBCkaU dynBPrng dynBPrngU
  dynChallSimDF dynFig8SingleRed dynPureAuxBind dynPureAuxInit mkInitOnlyDynRed
  redOps_dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFsExt_inst dynBFsU
  dynBFsUExt_inst redOps_elimDynRed_of_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterDFRed
  dynFig8SmDFCodecCode dynOuterDFCompiled mkDynOuterDFRedParams)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compNodes_renameM)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (pureOpEmbFig8)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (compOps_substQueryComp
  redOps_compilePureAuxRed redOps_dummyFig8SmDFRed redOps_guardRed redOps_substQueryRed
  sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (dfChalQC dfSessQueryCode fig8CapNat
  fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv compileRedB_reSampR
  compileSessAdv dropSamplePtC fig8ToSessOps inlOpsC inlOpsE isSamplePt liftSessBaseRed noSamp
  ptStbl reSampEC sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ckaSessQueryCode mkSessQueryCodeOfChal
  mkSessRedParams prngSessQueryCode reSampEC_sessBaseExtCodeC_eq reSampQC sessBaseExtCodeC
  sessBaseSampCode_L sessBaseSampCode_W sessPureExtCode sessPureExtCode_extL)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_dropSamplePtC_eq'
  compNodes_reSampC_eq exprNodes_inlOpsE_eq fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen ckaSessQueryCode_queryL
  ckaSessQueryCode_queryR ckaSessQueryCode_queryW clampQueryCode clampQueryCode_queryW
  compileComp_clampQueryCode_eq compileRedB_clampQueryCode_eq compReq_clampQueryCode_eq
  dfSessQueryCode_queryL dfSessQueryCode_queryW fig8SmDFCodecCode_small fig8SmDFDesLen_le
  fig8SmDFQDesCode fig8SmDFQDesLen fig8SmSerLen_le fig8SmallHmacOpB nativeRC_pcCaps phaseDesLen
  prngSessQueryCode_queryL prngSessQueryCode_queryR prngSessQueryCode_queryW
  reSamp_liftFig8_queriesIn_small sLayPtDesLen_eq sLayPtPlainLen sessSmallTag sp_fig8SmDFQDesCode
  sp_phaseDesCode)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Delta fig8FB fig8HB fig8TS
  fig8_hWidth fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsSessQueryCode_tight
  fsSessQueryCode_tight_queryL fsSessQueryCode_tight_queryR fsSessQueryCode_tight_queryW
  mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.FsExtCode (compOps_compilePureComp exprOps_compilePureExpr
  sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap fsAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCode_opCap_queryR
  outerDFDelta outerDFTD outerDFTS outerDFXF outerDFXI outerDFXS outerDF_hWidth outerDst outerFB
  outerHB outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.PrependConstIds (prependDescBitsCap)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_liftC_le compLitW_reSampC
  compLitW_renameM sessTbl_post_litW_zero)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap ckaSessQueryCode_opCap
  dfSessQueryCode_opCap fsSessQueryCode_opCap mkSessQueryCodeOfChal_opCap prngSessQueryCode_opCap
  sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (compOpW_le_mul_nodes
  compilePhase_caps_nodes)
open Computational.Proofs.WordRAM.Session.SimDynCodeSums (compLitW_dropSamplePtC_f8
  compNodes_guardQ_le_local compNodes_liftC_renameM compNodes_liftE_op_le gRedBounded_src_sums
  sessTbl_post_nodes_le4)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)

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
  exact ⟨hr, ⟨by omega, by omega⟩, hp, hd, by omega, by rw [hpc]; omega, hq⟩

/-- `advQuerySitesAux` never exceeds the instruction count of `xs`. -/
theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, i :: rest => by
      have ih := advQuerySitesAux_length_le (pc + 1) rest
      cases i <;> simp only [advQuerySitesAux, List.length_cons] <;> omega

/-! ### §3.1 Syntactic Pure-Cost + Small-HMAC Operator Predicate across All 7 Dynamic `OuterDF` Reductions -/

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
  | pbytesLen w | bytesLen w =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      have hb : bits (w : ℕ) ≤ 8 := bits_le_of_lt_two_pow (by decide) (by omega)
      dsimp only [atomicPureOps, AtomicPureOp.cost]; omega
  | spqrStateSplit | encodeSessionRecord => simp [pureCodeCapB, compMFOpB] at hp
  | _ =>
      simp only [pureCodeCapB, decide_eq_true_eq, compLitK] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]; omega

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
  rcases o with (_ | (_ | o)) | _
  · rfl
  · rfl
  · cases o <;> exact ho
  · rfl

section CodeCapMacroOps

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

private abbrev fsCapPred : (atomicFsOps ℓ Pt C encT).Op → Prop := fun o => fsCodeCapOpB o = true
private abbrev fig8CapPred {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Prop := fun o => fig8CodeCapOpB o = true

section LiftFsCapOps
variable [DecidableEq Pt] [Zero Pt] {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {lam : Pt}

private theorem exprOps_liftFsExpr_cap {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (h : ExprOps fsCapPred e) :
    ExprOps fig8CapPred (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) := by
  induction e with
  | op o _ ih =>
      rcases o with _ | (_ | symOp)
      · exact ⟨h.1, ih h.2⟩
      · exact ⟨rfl, ih h.2⟩
      · exact ⟨by cases symOp <;> exact h.1, ih h.2⟩
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩

private theorem compOps_liftBaseSamp_cap [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ((ReductionDsl.atomicBaseSamplers ℓ Pt).sDom s))
    (he : ExprOps fig8CapPred e) : CompOps fig8CapPred (liftBaseSamp s e) := by
  rcases s with _ | _ | (_ | _ | _) <;> exact he

private theorem compOps_liftFsCoinComp_cap [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t),
      CompOps fsCapPred c → CompOps fig8CapPred (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c)
  | _, _, .ret e, h => exprOps_liftFsExpr_cap e h
  | _, _, .bind c k, h => ⟨compOps_liftFsCoinComp_cap c h.1, compOps_liftFsCoinComp_cap k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExpr_cap b h.1, compOps_liftFsCoinComp_cap c h.2.1, compOps_liftFsCoinComp_cap d h.2.2⟩
  | _, _, .sample s e, h => compOps_liftBaseSamp_cap s _ (exprOps_liftFsExpr_cap e h)
  | _, _, .query g _, _ => nomatch g
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h =>
      ⟨exprOps_liftFsExpr_cap e h.1, compOps_liftFsCoinComp_cap b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftFsExpr_cap l h.1, compOps_liftFsCoinComp_cap p h.2.1, exprOps_liftFsExpr_cap mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftFsExpr_cap l h.1, exprOps_liftFsExpr_cap z h.2.1, compOps_liftFsCoinComp_cap f h.2.2⟩

private theorem compOps_liftFsSlotComp_cap [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      CompOps fsCapPred c → CompOps fig8CapPred (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_liftFsExpr_cap e h
  | _, _, .bind c k, h => ⟨compOps_liftFsSlotComp_cap c h.1, compOps_liftFsSlotComp_cap k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExpr_cap b h.1, compOps_liftFsSlotComp_cap c h.2.1, compOps_liftFsSlotComp_cap d h.2.2⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h =>
      ⟨exprOps_liftFsExpr_cap e h.1, compOps_liftFsSlotComp_cap b h.2⟩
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
      CompOps fsCapPred c → CompOps fig8CapPred (liftNoQuerySlotComp dflt dfltM c)
  | _, _, .ret e, h => exprOps_liftFsExpr_cap e h
  | _, _, .bind c k, h =>
      ⟨compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM c h.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExpr_cap b h.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM c h.2.1,
        compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM d h.2.2⟩
  | _, _, .sample s e, h => compOps_liftBaseSamp_cap s _ (exprOps_liftFsExpr_cap e h)
  | _, _, .query OTCCATag.enc _, _ => (exprOps_renameM dflt _).2 hd
  | _, _, .query OTCCATag.dec _, _ => (exprOps_renameM dfltM _).2 hdM
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h =>
      ⟨exprOps_liftFsExpr_cap e h.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftFsExpr_cap l h.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM p h.2.1,
        exprOps_liftFsExpr_cap mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftFsExpr_cap l h.1, exprOps_liftFsExpr_cap z h.2.1,
        compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM f h.2.2⟩

end LiftFsCapOps

private theorem fs_exprOps_pkLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) :=
  ⟨rfl, by show pureCodeCapB (.pbytesLit 32 _) = true; simp [pureCodeCapB, compLitK, vecU8, toU8, pk.bytes.toList_length], trivial⟩

private theorem fs_exprOps_idKeyLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) :=
  ⟨rfl, by show pureCodeCapB (.pbytesLit 32 _) = true; simp [pureCodeCapB, compLitK, vecU8, toU8, ik.publicKey.bytes.toList_length], trivial⟩

private theorem fs_exprOps_optBytesEq_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base (.bytes 32)))) (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fs_exprOps_eqFig8PubAd_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.fig8PubAdT) (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (eqFig8PubAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩,
   ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, ⟨rfl, ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩⟩⟩⟩,
   ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, fs_exprOps_optBytesEq_cap _ _ trivial trivial⟩⟩

private theorem fs_exprOps_lPubOf_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) (hc : ExprOps fsCapPred cV) :
    ExprOps fsCapPred (lPubOfExpr ℓ Pt C encT cV) := by
  dsimp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, ExprOps]
  exact ⟨hc, ⟨rfl, rfl, trivial, by show pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true; simp [pureCodeCapB, compLitK], trivial⟩, trivial, trivial, trivial, trivial, trivial⟩

private theorem fs_exprOps_lHeader_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT) (ha : ExprOps fsCapPred aE) :
    ExprOps fsCapPred (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩; repeat' first | exact fs_exprOps_pkLit_cap _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_exprOps_eqWireSignalHdr_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSignalHdrT) (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (eqWireSignalHdrExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, fs_exprOps_optBytesEq_cap _ _ trivial trivial⟩

private theorem fs_exprOps_aeadKEnc_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  repeat' first | exact fs_exprOps_pkLit_cap _ | exact fs_exprOps_idKeyLit_cap _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_exprOps_aeadKDec_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  have hlit8 : pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true := by simp [pureCodeCapB, compLitK]
  repeat' first | exact fs_exprOps_idKeyLit_cap _ | exact fs_exprOps_eqWireSignalHdr_cap _ _ trivial (fs_exprOps_lHeader_cap _ trivial) | exact hlit8 | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_compOps_sampleIdeal_cap {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), CompOps fsCapPred (sampU (Γ := Γ) b)) :
    CompOps fsCapPred (sampleIdealComp ℓ Pt C encT sampU) := by
  have hSer : ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (signalEncodeSerOnlyExpr ℓ Pt C encT) := by
    dsimp only [signalEncodeSerOnlyExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
    repeat' first | exact fs_exprOps_idKeyLit_cap _ | refine ⟨?_, ?_⟩ | rfl | trivial
  dsimp only [sampleIdealComp, Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp, saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, CompOps, ExprOps]
  repeat' first | exact hU _ | exact fs_exprOps_lHeader_cap _ trivial | exact (exprOps_renameM (signalEncodeSerOnlyExpr ℓ Pt C encT) _).2 hSer | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_exprOps_aeadREnc_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (aeadREncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadREncExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2 (fs_exprOps_aeadKEnc_cap idOf) | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_exprOps_aeadRDec_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (aeadRDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadRDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2 (fs_exprOps_aeadKDec_cap idOf) | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_exprOps_hybOpMacro_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · dsimp only [hybOpMacro, chainGenExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
    exact ⟨trivial, ⟨rfl, trivial, by show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK], trivial⟩, ⟨rfl, trivial, by show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK], trivial⟩⟩
  · exact fs_exprOps_aeadREnc_cap idOf
  · exact fs_exprOps_aeadRDec_cap idOf
  · trivial
  · exact fs_exprOps_eqFig8PubAd_cap _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
  · trivial

private theorem fs_exprOps_swOpMacro_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (swOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact fs_exprOps_aeadKEnc_cap idOf
  · exact fs_exprOps_aeadKDec_cap idOf
  · exact trivial
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fs_exprOps_eqFig8PubAd_cap _ _ trivial trivial⟩
  · exact ⟨rfl, trivial, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_aeadREnc_cap idOf
  · exact fs_exprOps_aeadRDec_cap idOf
  · exact trivial
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fs_exprOps_eqFig8PubAd_cap _ _ trivial trivial⟩
  · exact ⟨rfl, trivial, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
  · exact ⟨rfl, trivial, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨by show pureCodeCapB (.bytesLit 66 (lIds idOf 1).toList) = true; simp [pureCodeCapB, compLitK, (lIds idOf 1).toList_length], trivial⟩,
      ⟨by show pureCodeCapB (.bytesLit 66 (lIds idOf 0).toList) = true; simp [pureCodeCapB, compLitK, (lIds idOf 0).toList_length], trivial⟩⟩
  · exact fs_exprOps_lHeader_cap _ trivial
  · exact fs_exprOps_eqWireSignalHdr_cap _ _ trivial trivial
  · exact ⟨rfl, trivial⟩

private theorem compOps_prgZeroSamp_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with (_ | ⟨⟩) | (_ | _ | (_ | _))
  · exact nomatch ‹_›
  · dsimp only [prgZeroMacroBundle]; refine fs_compOps_sampleIdeal_cap _ ?_; intro _ _; trivial
  all_goals trivial

private theorem compOps_multiSamp_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [multiMacroBundle]; refine fs_compOps_sampleIdeal_cap _ ?_; intro _ _; trivial
  all_goals trivial

private theorem compOps_slotSwSamp_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [slotSwMacroBundle]; refine fs_compOps_sampleIdeal_cap _ ?_; intro _ _; trivial
  · trivial
  · trivial
  · exact ⟨trivial, trivial, trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩
  · trivial

end CodeCapMacroOps

section Fig8CodeCapMacroOps

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

private theorem fig8_exprOps_pkLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.ReductionDsl.Fig8Atomic.pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) :=
  ⟨rfl, by show pureCodeCapB (.pbytesLit 32 _) = true; simp [pureCodeCapB, compLitK, vecU8, toU8, pk.bytes.toList_length], trivial⟩

private theorem fig8_exprOps_idKeyLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.ReductionDsl.Fig8Atomic.idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) :=
  ⟨rfl, by show pureCodeCapB (.pbytesLit 32 _) = true; simp [pureCodeCapB, compLitK, vecU8, toU8, ik.publicKey.bytes.toList_length], trivial⟩

private theorem fig8_exprOps_optBytesEq_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (.base (.bytes 32)))) (hx : ExprOps fig8CapPred x) (hy : ExprOps fig8CapPred y) :
    ExprOps fig8CapPred (Computational.Proofs.ReductionDsl.Fig8Atomic.optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fig8_exprOps_chainGen_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ BV256) (hck : ExprOps fig8CapPred ck) :
    ExprOps fig8CapPred (Computational.Proofs.ReductionDsl.Fig8Atomic.chainGenExpr ℓ Pt C Dh encPt encT lam ck) := by
  dsimp only [Computational.Proofs.ReductionDsl.Fig8Atomic.chainGenExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opSym, ExprOps]
  exact ⟨hck, ⟨rfl, trivial, by show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK], trivial⟩,
    ⟨rfl, trivial, by show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK], trivial⟩⟩

private theorem fig8_exprOps_appAux_cap {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b) (arg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (vAux : Var Γ (.prod IdKey IdKey)) (hf : ExprOps fig8CapPred f) (harg : ExprOps fig8CapPred arg) :
    ExprOps fig8CapPred (appAux ℓ Pt C Dh encPt encT lam f arg vAux) := ⟨harg, (exprOps_renameM f _).2 hf⟩

private theorem fig8_exprOps_unitsPow_cap : ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k)
  | 0, _ => ⟨trivial, trivial⟩
  | k + 1, _ => ⟨fig8_exprOps_unitsPow_cap k, trivial, trivial⟩

private theorem fig8_exprOps_fsSend_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (fsSendExpr ℓ Pt C Dh encPt encT lam) := by
  have hEnc : ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (aeadEncExpr ℓ Pt C Dh encPt encT lam) := by
    dsimp only [aeadEncExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure, Computational.Proofs.ReductionDsl.Fig8Atomic.opSym,
      Computational.Proofs.ReductionDsl.Fig8Atomic.opPtEncPk, ExprOps]
    repeat' first | exact fig8_exprOps_pkLit_cap _ | refine ⟨?_, ?_⟩ | rfl | trivial
  dsimp only [fsSendExpr, ExprOps]
  repeat' first | exact fig8_exprOps_chainGen_cap _ trivial | refine fig8_exprOps_appAux_cap _ _ _ hEnc ?_ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fig8_exprOps_fsRecv_cap (B0 B : ℕ) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B) := by
  have hlit8 : pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true := by simp [pureCodeCapB, compLitK]
  have hPub : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ wireSaltCtT),
      ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) e →
      ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr ℓ Pt C Dh encPt encT lam e) := fun _ he => by
    dsimp only [Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure, ExprOps]
    exact ⟨he, ⟨rfl, rfl, trivial, hlit8, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  have hDec : ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (aeadDecExpr ℓ Pt C Dh encPt encT lam) := by
    dsimp only [aeadDecExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure, Computational.Proofs.ReductionDsl.Fig8Atomic.opSym,
      Computational.Proofs.ReductionDsl.Fig8Atomic.opPtEncPk, ExprOps]
    have h8 : fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (.inl (.inl (.bytesLit 8 (List.replicate 8 0#8)))) := hlit8
    repeat' first | exact fig8_exprOps_pkLit_cap _ | exact fig8_exprOps_optBytesEq_cap _ _ trivial trivial | exact h8 | refine ⟨?_, ?_⟩ | rfl | trivial
  dsimp only [fsRecvExpr, ExprOps]
  repeat' first | exact hPub _ trivial | exact fig8_exprOps_unitsPow_cap 15 | exact fig8_exprOps_chainGen_cap _ trivial | refine fig8_exprOps_appAux_cap _ _ _ hDec ?_ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fig8_exprOps_eqM_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (eqMExpr ℓ Pt C Dh encPt encT lam) :=
  ⟨⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, fig8_exprOps_optBytesEq_cap _ _ trivial trivial, ⟨rfl, trivial, trivial⟩⟩

private theorem exprOps_smOpMacro_cap (o : SMOp) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (smOpMacro ℓ Pt C Dh encPt encT lam o) := by
  cases o with
  | eqMsg => exact fig8_exprOps_eqM_cap
  | eqCt => exact ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, ⟨rfl, trivial, trivial⟩⟩⟩, ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩⟩
  | blank => exact ⟨trivial, rfl, trivial⟩
  | _ => trivial

private theorem exprOps_ckaOpMacro_cap (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) := by
  cases o with
  | ckaInitA => exact ⟨rfl, trivial, rfl, trivial⟩
  | ckaSend => exact ⟨trivial, ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial, trivial⟩, ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial⟩⟩
  | ckaReceive => exact ⟨trivial, ⟨trivial, rfl, trivial⟩, ⟨trivial, rfl, trivial, trivial⟩⟩
  | prngUp => exact ⟨rfl, rfl, trivial⟩
  | fsInitSender => exact ⟨trivial, trivial⟩
  | fsInitReceiver => exact ⟨trivial, trivial, trivial⟩
  | fsSend => exact fig8_exprOps_fsSend_cap
  | fsReceive B => exact fig8_exprOps_fsRecv_cap B0 B
  | eqT | eqI | lamI => exact ⟨rfl, trivial⟩
  | eqM => exact fig8_exprOps_eqM_cap
  | eqE => exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
  | defaultE => exact ⟨trivial, ⟨⟨by show pureCodeCapB (.bytesLit 32 []) = true; simp [pureCodeCapB, compLitK], trivial⟩, ⟨rfl, trivial⟩⟩, ⟨rfl, trivial⟩⟩
  | _ => trivial

private theorem exprOps_ckaOpMacro_compilers_cap [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesCompilers.ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) := by
  cases o with
  | ckaInitA => exact ⟨rfl, trivial, rfl, trivial⟩
  | ckaSend => exact ⟨trivial, ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial, trivial⟩, ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial⟩⟩
  | ckaReceive => exact ⟨trivial, ⟨trivial, rfl, trivial⟩, ⟨trivial, rfl, trivial, trivial⟩⟩
  | prngUp => exact ⟨rfl, rfl, trivial⟩
  | fsInitSender => exact ⟨trivial, trivial⟩
  | fsInitReceiver => exact ⟨trivial, trivial, trivial⟩
  | fsSend => exact fig8_exprOps_fsSend_cap
  | fsReceive B => exact fig8_exprOps_fsRecv_cap B0 B
  | eqT | eqI | lamI => exact ⟨rfl, trivial⟩
  | eqM => exact fig8_exprOps_eqM_cap
  | eqE => exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
  | defaultE => exact ⟨trivial, ⟨⟨by show pureCodeCapB (.bytesLit 32 []) = true; simp [pureCodeCapB, compLitK], trivial⟩, ⟨rfl, trivial⟩⟩, ⟨rfl, trivial⟩⟩
  | _ => trivial

private theorem exprOps_fig8SplitIn_cap (idOf : Party → IdentityKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) :=
  ⟨trivial, fig8_exprOps_idKeyLit_cap _, fig8_exprOps_idKeyLit_cap _⟩

private theorem exprOps_fig8SplitIn_adapters_cap (idOf : Party → IdentityKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) :=
  ⟨trivial, fig8_exprOps_idKeyLit_cap _, fig8_exprOps_idKeyLit_cap _⟩

private theorem exprOps_fig8AdaptQDF_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptQDF, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | trivial

private theorem exprOps_fig8AdaptQDF_adapters_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQDF, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | trivial

private theorem exprOps_fig8AdaptRDF_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptRDF, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | trivial

private theorem exprOps_fig8AdaptRDF_adapters_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptRDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptRDF, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | trivial

section SingleAndMultiCompilers
variable [SampleableType Pt]

private theorem redOps_compileSmDFAtomic_cap (idOf : Party → IdentityKey) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  redOps_guardRed _ _ _ _ _ (redOps_compilePureAuxRed _ _ R exprOps_smOpMacro_cap (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQDF_cap exprOps_fig8AdaptRDF_cap trivial trivial) trivial trivial trivial

private theorem redOps_compileCkaDFAtomic_cap (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _ (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_cap idOf B0) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQDF_cap exprOps_fig8AdaptRDF_cap trivial trivial) trivial trivial trivial

private theorem redOps_compilePrngDFAtomic_cap (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _ (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_cap idOf B0) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQDF_cap exprOps_fig8AdaptRDF_cap trivial trivial) trivial trivial trivial

private theorem redOps_compileFsDFAtomic_cap (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _ (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_cap idOf B0) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQDF_cap exprOps_fig8AdaptRDF_cap trivial trivial) trivial trivial trivial

private theorem compOps_runLazyPubSess_cap {sTy : Ty (atomicSig ℓ Pt)}
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    {trS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [.prod ReductionDsl.fig8PubAdT PlainT, sTy] (.prod (.opt ReductionDsl.lctT) sTy)}
    {chS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [.prod ReductionDsl.fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt ReductionDsl.lctT) sTy)}
    {csS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [.unit, sTy] (.prod (.opt ReductionDsl.fsSendStT) sTy)}
    {crS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [.unit, sTy] (.prod (.opt (.prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT)) sTy)}
    {dlS ijS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [.prod ReductionDsl.fig8PubAdT ReductionDsl.lctT, sTy] (.prod (.opt (ReductionDsl.fsRrT PlainT)) sTy)}
    (hInit : CompOps fig8CapPred mkInit) (htr : CompOps fig8CapPred trS) (hch : CompOps fig8CapPred chS)
    (hcs : CompOps fig8CapPred csS) (hcr : CompOps fig8CapPred crS) (hdl : CompOps fig8CapPred dlS) (hij : CompOps fig8CapPred ijS) (g : FSAEADTag) :
    CompOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g) := by
  have hens : ∀ {Δ} (ξ : ∀ ⦃u⦄, Var [.opt sTy] u → Var Δ u), CompOps fig8CapPred ((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).renameM ξ) :=
    fun ξ => (compOps_renameM _ ξ).2 ⟨trivial, (compOps_renameM mkInit _).2 hInit, trivial⟩
  have hmap : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {o : Expr _ Γ (.opt (ReductionDsl.fsRrT PlainT))} {p : Expr _ Γ lpubT},
      ExprOps fig8CapPred o → ExprOps fig8CapPred p → ExprOps fig8CapPred (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam o p) :=
    fun h1 h2 => ⟨h1, trivial, trivial, trivial, trivial, trivial, trivial, (exprOps_renameM _ _).2 ((exprOps_renameM _ _).2 ((exprOps_renameM _ _).2 h2)), trivial⟩
  cases g with
  | tr => exact ⟨trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM trS _).2 htr, trivial, trivial, trivial⟩
  | ch => exact ⟨trivial, hens _, ⟨⟨trivial, trivial⟩, trivial, trivial⟩, (compOps_renameM chS _).2 hch, trivial, trivial, trivial⟩
  | cs => exact ⟨trivial, hens _, (compOps_renameM csS _).2 hcs, trivial, trivial, trivial⟩
  | cr => exact ⟨trivial, hens _, (compOps_renameM crS _).2 hcr, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  | dl => exact ⟨exprOps_liftFsExpr_cap _ (fs_exprOps_lPubOf_cap _ trivial), ⟨trivial, trivial⟩, trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM dlS _).2 hdl, trivial, hmap trivial trivial, trivial, trivial⟩
  | ij => exact ⟨exprOps_liftFsExpr_cap _ (fs_exprOps_lPubOf_cap _ trivial), ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM ijS _).2 hij, trivial, hmap trivial trivial, trivial, trivial⟩

private theorem redOps_compileFsMultiDFAtomic_cap (idOf : Party → IdentityKey) (stage la : Bool) (j qep qR B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) := by
  have hRouter : ∀ g : FSHdrTag, CompOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR g) := fun g => by
    have hPrg : ∀ {Γ t} (c : Comp _ _ Γ t), CompOps fig8CapPred (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) c)) :=
      fun c => compOps_liftFsCoinComp_cap _ (compOps_compilePureComp _ (fs_exprOps_hybOpMacro_cap idOf) (compOps_prgZeroSamp_cap idOf) (fun g' => nomatch g') c)
    have hMulti : ∀ {Γ t} (c : Comp _ _ Γ t), CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c) :=
      fun c => compOps_compilePureComp _ (fs_exprOps_hybOpMacro_cap idOf) (compOps_multiSamp_cap idOf) (fun g' => by cases g' <;> trivial) c
    have hSlot : ∀ {qTy rTy} (qSim : ℕ) (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt))),
        CompOps fsCapPred c → CompOps fig8CapPred (liftSlotHybStep ℓ Pt C Dh encPt encT idOf lam stage qSim c) := fun qSim c hc =>
      ⟨compOps_substQueryComp (fun s _ e he => compOps_liftBaseSamp_cap s e he)
        (fun g' => by cases g' <;> exact ⟨⟨trivial, trivial⟩, (compOps_renameM _ _).2 (compOps_liftNoQuerySlotComp_cap .none .none (by trivial) (by trivial) _ (compOps_compilePureComp _ (fs_exprOps_swOpMacro_cap idOf) (compOps_slotSwSamp_cap idOf) (fun g'' => by cases g'' <;> trivial) _)), trivial, trivial, trivial, trivial⟩)
        (.snd (.var (.succ .zero))) (fun ⦃_⦄ v => by cases v with | zero => trivial | succ w => cases w with | zero => trivial | succ w' => nomatch w') (by trivial) _ (compOps_liftFsSlotComp_cap c hc), trivial, trivial, trivial⟩
    have hInitE : ExprOps fig8CapPred (initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam) := exprOps_liftFsExpr_cap _ (exprOps_compilePureExpr _ (fs_exprOps_hybOpMacro_cap idOf) _)
    have hInitR : CompOps fig8CapPred (initRealSessComp ℓ Pt C Dh encPt encT idOf lam) := ⟨trivial, hInitE⟩
    have hCrR : CompOps fig8CapPred (realCrStep ℓ Pt C Dh encPt encT lam) := ⟨trivial, trivial⟩
    have hInitS : CompOps fig8CapPred (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam) := ⟨trivial, hInitE, trivial, trivial⟩
    have hSlotCs : ∀ qSim, CompOps fig8CapPred (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la) := fun _ => ⟨trivial, (compOps_renameM _ _).2 (hPrg _), trivial, trivial, trivial⟩
    have hCrS : CompOps fig8CapPred (slotCrStep ℓ Pt C Dh encPt encT lam) := ⟨trivial, trivial⟩
    have hRStep : ∀ jPosR mSlotR qSim g₀, CompOps fig8CapPred (runLazyPubSess ℓ Pt C Dh encPt encT lam (initRealSessComp ℓ Pt C Dh encPt encT idOf lam) (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR) (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR) (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la) (realCrStep ℓ Pt C Dh encPt encT lam) (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la) (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la) g₀) :=
      fun _ _ _ g₀ => compOps_runLazyPubSess_cap hInitR (hPrg _) (hPrg _) (hPrg _) hCrR (hPrg _) (hPrg _) g₀
    have hSStep : ∀ qSim N g₀, CompOps fig8CapPred (runLazyPubSess ℓ Pt C Dh encPt encT lam (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam) (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N) (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N) (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la) (slotCrStep ℓ Pt C Dh encPt encT lam) (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) g₀) :=
      fun qSim _ g₀ => compOps_runLazyPubSess_cap hInitS (hSlot qSim _ (hMulti _)) (hSlot qSim _ (hMulti _)) (hSlotCs qSim) hCrS (hSlot qSim _ (hMulti _)) (hSlot qSim _ (hMulti _)) g₀
    unfold routerQueryMacro
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ?_, ?_⟩ <;> cases stage
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hSStep _ _ _), trivial, trivial, ⟨trivial, trivial, trivial⟩⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hRStep _ _ _ _), trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hRStep _ _ _ _), trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hSStep _ _ _), trivial, trivial, ⟨trivial, trivial, trivial⟩⟩
  unfold compileFsMultiDFAtomic; split_ifs
  · exact redOps_substQueryRed _ _ _ _ ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ (fun _ _ _ he => he) hRouter
      (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_compilers_cap idOf B0) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial)
        (exprOps_fig8SplitIn_adapters_cap idOf) trivial exprOps_fig8AdaptQDF_adapters_cap exprOps_fig8AdaptRDF_adapters_cap trivial trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

end SingleAndMultiCompilers
end Fig8CodeCapMacroOps

local macro "clamped_df_cap_tac " pf:term : tactic => `(tactic|
  (rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily;
   split_ifs <;> rw [v1SessionRedsHaltedRaw_eq];
   · exact $pf;
   · dsimp only [clampSessionCostedReductions, clampDFRed, clampDFFsRed];
     split_ifs <;> [exact $pf; exact redOps_dummyFig8SmDFRed _ _ _ _ _ _ _ _]))

section ConcreteCodeCapRedOps
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private theorem redOps_redFSAuthDFCasePaperMulti_cap {ℓ : ℕ} {C : Crypto}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    (idOf : Party → IdentityKey) {lam : Pt} (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL t) := by
  dsimp only [redFSAuthDFCasePaperMultiAtomicProg, redFSAuthDFShiftedDir2PaperMultiAtomicProg,
    redFSAuthDFShiftedPaperMultiAtomicProg, redFSAuthDFPaperMultiAtomicProg, dummyFsStage2AtomicProg]
  split_ifs <;> first
    | exact redOps_compileFsMultiDFAtomic_cap (Pt := Pt) idOf stage la _ _ _ _ _
    | exact redOps_compileFsDFAtomic_cap (Pt := Pt) idOf 0 _

private theorem redOps_redFSAuthDFPaperMultiBucket_cap {ℓ : ℕ} {C : Crypto}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    (idOf : Party → IdentityKey) {lam : Pt} (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (par : Bool) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL par) := by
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

variable (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)

private theorem clamped_challSimDF_capOps :
    RedOps (fun o => fig8CodeCapOpB o = true) (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  split_ifs <;> (rw [v1SessionRedsHaltedRaw_eq]; exact redOps_compileSmDFAtomic_cap (Pt := Pt) _ _)

private theorem clamped_B_cka_capOps (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka tL t) := by
  clamped_df_cap_tac (redOps_compileCkaDFAtomic_cap (Pt := Pt) _ _ _)

private theorem clamped_B_prng_capOps (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng tL t) := by
  clamped_df_cap_tac (redOps_compilePrngDFAtomic_cap (Pt := Pt) _ _ _)

private theorem clamped_B_fs_capOps (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j tL t) := by
  clamped_df_cap_tac (redOps_redFSAuthDFCasePaperMulti_cap (Pt := Pt) _ stage la j _ q _ tL t)

private theorem clamped_B_cka_u_capOps (tL : Option ℕ) (par : Bool) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) := by
  clamped_df_cap_tac (redOps_compileCkaDFAtomic_cap (Pt := Pt) _ _ _)

private theorem clamped_B_prng_u_capOps (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u tL par t) := by
  clamped_df_cap_tac (redOps_redPRNGAuthDFPaperBucketHybrid_cap (Pt := Pt) _ _ q tL par t)

private theorem clamped_B_fs_u_capOps (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u stage la j tL par t) := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper, dummyFsStage2AtomicProg]
    split_ifs
    · exact redOps_redFSAuthDFPaperMultiBucket_cap (Pt := Pt) _ stage la _ _ q _ tL par
    · exact redOps_compileFsDFAtomic_cap (Pt := Pt) _ 0 _
  · dsimp only [clampSessionCostedReductions]
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper, dummyFsStage2AtomicProg]
      split_ifs
      · exact redOps_redFSAuthDFPaperMultiBucket_cap (Pt := Pt) _ stage la _ _ q _ tL par
      · exact redOps_compileFsDFAtomic_cap (Pt := Pt) _ 0 _
    · exact redOps_dummyFig8SmDFRed ℓ C Dh encPt encT lam _ _

end ConcreteCodeCapRedOps

private theorem dynBFs_capOps {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  refine redOps_elimDynRed_of_inst (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) ?_ (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  · rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩
  · rw [dynBFsExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL t]
    exact clamped_B_fs_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q stage la j tL t

private theorem dynBFsU_capOps {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
  refine redOps_elimDynRed_of_inst (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) ?_ (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  · rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩
  · rw [dynBFsUExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL par t]
    exact clamped_B_fs_u_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q stage la j tL par t

/-! ### §3.2 Cost-Light `sessPureOpWK` and Lifted `RedOps` -/

/-- Cost-light `.op` wide-bit bound (`6922 + 2 * cost`) lifted along `.inl` to `atomicSessionOps`. -/
@[expose] def sessPureOpWK (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) (fun _ => 0)) (fun _ => 0)) (fun _ => 0)) (fun _ => 0)

private theorem exprOps_inlOps_vac {S : Sig} {O₁ O₂ : Ops S} {P : O₁.Op → Prop} {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t), ExprOps P e → ExprOps Q (e.inlOps (O₂ := O₂))
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => ⟨hPQ o h.1, exprOps_inlOps_vac hPQ a h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h
  | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprOps_inlOps_vac hPQ a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h | _, _, .pair a b, h
  | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => ⟨exprOps_inlOps_vac hPQ a h.1, exprOps_inlOps_vac hPQ b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h | _, _, .foldrB _ a b c, h
  | _, _, .tset a b c, h => ⟨exprOps_inlOps_vac hPQ a h.1, exprOps_inlOps_vac hPQ b h.2.1, exprOps_inlOps_vac hPQ c h.2.2⟩

private theorem exprOps_inrOps_vac {S : Sig} {O₁ O₂ : Ops S} {P : O₂.Op → Prop} {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inr o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₂ Γ t), ExprOps P e → ExprOps Q (e.inrOps (O₁ := O₁))
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => ⟨hPQ o h.1, exprOps_inrOps_vac hPQ a h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h
  | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprOps_inrOps_vac hPQ a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h | _, _, .pair a b, h
  | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => ⟨exprOps_inrOps_vac hPQ a h.1, exprOps_inrOps_vac hPQ b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h | _, _, .foldrB _ a b c, h
  | _, _, .tset a b c, h => ⟨exprOps_inrOps_vac hPQ a h.1, exprOps_inrOps_vac hPQ b h.2.1, exprOps_inrOps_vac hPQ c h.2.2⟩

private theorem opQTbl_sum_tblPostOps {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {P : (Ops.sum O₁ O₂).Op → Prop} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    (h₁ : TblPostOps (fun o => P (.inl o)) t₁) (h₂ : TblPostOps (fun o => P (.inr o)) t₂) :
    TblPostOps P (OpQTbl.sum t₁ t₂)
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by simpa [OpQTbl.sum] using h
      have hAux : ∀ (opt : Option (OpQ O₁ T' o)) (h1 : opt.isSome = true)
          (h2 : (opt.map fun io => OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec (io.post.inlOps (O₂ := O₂))).isSome = true),
          ExprOps (fun o => P (.inl o)) (opt.get h1).post →
          ExprOps P ((opt.map fun io => OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec (io.post.inlOps (O₂ := O₂))).get h2).post := by
        rintro (none | ⟨io⟩) h1 _ hp
        · exact nomatch h1
        · exact exprOps_inlOps_vac (fun _ hx => hx) io.post hp
      exact hAux (t₁ o) ho h (h₁ o ho)
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by simpa [OpQTbl.sum] using h
      have hAux : ∀ (opt : Option (OpQ O₂ T' o)) (h1 : opt.isSome = true)
          (h2 : (opt.map fun io => OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec (io.post.inrOps (O₁ := O₁))).isSome = true),
          ExprOps (fun o => P (.inr o)) (opt.get h1).post →
          ExprOps P ((opt.map fun io => OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec (io.post.inrOps (O₁ := O₁))).get h2).post := by
        rintro (none | ⟨io⟩) h1 _ hp
        · exact nomatch h1
        · exact exprOps_inrOps_vac (fun _ hx => hx) io.post hp
      exact hAux (t₂ o) ho h (h₂ o ho)

private theorem exprOps_inlOpsE_local {S : Sig} {O₁ O₂ : Ops S} {P : O₁.Op → Prop} {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t), ExprOps P e → ExprOps Q (inlOpsE (O₂ := O₂) e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => ⟨hPQ o h.1, exprOps_inlOpsE_local hPQ a h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h
  | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprOps_inlOpsE_local hPQ a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h | _, _, .pair a b, h
  | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => ⟨exprOps_inlOpsE_local hPQ a h.1, exprOps_inlOpsE_local hPQ b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h | _, _, .foldrB _ a b c, h
  | _, _, .tset a b c, h => ⟨exprOps_inlOpsE_local hPQ a h.1, exprOps_inlOpsE_local hPQ b h.2.1, exprOps_inlOpsE_local hPQ c h.2.2⟩

private theorem compOps_inlOpsC_local {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {P : O₁.Op → Prop} {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t), CompOps P c → CompOps Q (inlOpsC (O₂ := O₂) c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_inlOpsE_local hPQ e h
  | _, _, .bind c k, h => ⟨compOps_inlOpsC_local hPQ c h.1, compOps_inlOpsC_local hPQ k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => ⟨exprOps_inlOpsE_local hPQ b h.1, compOps_inlOpsC_local hPQ c h.2.1, compOps_inlOpsC_local hPQ d h.2.2⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h => ⟨exprOps_inlOpsE_local hPQ e h.1, compOps_inlOpsC_local hPQ b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h => ⟨exprOps_inlOpsE_local hPQ l h.1, compOps_inlOpsC_local hPQ p h.2.1, exprOps_inlOpsE_local hPQ mk h.2.2⟩
  | _, _, .foldM _ l z f, h => ⟨exprOps_inlOpsE_local hPQ l h.1, exprOps_inlOpsE_local hPQ z h.2.1, compOps_inlOpsC_local hPQ f h.2.2⟩

private theorem compOps_dropSamplePtC_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} {P : O.Op → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact hc | exact nomatch h
  | _, _, .bind c k, h, hc => by simp only [noSamp, Bool.and_eq_true] at h; exact ⟨compOps_dropSamplePtC_local c h.1 hc.1, compOps_dropSamplePtC_local k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by simp only [noSamp, Bool.and_eq_true] at h; exact ⟨hc.1, compOps_dropSamplePtC_local c h.1 hc.2.1, compOps_dropSamplePtC_local d h.2 hc.2.2⟩
  | _, _, .iter _ _ b, h, hc | _, _, .findM _ _ b, h, hc | _, _, .anyM _ _ b, h, hc | _, _, .mapM _ _ b, h, hc => ⟨hc.1, compOps_dropSamplePtC_local b h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc => ⟨hc.1, compOps_dropSamplePtC_local p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ fn, h, hc => ⟨hc.1, hc.2.1, compOps_dropSamplePtC_local fn h hc.2.2⟩

private theorem reSamp_liftFig8_opWK_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd rIn aIn aOut out}
    (hOps : RedOps (fun o => fig8CodeCapOpB o = true) R₀) :
    RedOps (fun o => sessPureOpWK ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o ≤ 160000)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))) := by
  let P_sess : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    fun o => sessPureOpWK ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o ≤ 160000
  have hTbl : TblPostOps P_sess (sessTblL ℓ Pt W C K Dh encPt encT decT lam) :=
    opQTbl_sum_tblPostOps _ _ (opQTbl_sum_tblPostOps _ _ (opQTbl_sum_tblPostOps _ _ (opQTbl_sum_tblPostOps _ _
      (fun _ h => nomatch h) (opQTbl_sum_tblPostOps _ _ (fun o _ => by cases o; trivial) (fun o _ => by cases o <;> trivial)))
      (fun o _ => by cases o <;> trivial)) (opQTbl_sum_tblPostOps _ _ (fun o _ => by cases o; trivial) (fun o _ => by cases o <;> trivial)))
      (fun o _ => by cases o <;> trivial)
  have hStep : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) (hNS),
      CompOps (fun o => fig8CodeCapOpB o = true) c → CompOps P_sess (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ hNS)) := fun c hNS hc => by
    refine (compOps_reSampC f P_sess _).2 (compOps_dropSamplePtC_local _ hNS (compOps_liftC hTbl _ (CompOps.mono (fun _ hx => Or.inr hx) _
      (compOps_inlOpsC_local (P := fun o => P_sess (.inl o)) (fun _ hx => hx) _ (compOps_inlOpsC_local (fun o ho => ?_) c hc)))))
    rcases o with (p | _) | _
    · have hp := pureCodeCapB_cost_le (Pt := Pt) hℓ ho; change 6922 + 2 * (atomicPureOps ℓ Pt).cost p ≤ 160000; omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  exact ⟨hStep R₀.init _ hOps.1, hStep R₀.handle _ hOps.2.1, hStep R₀.finish _ hOps.2.2⟩

/-! ### §3.3 `CodecSmall` & `cP = 5700` for `dynFig8SmDFCodecCode`, plus `Fig8BaseQCCaps` -/

private theorem dynFig8SmDFCodecCode_des_cases {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    (t = .unit ∧ cc.des t = Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ∧ cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial) ∨
    (t = .bool ∧ cc.des t = Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧ cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial) ∨
    (t = dynInTy .unit ∧ cc.des t = Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ∧ cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) ∨
    (cc.des t = fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw0 ∧ cc.desLen t = fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw0) := by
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

private theorem dynFig8SmDFCodecCode_small {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS) N := by
  refine ⟨fun t o ho => ?_, (fig8SmDFCodecCode_small (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN).2⟩
  rcases dynFig8SmDFCodecCode_des_cases (tD := tD) (tS := tS) hw0 t with ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨hd, hl⟩ <;> (rw [hd]; rw [hl] at ho)
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
  · exact sp_fig8SmDFQDesCode hw0 hwN h512 hPtN hℓN o ho

private theorem dynFig8SmDFCodecCode_desLen_le {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).desLen t ≤ 3600 := by
  rcases dynFig8SmDFCodecCode_des_cases (tD := tD) (tS := tS) hw0 t with ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hl⟩
  · refine hl.le.trans ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .unit trivial)).le.trans (by dsimp only [sLayPtPlainLen]; omega))
  · refine hl.le.trans ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .bool trivial)).le.trans (by dsimp only [sLayPtPlainLen]; omega))
  · refine hl.le.trans ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩)).le.trans (by dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]; omega))
  · rw [hl]; exact fig8SmDFDesLen_le (ℓ := ℓ) (Pt := Pt) hw0 (.sum .unit .unit)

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

private theorem fig8_hWidth_fsAns {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) : ∀ g₀, fsAnsCap ℓ q n g₀ ≤ 2 ^ 192 := by
  have htot : Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le (fig8_hWidth hWin hℓ hW) (Nat.pow_le_pow_right (by decide) hWin.2)).le
  have hHB_hmax : fig8HB ℓ n ≤ Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q := by unfold Hmax; exact Nat.le_add_right _ _
  have hQM : sessQueryMaxF8 ℓ n ≤ fig8HB ℓ n := (Nat.le_add_right _ 64).trans (Nat.le_add_right _ _)
  have hTS : 48 * ℓ + 2 ^ 28 * (q + 2) ≤ fig8TS ℓ w n q :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.add_pos_right (9 * w) (by decide)))).trans
      ((Nat.le_add_left _ (192 * n)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2048)))
  have hBound : sessQueryMaxF8 ℓ n + (48 * ℓ + 2 ^ 28 * (q + 2)) ≤ 2 ^ 192 :=
    (Nat.add_le_add hQM hTS).trans ((Nat.add_le_add_right hHB_hmax _).trans htot)
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  intro g₀; refine le_trans ?_ hBound
  clear hWin hW htot hHB_hmax hQM hTS hBound
  cases g₀ <;> dsimp only [fsAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

private theorem outerDF_hWidth_consequences {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) : outerFB ℓ n ≤ 2 ^ 192 ∧ outerHB ℓ n ≤ 2 ^ 192 ∧
    (∀ g₀, fig8DFAnsCap ℓ q n g₀ ≤ 2 ^ 192) := by
  have htot : Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le (outerDF_hWidth (qep := qep) hWin hℓ hW) (Nat.pow_le_pow_right (by decide) hWin.2)).le
  have hD : outerDFDelta ℓ n q ≤ (q + 2) * outerDFDelta ℓ n q := Nat.le_mul_of_pos_left _ (by omega)
  have hHD : outerHB ℓ n + outerDFDelta ℓ n q ≤ 2 ^ 192 := by unfold Hmax at htot; omega
  have hDl : 4096 * ℓ + 35 * (2 ^ 40 * (q + 2)) ≤ outerDFDelta ℓ n q := by dsimp only [outerDFDelta, outerDFTD, outerPhaseCostCap]; omega
  have hHB : outerHB ℓ n ≤ 2 ^ 192 := le_trans (Nat.le_add_right _ _) hHD
  refine ⟨le_trans (by dsimp only [outerHB]; omega) hHB, hHB, fun g₀ => ?_⟩
  have hBound : sessQueryMaxF8 ℓ n + (4096 * ℓ + 35 * (2 ^ 40 * (q + 2))) ≤ 2 ^ 192 :=
    (Nat.add_le_add (by dsimp only [outerHB, outerFB]; omega) hDl).trans hHD
  refine le_trans ?_ hBound
  clear hWin hW htot hD hHD hDl hHB hBound
  cases g₀ <;> dsimp only [fig8DFAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

section QCCaps
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

private theorem mkBaseQCCaps_of_pointwise {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (qcAt : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hEq : ∀ g, qc.gQ g = (qcAt g).gQ g ∧ qc.lQ g = (qcAt g).lQ g ∧ qc.rQ g = (qcAt g).rQ g)
    (hW : ∀ g, QueryW (2 ^ 192) (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (qcAt g)))
    (hL : ∀ g, QueryL 4225 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (clampQueryCode sessSmallTag (qcAt g))))
    (hR : QueryR 32 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc)) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc :=
  ⟨⟨fun g => by obtain ⟨hg, hl, hr⟩ := hEq g; have h := (hW g).primW g; dsimp only [reSampQC] at h ⊢; rwa [hg, hl, hr]⟩,
   ⟨fun g => by obtain ⟨_, hl, _⟩ := hEq g; have h := (hL g).len_le g; dsimp only [reSampQC, clampQueryCode] at h ⊢; rwa [hl]⟩,
   hR⟩

omit [BitCodec Pt] in
include hℓ in
private theorem capAt_le_192 {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) :
    (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) ≤ 2 ^ 192 := by
  cases sessOpOfBaseTag g with
  | none => exact Nat.zero_le _
  | some o =>
      dsimp only
      have h1 := sessOpAnsCap_le_primCap ℓ o
      have h2 : 18 * 10 ^ 6 + 2 ^ 23 ≤ 2 ^ 192 := by norm_num
      omega

private theorem dfChalQC_tight_fields {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (capTag : ReductionDsl.SMTagDF → ℕ) (capNat : ℕ)
    (g₀ : ReductionDsl.SMTagDF) :
    (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).gQ g₀ =
      (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).gQ g₀ ∧
    (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).lQ g₀ =
      (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).lQ g₀ ∧
    (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ =
      (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).rQ g₀ := by
  cases g₀ <;> exact ⟨rfl, rfl, rfl⟩

include hℓ hPt in
private theorem ckaOpCapQC_caps [Inhabited Pt] : Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
    (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  let capFor (g : (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)).Tag) : ℕ :=
    match g with | .inr (.inr _) => ckaPrngAnsCap | _ => match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := fun g => by
    rcases g with g₁ | (g₂ | _)
    · exact capAt_le_192 hℓ C K Dh encPt encT decT lam (.inl g₁)
    · exact capAt_le_192 hℓ C K Dh encPt encT decT lam (.inr (.inl g₂))
    · change 2048 ≤ 2 ^ 192; norm_num
  have hEq : ∀ g,
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap).gQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g)).gQ g ∧
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap).lQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g)).lQ g ∧
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap).rQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g)).rQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _) <;> [exact nomatch hh; exact nomatch hh; exact nomatch hh; exact nomatch hh; exact nomatch hh; exact ⟨rfl, rfl, rfl⟩]
    · exact ⟨rfl, rfl, rfl⟩
  exact mkBaseQCCaps_of_pointwise hWin C K Dh encPt encT decT lam _ (fun g => ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g)) hEq
    (fun g => ckaSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (hcapFor g))
    (fun g => ckaSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 le_rfl)
    ⟨fun g => by obtain ⟨_, _, hr⟩ := hEq g; have h := (ckaSessQueryCode_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 (by decide : 3 ≤ 32)).req_le g; dsimp only [reSampQC] at h ⊢; rwa [hr]⟩

include hℓ hPt in
private theorem prngQC_caps : Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
    (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  let capFor (g : (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)).Tag) : ℕ :=
    match g with | .inr (.inr _) => ckaPrngAnsCap | _ => match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := fun g => by
    rcases g with g₁ | (g₂ | _)
    · exact capAt_le_192 hℓ C K Dh encPt encT decT lam (.inl g₁)
    · exact capAt_le_192 hℓ C K Dh encPt encT decT lam (.inr (.inl g₂))
    · change 2048 ≤ 2 ^ 192; norm_num
  have hEq : ∀ g,
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).gQ g =
        (prngSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g)).gQ g ∧
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).lQ g =
        (prngSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g)).lQ g ∧
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).rQ g =
        (prngSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g)).rQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _) <;> [exact nomatch hh; exact nomatch hh; exact nomatch hh; exact nomatch hh; exact nomatch hh; exact ⟨rfl, rfl, rfl⟩]
    · exact ⟨rfl, rfl, rfl⟩
  exact mkBaseQCCaps_of_pointwise hWin C K Dh encPt encT decT lam _ (fun g => prngSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g)) hEq
    (fun g => prngSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (hcapFor g))
    (fun g => prngSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 le_rfl)
    ⟨fun g => by obtain ⟨_, _, hr⟩ := hEq g; have h := (prngSessQueryCode_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 (by decide : 3 ≤ 32)).req_le g; dsimp only [reSampQC] at h ⊢; rwa [hr]⟩

include hℓ hPt in
private theorem fsQC_caps {n qep q : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  have hfsCap : fsCapNat ≤ 2 ^ 192 := by dsimp only [fsCapNat]; norm_num
  have hfsAns := fig8_hWidth_fsAns hWin hℓ hW
  exact mkBaseQCCaps_of_pointwise hWin C K Dh encPt encT decT lam _
    (fun g => fsSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) (fsAnsCap ℓ q n) fsCapNat)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun g => fsSessQueryCode_tight_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (capAt_le_192 hℓ C K Dh encPt encT decT lam g) hfsAns hfsCap)
    (fun g => fsSessQueryCode_tight_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capPrim := _) (capTag := fsAnsCap ℓ q n) (capNat := fsCapNat) hw0 le_rfl)
    ⟨fun g => (fsSessQueryCode_tight_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capPrim := match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) (capTag := fsAnsCap ℓ q n) (capNat := fsCapNat) hw0 (by decide : 3 ≤ 32)).req_le g⟩

include hℓ hPt in
private theorem dfQC_caps [Inhabited Pt] {n qep q : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  obtain ⟨_, _, hdfAns⟩ := outerDF_hWidth_consequences (qep := qep) hWin hℓ hW
  let capFor (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag) : ℕ :=
    match g with | .inr (.inr g₀) => fig8DFAnsCap ℓ q n g₀ | _ => match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := fun g => by
    rcases g with g₁ | (g₂ | g₀)
    · exact capAt_le_192 hℓ C K Dh encPt encT decT lam (.inl g₁)
    · exact capAt_le_192 hℓ C K Dh encPt encT decT lam (.inr (.inl g₂))
    · exact hdfAns g₀
  refine mkBaseQCCaps_of_pointwise hWin C K Dh encPt encT decT lam _
    (fun g => dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g) fig8CapNat) ?_
    (fun g => dfSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (hcapFor g) hf8Cap)
    (fun g => dfSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) (capNat := fig8CapNat) hw0 le_rfl)
    (dfSessQueryCode_opCap_queryR hw0 le_rfl _ _)
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
  · exact nomatch hh
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · cases o <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · rcases s with _ | _ | (_ | _ | _ | _) <;> [exact nomatch hh; exact nomatch hh; exact nomatch hh; exact nomatch hh; exact nomatch hh; exact ⟨rfl, rfl, rfl⟩]
  · have hc := dfChalQC_tight_fields (ℓ := ℓ) (Pt := Pt) hw0 (fig8DFAnsCap ℓ q n) fig8CapNat g₀
    dsimp only [dfSessQueryCode_opCap, mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap,
      dfSessQueryCode, mkSessQueryCodeOfChal]
    exact hc

end QCCaps

/-! ### §3.4 Sum-of-3-Phases `compNodes` (`≤ 32 * (fig8SrcNodes + 9)`) & `compLitW` (`≤ 12 * fig8SrcNodes`) -/

private theorem exprLitW_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) :
    exprLitW (inlOpsE (O₂ := O₂) e) = exprLitW e := by
  induction e with | op _ _ ih => exact ih | _ => simp only [inlOpsE, exprLitW, *]

private theorem compLitW_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) :
    compLitW (inlOpsC (O₂ := O₂) c) = compLitW c := by
  induction c <;> simp only [inlOpsC, compLitW, exprLitW_inlOpsE, *]

private theorem compLitW_reSamp_drop_lift_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (h : noSamp isSamplePt (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K) (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c))) = true) :
    compLitW (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ h)) ≤ 3 * compLitW c := by
  rw [compLitW_reSampC]
  exact (le_of_eq_of_le (compLitW_dropSamplePtC_f8 _ h) ((compLitW_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans
    (by rw [compLitW_inlOpsC, compLitW_inlOpsC])))

private theorem dynFig8SingleRed_lifted_sums {ℓ w n qep q qep' : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd .unit .unit .bool .bool}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded R_stat wT wS q qOut (ratchetCostBudget q qep')) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (dynFig8SingleRed R_stat)))
    compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
    compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 12 * fig8SrcNodes := by
  intro hw0 f R_re
  have hInitN : ∀ {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [.unit] t),
      compNodes (dynPureAuxInit c) ≤ compNodes c + 9 := fun c => by
    cases c with
    | bind c₁ _ => cases c₁ with
      | ret _ => dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split <;> (simp only [compNodes, exprNodes, Expr.v0, compNodes_renameM]; omega)
      | _ => simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, compNodes_renameM]; omega
    | _ => simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, compNodes_renameM]; omega
  have hInitL : ∀ {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [.unit] t),
      compLitW (dynPureAuxInit c) ≤ compLitW c := fun c => by
    cases c with
    | bind c₁ _ => cases c₁ with
      | ret _ => dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split <;> (simp only [compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega)
      | _ => simp only [dynPureAuxInit, compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega
    | _ => simp only [dynPureAuxInit, compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega
  have hInitN' := hInitN R_stat.init; have hInitL' := hInitL R_stat.init
  obtain ⟨hnSum, hlSum⟩ := gRedBounded_src_sums hle hWin hW hB
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W) hw0 (dynFig8SingleRed R_stat)
  have hLI : compLitW R_re.init ≤ 3 * compLitW R_stat.init := (compLitW_reSamp_drop_lift_le f _ _).trans (Nat.mul_le_mul_left 3 hInitL')
  have hLH : compLitW R_re.handle ≤ 3 * compLitW R_stat.handle := compLitW_reSamp_drop_lift_le f _ _
  have hLF : compLitW R_re.finish ≤ 3 * compLitW R_stat.finish := compLitW_reSamp_drop_lift_le f _ _
  dsimp only [R_re, f, dynFig8SingleRed, mkInitOnlyDynRed] at hNI hNH hNF hLI hLH hLF ⊢
  exact ⟨by omega, by omega⟩

section ElimDynSums
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

private theorem exprNodes_elimDynExpr_le (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t) :
    exprNodes (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) ≤ 9 * exprNodes (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e) :=
  Computational.Proofs.WordRAM.Session.ElimDynTransferEval.exprNodes_elimDynExpr_le (pureOpEmbFig8 ℓ Pt C Dh encPt encT lam) idA idB e

private theorem exprLitW_elimDynExpr_eq (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t),
      exprLitW (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) = exprLitW (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e) := by
  have hmk : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : (atomicPureOps ℓ Pt).Op)
      (x : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ((atomicPureOps ℓ Pt).dom p)),
      exprLitW ((pureOpLiftFig8 ℓ Pt C Dh encPt encT lam).mkPure p x) = exprLitW x := fun _ _ => rfl
  intro Γ t e; induction e with
  | op o a ih =>
      rcases o with _ | (isB | odd)
      · exact ih
      · cases isB <;> (
          dsimp only [elimDynExpr, instDynExpr, ↓reduceIte, Bool.false_eq_true]
          rw [hmk, hmk]
          change exprLitW (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a) + 0 = _
          exact (Nat.add_zero _).trans ih)
      · cases odd <;> (
          dsimp only [elimDynExpr, instDynExpr, ↓reduceIte, Bool.false_eq_true]
          rw [hmk]
          change exprLitW (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a) + (0 + 0) = _
          exact (Nat.add_zero _).trans ih)
  | _ => simp only [elimDynExpr, instDynExpr, exprLitW, *]

private theorem compLitW_elimDynComp_eq {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t) :
    compLitW (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) = compLitW (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c) := by
  induction c <;> simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_eq idA idB, *]

private theorem compNodes_liftE_elimDynExpr_le [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW)
    (K : MlKem) (decT : PublicKey → Option Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t),
      compNodes (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K) (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
          (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e)))) ≤
        16 * exprNodes (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e) := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp [elimDynExpr, instDynExpr, inlOpsE, liftE, compNodes, exprNodes]
  | op o a iha =>
      have hexa := exprNodes_elimDynExpr_le idA idB a
      have hinl : exprNodes (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K) (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
          (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a))) = exprNodes (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a) :=
        (exprNodes_inlOpsE_eq _).trans (exprNodes_inlOpsE_eq _)
      have hmkN : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : (atomicPureOps ℓ Pt).Op) (x : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ((atomicPureOps ℓ Pt).dom p)),
          exprNodes ((pureOpLiftFig8 ℓ Pt C Dh encPt encT lam).mkPure p x) = 1 + exprNodes x := fun _ _ => rfl
      rcases o with o | (isB | odd)
      · have hpost := sessTbl_post_nodes_le4 (TEmbed.primL (sessPrimSpec ℓ Pt) W) C K Dh encPt encT decT lam
        change _ ≤ 16 * (1 + exprNodes (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB a))
        dsimp only [elimDynExpr, inlOpsE]
        exact (compNodes_liftE_op_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) hpost _ _).trans
          (Nat.max_le.mpr ⟨(Nat.add_le_add_left (hinl.le.trans hexa) 2).trans (by omega), (Nat.add_le_add_right iha 9).trans (by omega)⟩)
      · cases isB <;> (
          simp only [elimDynExpr, instDynExpr, ↓reduceIte, Bool.false_eq_true]
          conv_lhs => dsimp only [inlOpsE, liftE]
          refine (compNodes_guardQ_le_local _ _ _).trans ?_
          simp only [guardQ, qFree, ↓reduceIte, compNodes, exprNodes, hmkN]; omega)
      · cases odd <;> (
          simp only [elimDynExpr, instDynExpr, hmkN, ↓reduceIte, Bool.false_eq_true]
          conv_lhs => dsimp only [pureOpLiftFig8, inlOpsE, liftE]
          refine (compNodes_guardQ_le_local _ _ _).trans (Nat.max_le.mpr ⟨?_, ?_⟩)
          · dsimp only [exprNodes]
            exact (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (hinl.le.trans hexa) 1) _) 1).trans (by omega)
          · dsimp only [compNodes]
            refine (Nat.add_le_add (Nat.add_le_add_left iha 1) (?_ : _ ≤ 9)).trans (by omega)
            simp only [guardQ, qFree, sessTblL, sessTbl,
              Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
              Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
              Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
              OpQTbl.sum, Option.map, Option.isSome, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
              Bool.not_false, Bool.and_self, compNodes, exprNodes]; omega)
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      have := exprNodes_elimDynExpr_le idA idB a; dsimp only [elimDynExpr, instDynExpr, inlOpsE, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_; simp [compNodes, exprNodes, exprNodes_inlOpsE_eq]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb | pair a b iha ihb
  | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      have := exprNodes_elimDynExpr_le idA idB a; have := exprNodes_elimDynExpr_le idA idB b; dsimp only [elimDynExpr, instDynExpr, inlOpsE, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_; simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq]; omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      have := exprNodes_elimDynExpr_le idA idB a; have := exprNodes_elimDynExpr_le idA idB b; have := exprNodes_elimDynExpr_le idA idB c
      dsimp only [elimDynExpr, instDynExpr, inlOpsE, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_; simp [Comp.wk1, Comp.wk2, compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq]; omega

private theorem compNodes_liftC_elimDynComp_le [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW)
    (K : MlKem) (decT : PublicKey → Option Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ t),
      compNodes (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K) (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
          (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c)))) ≤
        32 * compNodes (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c) := by
  intro Γ t c; induction c with
  | ret e => have := compNodes_liftE_elimDynExpr_le W K decT I idA idB e; simp only [elimDynComp, instDynComp, inlOpsC, liftC, compNodes]; omega
  | bind _ _ ih1 ih2 => simp only [elimDynComp, instDynComp, inlOpsC, liftC, compNodes]; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB b; have := exprNodes_elimDynExpr_le idA idB b
      dsimp only [elimDynComp, instDynComp, inlOpsC]; unfold liftC; split_ifs <;> simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;> omega
  | sample s e =>
      have he := compNodes_liftE_elimDynExpr_le W K decT I idA idB e
      have hexe := exprNodes_elimDynExpr_le idA idB e
      have hinl : exprNodes (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K) (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
          (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e))) = exprNodes (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) :=
        (exprNodes_inlOpsE_eq _).trans (exprNodes_inlOpsE_eq _)
      let e' := inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K) (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
        (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e))
      let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam; let stbl := ptStbl ℓ Pt W I
      change compNodes (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl stbl (.sample s e')) ≤
        32 * (1 + exprNodes (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e))
      simp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · rw [dite_eq_left_of_eq_true (eq_true hs)]
        by_cases hq : qFree tbl e' = true
        · simp only [hq, ↓reduceIte, compNodes]; dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim, e']; exact (Nat.add_le_add_left (hinl.le.trans hexe) 1).trans (by omega)
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]; change 1 + compNodes (liftE _ _ tbl stbl e') + (1 + 1) ≤ _; dsimp only [tbl, stbl, e']; omega
      · rw [dite_eq_right_of_eq_false (eq_false hs)]
        by_cases hq : qFree tbl e' = true
        · simp only [hq, ↓reduceIte, compNodes]; dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim, e']; exact (Nat.add_le_add_left (hinl.le.trans hexe) 1).trans (by omega)
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]; change 1 + compNodes (liftE _ _ tbl stbl e') + (1 + 1) ≤ _; dsimp only [tbl, stbl, e']; omega
  | query g e =>
      have he := compNodes_liftE_elimDynExpr_le W K decT I idA idB e
      have hexe := exprNodes_elimDynExpr_le idA idB e
      have hinl : exprNodes (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K) (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
          (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e))) = exprNodes (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) :=
        (exprNodes_inlOpsE_eq _).trans (exprNodes_inlOpsE_eq _)
      let e' := inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K) (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
        (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e))
      let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam; let stbl := ptStbl ℓ Pt W I
      change compNodes (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl stbl (.query g e')) ≤
        32 * (1 + exprNodes (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e))
      simp only [liftC]
      by_cases hq : qFree tbl e' = true
      · simp only [hq, ↓reduceIte, compNodes]; dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim, e']; exact (Nat.add_le_add_left (hinl.le.trans hexe) 1).trans (by omega)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]; change 1 + compNodes (liftE _ _ tbl stbl e') + (1 + 1) ≤ _; dsimp only [tbl, stbl, e']; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB e; have := exprNodes_elimDynExpr_le idA idB e
      dsimp only [elimDynComp, instDynComp, inlOpsC]; unfold liftC; split_ifs <;> simp [compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;> omega
  | consumeFirstM _ l _ mk ih =>
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB l; have := exprNodes_elimDynExpr_le idA idB l
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB mk; have := exprNodes_elimDynExpr_le idA idB mk
      dsimp only [elimDynComp, instDynComp, inlOpsC]; unfold liftC; split_ifs <;> simp [compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;> omega
  | foldM _ l z _ ih =>
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB l; have := exprNodes_elimDynExpr_le idA idB l
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB z; have := exprNodes_elimDynExpr_le idA idB z
      dsimp only [elimDynComp, instDynComp, inlOpsC]; unfold liftC; split_ifs <;> simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;> omega

private theorem inlOpsC_renameM_comm {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O₁ I Γ t) :
    inlOpsC (O₂ := O₂) (c.renameM ξ) = (inlOpsC (O₂ := O₂) c).renameM ξ := by
  have he : ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O₁ Γ t),
      inlOpsE (O₂ := O₂) (e.renameM ξ) = (inlOpsE (O₂ := O₂) e).renameM ξ := by
    intro Γ Δ ξ t e
    induction e generalizing Δ with | op o _ ih => exact congrArg (Expr.op (O := Ops.sum O₁ O₂) (Sum.inl o)) (ih _) | _ => simp only [Expr.renameM, inlOpsE, *]
  induction c generalizing Δ <;> simp only [Comp.renameM, inlOpsC, *]

private theorem elimDynRed_lifted_sums {w n qep q qep' : ℕ} [BitCodec Pt] [SampleableType Pt]
    (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {K : MlKem} {decT : PublicKey → Option Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (idA idB : IdentityKey)
    {R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) G Cd .unit .unit .bool .bool}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext) wT wS q qOut (ratchetCostBudget q qep')) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
    compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 12 * fig8SrcNodes := by
  intro hw0 f R_re
  obtain ⟨hnSum, hlSum⟩ := gRedBounded_src_sums hle hWin hW hB; dsimp only [instDynRed] at hnSum hlSum
  have hNI_c := compNodes_liftC_elimDynComp_le W K decT I idA idB R_ext.init
  have hNH_c := compNodes_liftC_elimDynComp_le W K decT I idA idB R_ext.handle
  have hNF_c := compNodes_liftC_elimDynComp_le W K decT I idA idB R_ext.finish
  have hN : compNodes R_re.init ≤ 19 + 32 * compNodes (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init) ∧
      compNodes R_re.handle ≤ 22 + 32 * compNodes (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle) ∧
      compNodes R_re.finish ≤ 12 + 32 * compNodes (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish) := by
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [R_re, reSampR, liftSessBaseRed, fig8ToSessOps, elimDynRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      rw [compNodes_reSampC_eq]; refine le_of_eq_of_le (compNodes_dropSamplePtC_eq' _ _) ?_
      change compNodes (I := Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) _ ≤ _
      simp only [inlOpsC, liftC, liftE, guardQ, qFree, inlOpsE, Bool.and_self, ↓reduceIte, inlOpsC_renameM_comm, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
      rw [compNodes_liftC_renameM]; omega)
  have hL : compLitW R_re.init ≤ 3 * compLitW (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init) ∧
      compLitW R_re.handle ≤ 3 * compLitW (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle) ∧
      compLitW R_re.finish ≤ 3 * compLitW (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish) := by
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [R_re, reSampR, liftSessBaseRed, fig8ToSessOps, elimDynRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      refine (compLitW_reSamp_drop_lift_le f _ _).trans ?_
      simp only [compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compLitW_renameM, compLitW_elimDynComp_eq idA idB]; omega)
  exact ⟨by omega, by omega⟩

end ElimDynSums

/-! ### §3.5 Master Generic `compileDynOuterDFRed_codeCaps` -/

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
      compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 12 * fig8SrcNodes) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc →
    OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n_red q qc R₀) := by
  intro hQC; let hw0 := pos_of_ramWordWindow hWin; let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num)
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN512 : 512 ≤ N := by dsimp only [N]; norm_num
  have hPtN : ptBitsOf Pt ≤ N := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ N := by
    have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
    dsimp only [N]; omega
  have hcap : wordCap w ≤ N := by dsimp only [wordCap, N]; have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
  let R_re := reSampR f RL; let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let qcC := clampQueryCode sessSmallTag qc; let EC_c := reSampEC f (sessBaseExtCodeC w hw0 qcC)
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
  let rc := nativeRC E_sess EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF
  have hSmHmac : RedOps (fun o => fig8SmallHmacOpB o = true) R₀ :=
    ⟨CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.init hOps.1, CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.handle hOps.2.1, CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.finish hOps.2.2⟩
  have hSmall := reSamp_liftFig8_queriesIn_small f hSmHmac
  have hTeq : compileDynOuterDFRed C K Dh encPt encT decT lam I w hw0 n_red q qc R₀ = compileRedB 35 w E_sess EC_c R_re rc := by
    dsimp only [compileDynOuterDFRed, compileFig8Adv, compileSessAdv, mkDynOuterDFRedParams, mkSessRedParams]
    rw [← nativeRC_reSampR f E_sess (sessBaseExtCodeC w hw0 qc) RL cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF,
      ← compileRedB_reSampR f 35 w E_sess (sessBaseExtCodeC w hw0 qc) RL rc]
    exact compileRedB_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re rc hSmall
  rw [hTeq]; obtain ⟨hnSum, hlSum⟩ := hSums
  have hEW : ExtWOp N (sessPureOpWK ℓ Pt) E_sess := sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (compEMF_extWOp_K ℓ Pt w hw64 hN15 hwN))))
  have hEL := sessPureExtCode_extL ℓ Pt C K Dh encPt encT decT lam w hw64 (C_L := 4225) le_rfl
  have hECW : ExtWC N EC_c := by
    dsimp only [EC_c]; rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtWC _ _ concreteCompMapCfmCode (by omega) (sessBaseSampCode_W hw0 (by omega) hcap hN512) (clampQueryCode_queryW sessSmallTag _ hQC.qW) (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtLC 4225 EC_c := by
    dsimp only [EC_c]; rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtLC _ _ concreteCompMapCfmCode (by decide) (sessBaseSampCode_L (by omega) (by decide)) hQC.qL (concreteCompMapCfmCode_L (by decide))
  have hLenI_c := compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.init
  have hLenH_c := compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.handle
  have hLenF_c := compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.finish
  have hLenI_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.init hSmall.init).1
  have hLenH_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.handle hSmall.handle).1
  have hLenF_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.finish hSmall.finish).1
  have hReqI_c : compReq E_sess EC_c R_re.init ≤ 32 * compNodes R_re.init := by rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.init]; exact sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.init
  have hReqH_c : compReq E_sess EC_c R_re.handle ≤ 32 * compNodes R_re.handle := by rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.handle]; exact sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.handle
  have hReqF_c : compReq E_sess EC_c R_re.finish ≤ 32 * compNodes R_re.finish := by rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.finish]; exact sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.finish
  obtain ⟨hFB, hHB, _⟩ := outerDF_hWidth_consequences hWin hℓ hW
  have hSrcVal : fig8SrcNodes = 17563648 := by dsimp only [fig8SrcNodes]; norm_num
  have hNSumNum : compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 562037024 := by rw [hSrcVal] at hnSum; omega
  have hLSumNum : compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 210763776 := by rw [hSrcVal] at hlSum; omega
  have hDesLe : ∀ t, cc.desLen t ≤ 3600 := fun t => dynFig8SmDFCodecCode_desLen_le hw0 t
  have hSerLe : ∀ t, cc.serLen t ≤ 2000 := fun t => fig8SmSerLen_le (ℓ := ℓ) (Pt := Pt) (w := w) t
  have hpcCaps := nativeRC_pcCaps (cP := 5700) (dst := outerDst) (xI := outerDFXI ℓ q) (xS := outerDFXS ℓ n_red q) (xF := outerDFXF)
    hN15 E_sess EC_re R_re cc (dynFig8SmDFCodecCode_small hw0 hwN hN512 hPtN hℓN) hFB hHB (by change 4 ≤ 2 ^ 192; norm_num)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; linarith)
    (by have := hDesLe (fig8SmCodecDF ℓ Pt).Q; have := hSerLe (fig8SmCodecDF ℓ Pt).R; linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; linarith)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; rw [hLenI_eq]; have : 1 + 3600 + 5 + 4225 * 562037024 + 7 + 2 + 2000 ≤ N := (by dsimp only [N]; norm_num); linarith)
    (by have := hDesLe (fig8SmCodecDF ℓ Pt).Q; have := hSerLe (fig8SmCodecDF ℓ Pt).R; rw [hLenH_eq]; have : 3600 + 5 + 4225 * 562037024 + 7 + 2 + 2000 ≤ N := (by dsimp only [N]; norm_num); linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; rw [hLenF_eq]; have : 3600 + 5 + 4225 * 562037024 + 3 + 2 + 2000 ≤ N := (by dsimp only [N]; norm_num); linarith)
  obtain ⟨_, _, hi3⟩ := hpcCaps rc.init (by simp [rc, outerDst])
  obtain ⟨_, _, hs3⟩ := hpcCaps rc.step (by simp [rc, outerDst])
  obtain ⟨_, _, hf3⟩ := hpcCaps rc.fin (by simp [rc, outerDst])
  have hNbig1 : 4 + 32 * 562037024 ≤ N := by dsimp only [N]; norm_num
  have hNbig2 : 5700 + 4225 * 562037024 ≤ N := by dsimp only [N]; norm_num
  obtain ⟨ci1, ci2⟩ := compilePhase_caps_nodes E_sess EC_c hN15 hwN (by decide) hEW hECW hEL hECL rc.init R_re.init hi3 (by change 4 + _ ≤ _; omega) (by omega)
  obtain ⟨cs1, cs2⟩ := compilePhase_caps_nodes E_sess EC_c hN15 hwN (by decide) hEW hECW hEL hECL rc.step R_re.handle hs3 (by change 4 + _ ≤ _; omega) (by omega)
  obtain ⟨cf1, cf2⟩ := compilePhase_caps_nodes E_sess EC_c hN15 hwN (by decide) hEW hECW hEL hECL rc.fin R_re.finish hf3 (by change 4 + _ ≤ _; omega) (by omega)
  let L_i := 5700 + 4225 * compNodes R_re.init + 1; let L_s := 5700 + 4225 * compNodes R_re.handle + 1; let L_f := 5700 + 4225 * compNodes R_re.finish + 1
  have hProgSum : L_i + L_s + L_f ≤ 2 ^ 42 := by
    dsimp only [L_i, L_s, L_f]
    have h42 : 3 * 5701 + 4225 * 562037024 ≤ 2 ^ 42 := by norm_num
    omega
  have hOpW := reSamp_liftFig8_opWK_le (K := K) (decT := decT) (W := W) hℓ f hOps
  have hWI := compOpW_le_mul_nodes R_re.init hOpW.1; have hWS := compOpW_le_mul_nodes R_re.handle hOpW.2.1; have hWF := compOpW_le_mul_nodes R_re.finish hOpW.2.2
  have hbI := ramProgramBits_le_caps (show (compilePhase w E_sess EC_c rc.init R_re.init).length ≤ L_i by dsimp only [L_i]; omega) (show wideSum N (compilePhase w E_sess EC_c rc.init R_re.init) ≤ compLitW R_re.init + compOpW (sessPureOpWK ℓ Pt) R_re.init by omega)
  have hbS := ramProgramBits_le_caps (show (compilePhase w E_sess EC_c rc.step R_re.handle).length ≤ L_s by dsimp only [L_s]; omega) (show wideSum N (compilePhase w E_sess EC_c rc.step R_re.handle) ≤ compLitW R_re.handle + compOpW (sessPureOpWK ℓ Pt) R_re.handle by omega)
  have hbF := ramProgramBits_le_caps (show (compilePhase w E_sess EC_c rc.fin R_re.finish).length ≤ L_f by dsimp only [L_f]; omega) (show wideSum N (compilePhase w E_sess EC_c rc.fin R_re.finish) ≤ compLitW R_re.finish + compOpW (sessPureOpWK ℓ Pt) R_re.finish by omega)
  have hbitsLe : ∀ L, L ≤ 2 ^ 42 → bits (L + numRegs + N) ≤ 193 := fun L hL => bits_le_of_lt_two_pow (by decide) (by dsimp only [numRegs, N]; have : 2 ^ 42 + 16 + 2 ^ 192 < 2 ^ 193 := (by norm_num); omega)
  have hmI := Nat.mul_le_mul_left (28 * (L_i + 2)) (hbitsLe L_i (by omega))
  have hmS := Nat.mul_le_mul_left (28 * (L_s + 2)) (hbitsLe L_s (by omega))
  have hmF := Nat.mul_le_mul_left (28 * (L_f + 2)) (hbitsLe L_f (by omega))
  refine OuterDFTransducerCodeCaps.mk' rfl (by dsimp only [compileRedB, mkTransducer]; omega) ?_ ?_
  · dsimp only [OracleRAMTransducer.descBits, compileRedB, mkTransducer]
    have hDescCap : 28 * (3 * 5701 + 4225 * 562037024 + 6) * 193 + 5 * (210763776 + 160000 * 562037024) ≤ 2 ^ 55 := by norm_num
    dsimp only [L_i, L_s, L_f] at hmI hmS hmF hbI hbS hbF; linarith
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
    (redOps_dynFig8SingleRed (clamped_challSimDF_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW hB) (dfQC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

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
  have hR := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  have hB : GRedBounded ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).B_cka tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q (qep + 1)) := by
    rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact (hR.2.2.2.2.2.2.2.2.1 t ht).1
    · exact (hR.2.2.2.2.2.2.2.2.2.1 t ht).1
  exact compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (clamped_B_cka_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL t))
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
  have hR := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  have hB : GRedBounded ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).B_prng tL t)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q (qep + 1)) := by
    rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact (hR.2.2.2.2.2.2.2.2.1 t ht).2.1
    · exact (hR.2.2.2.2.2.2.2.2.2.1 t ht).2.1
  exact compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (clamped_B_prng_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL t))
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
  have hR := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  have hB : GRedBounded ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).B_fs stage la j tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q (qep + 1)) := by
    rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact (hR.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la
    · exact (hR.2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la
  rw [← dynBFsExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL t] at hB
  exact compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (dynBFs_capOps ℓ C K Dh encPt encT decT lam qep q stage la j tL t)
    (elimDynRed_lifted_sums le_rfl hWin hW defaultIdKey defaultIdKey hB)
    (fsQC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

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
    (redOps_dynFig8SingleRed (clamped_B_cka_u_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par))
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
    (redOps_dynFig8SingleRed (clamped_B_prng_u_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par t))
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
    (fsQC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

/-! ### §6 `DynOuterDFCodeCapsPkg` (all 7 compiled dynamic OuterDF fields) -/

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
