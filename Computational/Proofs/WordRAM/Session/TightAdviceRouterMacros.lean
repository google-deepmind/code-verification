/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import compileFsMulti{,DF}AtomicExt / dummyFsStage2AtomicProgExt appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core  -- proof-setup: allow-public-import cka* / qfCompLen / compSmallCtrlNodes / compLoopCtrlNodes appear in exported theorems
import Computational.Proofs.E2E.SessionAuthBridge
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables
import Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceSharp
import Computational.Proofs.WordRAM.Session.TightAdviceWeight

/-!
# Sharp Router Macro Bounds & Multi-FS Transfers (`Session/TightAdviceRouterMacros`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to `Specifications/`).

Proves sharp lifted-length, `compOpW`, and small-HMAC bounds for `routerQueryMacroExt`
and the exported multi-session FS-AEAD transfers (`elimDynRed_compileFsMulti{,DF}AtomicExt_*`,
`elimDynRed_dummyFsStage2AtomicProgExt_tight_le`,
`elimDynRed_liftStaticRed_dummyFig8Sm{,DF}Red_tight_le`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros

open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy multiMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp
  compilePureExpr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec exprWkTop1 idKeyLitExpr
  lHeaderExpr lPubOfExpr opPtEncPk opPure opSym pkLitExpr saltOfSlotAdExpr sampleIdealComp
  sampleMsgKeyComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed guardRed mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fig8Tbl fsTbl ptEncTbl
  sessTblL symTbl)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters callAdaptR
  compilePureAuxComp)
open Computational.Proofs.SessionCostedFig8.Bundles (fSortCKA fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8AdaptQ fig8AdaptQDF fig8AdaptR
  fig8AdaptRDF)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (emptySaltSlotAtomExpr envFst2
  envId1 envSwapFst2 exprWk1 fsMultiPureAuxBundle fsaeadMultiAtomicIface
  hybSessStTy initRouterStExpr liftFsExpr mapRrWithPubExpr realCrStep routerStTy saltSlotStAtomTy
  slotCrStep slotSessStTy substQueryComp substQueryRed toFsTag)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmDFRed dummyFig8SmRed)
open Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables (WireOp slotOtccaIface)
open Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables (OtccaOp)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_renameM
  astCompQF astExprM astExprM_loopCtrlSpec_zero astExprM_qWeightSpec_zero astExprM_renameM
  astExprM_smallCtrlSpec_zero astExprQF loopCtrlSpec macroLenSpec opWSpec qWeightSpec smallCtrlSpec
  sqWeightSpec tightLenSpec tightLenSpec_compLe_macroLenSpec varCountSpec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM exprOps_renameM)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdOf dynExtOps dynIdKeyE dynPartyIdKeyE
  elimDynComp elimDynExpr elimDynRed liftStaticC liftStaticE pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (ckaDFToFig8AdaptersExt ckaToFig8AdaptersExt
  compileFsMultiAtomicExt compileFsMultiDFAtomicExt compilePureAuxRedLift
  dummyFsStage2AtomicProgExt ensureSessInitExt fig8SplitInExt hybOpMacroExt initHybSessStExprExt
  initRealSessCompExt initSlotSessCompExt liftBaseSampExt liftFsCoinCompExt liftFsExprExt
  liftFsSlotCompExt liftNoQuerySlotCompExt liftSlotHybStepExt liftStaticRed multiMacroBundleExt
  prgZeroMacroBundleExt realCsStepExt routerQueryMacroExt runLazyPubSessExt slotCsStepExt
  slotOtccaImplExt slotSwMacroBundleExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core (addSpec astCompM_addSpec
  ckaOpL ckaOpMacro_liftLen ckaOpMacro_opW ckaOpMacro_qFree ckaOpMacro_tightLen ckaOpMacro_varCount
  ckaOpW ckaQOp ckaTOpL ckaVarC compLeafNodes compLeafNodes_compilePureAuxComp compLeafNodes_renameM
  compLoopCtrlNodes compLoopCtrlNodes_compilePureAuxComp compLoopCtrlNodes_eq_ast
  compLoopCtrlNodes_renameM compOpW_compilePureAuxComp_le compOpW_eq_ast compOps_of_opW_zero
  compQWeight_eq_ast compSQWeight_eq_ast compSmallCtrlNodes compSmallCtrlNodes_compilePureAuxComp
  compSmallCtrlNodes_eq_ast compSmallCtrlNodes_renameM compVarCount_eq_ast exprOpW_eq_ast
  exprOps_ckaOpMacro_smallHmac exprOps_of_opW_zero exprQFree exprVarCount_eq_ast
  f8OpL f8OpQL f8OpW f8Tbl f8WithChalLen leafCtrlSpec liftCompLen_compilePureAuxComp_le_qf
  liftCompLen_fig8ToSessOps liftCompLen_substQueryComp_sharp liftCompLen_substQueryComp_ultra
  liftExprLen_eq_ast liftOpCost mapStructSpec qFree_eq_ast qfCompLen qfCompLen_eq_ast qfExprLen
  qfExprLen_renameM tightExprLen_eq_ast two_mul_compLeafNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (compOps_compilePureAuxComp
  compOps_substQueryComp)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps inlOpsRed ptStbl
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmallHmacOpB)
open Computational.Proofs.WordRAM.Session.FsExtCode (compOps_compilePureComp)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (compOpW_elimDynComp_le compOpW_inlOpsC
  compOpW_mono compOpW_renameM dynOpLen dynOpW exprOpW_renameM isCompMFTbl0Op liftCompLen
  liftExprLen liftExprLen_of_qFree pureOpLenTight pureOpWTight sessOpLenTight sessOpWTight
  tightExprLen tightExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (SmallEnvMap compOpW_substQueryComp_le
  compQWeight compQWeight_compilePureAuxComp compQWeight_renameM compSQWeight compVarCount
  compVarCount_compilePureAuxComp compVarCount_renameM dynOpQL dynOpQTbl dynTagQL exprVarCount
  exprVarCount_renameM liftCompLen_elimDynComp_le liftCompLen_mono liftCompLen_renameM
  liftExprLen_letE liftExprLen_renameM qFree_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (sessBaseTagLenSharp sessSymTagLenSharp)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (liftOpMacroL)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.AEAD.Costed (saltWireOps)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (CKASamp DHFun ckaSig)
open _root_.CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open _root_.CryptoGames.FSAEAD.Costed (FSort fsSig fsStateSampleSort)
open _root_.CryptoGames.FSAEAD.Thm5 (IndexedOtccaSpec)
open _root_.CryptoGames.FSAEAD.Thm5.Costed (callC challengeBody corruptSenderBody decIdxBody deliverBody
  encIdxBody genStepKcBody genUpToBody genUpToC hsTy initHSE injectBody prependNewSkippedBody
  receiveBody stTy transmitBody)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.OTCCA.Costed (idealSamplers otccaIface otccaOps)
open _root_.CryptoGames.PRFPRNG (FSHdrTag prngSMCodec prngSMCodecDF)
open _root_.CryptoGames.PRG.Costed (prgIface prgOps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart lAeadR
  lChainPRG lIdeal)
open _root_.CryptoGames.Ratchet.LibsignalInst.Costed (slotSaltDecC slotSaltEncC)
open _root_.CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open _root_.CryptoVerification.E2E (Bytes)
open _root_.CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (AtomicBaseUnif B Comp CostedReduction Expr GameCodec
  IdKey Iface OTCCATag Ops PlainT Sig Ty Var atomicFig8Ops atomicFsOps atomicSig
  coinOnlyBaseIface fig8PubAdT fig8SmCodec fig8SmCodecDF fsRecvStT fsRrT fsSendStT
  fsaeadHeaderIface lctT lpubT slotAdT slotOtccaTargetIface unifSamplers wireSaltCtT)
open _root_.SessionPrim (sessPrimSpec)

/-! ## §1. Generic `AstCostSpec`, `PureMacroBundle`, & Ext-Lift Structural Lemmas -/

section GenericAstHelpers

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem compLeafNodes_eq_ast : ∀ {Γ t} (c : Comp O I Γ t),
    compLeafNodes c = astCompM (leafCtrlSpec S O I) c := by
  intro _ _ c
  have he0 : ∀ {Δ u} (e : Expr O Δ u), astExprM (leafCtrlSpec S O I) e = 0 := by
    intro _ _ e
    induction e with
    | _ =>
      simp only [astExprM, *, Nat.add_zero]
      rfl
  induction c with
  | ret _ | sample _ _ | query _ _ =>
    simp only [compLeafNodes, astCompM, he0]
    dsimp only [leafCtrlSpec]
  | _ =>
    simp only [compLeafNodes, astCompM, *]
    dsimp only [leafCtrlSpec]
    omega

private theorem compSQWeight_one_le_leaf_small : ∀ {Γ t} (c : Comp O I Γ t),
    compSQWeight (fun _ => 1) (fun _ => 1) c ≤ compLeafNodes c ∧
    compSQWeight (fun _ => 1) (fun _ => 1) c ≤ compSmallCtrlNodes c := by
  intro _ _ c
  induction c with
  | ret _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | sample _ _ | query _ _ => exact ⟨le_rfl, le_rfl⟩
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    dsimp only [compSQWeight, compLeafNodes, compSmallCtrlNodes]
    omega
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

private theorem compSQWeight_lin_mono {s₁ s₂ : I.smp.Samp → ℕ} {q₁ q₂ : I.Tag → ℕ} (a b : ℕ)
    (hs : ∀ s, a * s₁ s ≤ b * s₂ s) (hq : ∀ g, a * q₁ g ≤ b * q₂ g) :
    ∀ {Γ t} (c : Comp O I Γ t), a * compSQWeight s₁ q₁ c ≤ b * compSQWeight s₂ q₂ c := by
  intro _ _ c
  induction c with
  | ret _ => exact Nat.zero_le _
  | sample s _ => exact hs s
  | query g _ => exact hq g
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    dsimp only [compSQWeight]
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add i1 i2
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

private theorem compSQWeight_scale_mono {s₁ s₂ : I.smp.Samp → ℕ} {q₁ q₂ : I.Tag → ℕ} (k : ℕ)
    (hs : ∀ s, s₁ s ≤ k * s₂ s) (hq : ∀ g, q₁ g ≤ k * q₂ g) {Γ t} (c : Comp O I Γ t) :
    compSQWeight s₁ q₁ c ≤ k * compSQWeight s₂ q₂ c := by
  simpa only [Nat.one_mul] using compSQWeight_lin_mono 1 k
    (fun s => (Nat.one_mul _).le.trans (hs s)) (fun g => (Nat.one_mul _).le.trans (hq g)) c

private theorem compSQWeight_eq_qWeight {sW : I.smp.Samp → ℕ} {qW : I.Tag → ℕ}
    (hs : ∀ s, sW s = 0) {Γ t} (c : Comp O I Γ t) : compSQWeight sW qW c = compQWeight qW c := by
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ => exact hs s
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact congrArg₂ (· + ·) i1 i2
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

private theorem compQWeight_lin_mono {q₁ q₂ : I.Tag → ℕ} (a b : ℕ)
    (hq : ∀ g, a * q₁ g ≤ b * q₂ g) {Γ t} (c : Comp O I Γ t) :
    a * compQWeight q₁ c ≤ b * compQWeight q₂ c := by
  rw [← compSQWeight_eq_qWeight (fun _ => rfl) c, ← compSQWeight_eq_qWeight (fun _ => rfl) c]
  exact compSQWeight_lin_mono a b (fun _ => Nat.zero_le _) hq c

private theorem qfExprLen_eq_tight_of_qFree (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ)
    {Γ t} (e : Expr O Γ t) (hq : exprQFree qOp e = true) :
    qfExprLen qOp tOpL mOpL e = tightExprLen tOpL e := by
  cases e
  all_goals try rfl
  all_goals
    dsimp only [qfExprLen]
    simp only [hq, ↓reduceIte]

end GenericAstHelpers

section PureMacroHelpers

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
  {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}

private theorem astExprM_compilePureExpr_le (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (sp : AstCostSpec S₂ O₂ I₂) {fOp : O₁.Op → ℕ} (fS : I₁.smp.Samp → ℕ) (fQ : I₁.Tag → ℕ)
    (hOp : ∀ o, sp.cLetE + astExprM sp (M.opMacro o) ≤ fOp o) :
    ∀ {Γ t} (e : Expr O₁ Γ t),
      astExprM sp (compilePureExpr M e) ≤ astExprM (mapStructSpec I₁ sp fOp fS fQ) e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o _ ih =>
    have := hOp o
    dsimp only [compilePureExpr, Expr.wkTop1, astExprM, mapStructSpec] at ih ⊢
    rw [astExprM_renameM]
    omega
  | _ =>
    dsimp only [compilePureExpr, astExprM, mapStructSpec] at *
    omega

private theorem astCompM_compilePureComp_le (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (sp : AstCostSpec S₂ O₂ I₂) {fOp : O₁.Op → ℕ} {fS : I₁.smp.Samp → ℕ} {fQ : I₁.Tag → ℕ}
    (hOp : ∀ o, sp.cLetE + astExprM sp (M.opMacro o) ≤ fOp o)
    (hS : ∀ s, sp.cBind + sp.cRet + astCompM sp (M.sampMacro s) ≤ fS s)
    (hQ : ∀ g, sp.cBind + sp.cRet + astCompM sp (M.queryMacro g) ≤ fQ g) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      astCompM sp (compilePureComp M c) ≤ astCompM (mapStructSpec I₁ sp fOp fS fQ) c := by
  have hE := fun {Γ' t'} (e : Expr O₁ Γ' t') => astExprM_compilePureExpr_le M sp fS fQ hOp e
  intro _ _ c
  induction c with
  | sample s e | query s e =>
    have h1 := hE e
    have h2 := by
      first
      | exact hS s
      | exact hQ s
    dsimp only [compilePureComp, compWkTop1, astCompM, mapStructSpec] at h1 h2 ⊢
    rw [astCompM_renameM]
    omega
  | _ =>
    dsimp only [compilePureComp, astCompM, mapStructSpec] at *
    gcongr
    all_goals exact hE _

private theorem compilePureExpr_qFree_and_tight {ι' : Type} {T' : OracleSpec ι'}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T') (opL : O₂.Op → ℕ)
    (qOp : O₁.Op → Bool) (tOpL : O₁.Op → ℕ)
    (hqOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o) :
    ∀ {Γ t} (e : Expr O₁ Γ t), exprQFree qOp e = true →
      qFree tbl (compilePureExpr M e) = true ∧ tightExprLen opL (compilePureExpr M e) ≤ tightExprLen tOpL e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact fun _ => ⟨rfl, le_rfl⟩
  | op o _ ih =>
    intro h
    obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
    have ⟨hf, hl⟩ := ih ha
    have := htOp o ho
    dsimp only [compilePureExpr, Expr.wkTop1, qFree, tightExprLen]
    rw [qFree_renameM, hqOp o ho, hf, tightExprLen_renameM]
    exact ⟨rfl, by omega⟩
  | _ =>
    intro h
    simp only [compilePureExpr, exprQFree, qFree, tightExprLen, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ?_⟩
    · simp_all only [and_self]
    · gcongr
      all_goals
        first
        | exact (‹_ → _ ∧ _› h).2
        | exact (‹_ → _ ∧ _› h.1).2
        | exact (‹_ → _ ∧ _› h.2).2
        | exact (‹_ → _ ∧ _› h.1.1).2
        | exact (‹_ → _ ∧ _› h.1.2).2

private theorem liftExprLen_compilePureExpr_le_qf {ι' : Type} {T' : OracleSpec ι'}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T') (opL : O₂.Op → ℕ)
    (qL_op : {o : O₂.Op // (tbl o).isSome = true} → ℕ)
    (qOp : O₁.Op → Bool) (tOpL mOpL : O₁.Op → ℕ)
    (hqOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o)
    (hmOp : ∀ o, liftExprLen tbl opL qL_op (M.opMacro o) ≤ mOpL o) :
    ∀ {Γ t} (e : Expr O₁ Γ t),
      liftExprLen tbl opL qL_op (compilePureExpr M e) ≤ qfExprLen qOp tOpL mOpL e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | _ =>
    conv_rhs => unfold qfExprLen
    split_ifs with hq
    · let ⟨hf, hl⟩ := compilePureExpr_qFree_and_tight M tbl opL qOp tOpL hqOp htOp _ hq
      exact (le_of_eq (liftExprLen_of_qFree tbl opL qL_op _ hf)).trans hl
    · first
      | (rename_i o _ _
         have := hmOp o
         dsimp only [compilePureExpr, Expr.wkTop1]
         rw [liftExprLen_letE, liftExprLen_renameM]
         omega)
      | (dsimp only [compilePureExpr]
         conv_lhs => unfold liftExprLen
         split_ifs with h2
         · simp only [qFree, Bool.and_eq_true] at h2
           simp only [tightExprLen]
           simp_all only [liftExprLen_of_qFree]
           omega
         · dsimp only [mapTy]
           omega)

private theorem liftCompLen_compilePureComp_le_qf {ι' : Type} {T' : OracleSpec ι'}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    (stbl : SampQTbl I₂ T') (opL : O₂.Op → ℕ) (sL : ℕ)
    (qL : (withOpQ I₂ E tbl stbl).Tag → ℕ)
    (qOp : O₁.Op → Bool) (tOpL mOpL : O₁.Op → ℕ) (sW : I₁.smp.Samp → ℕ) (qW : I₁.Tag → ℕ)
    (hqOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o)
    (hmOp : ∀ o, liftExprLen tbl opL (fun g => qL (.inl g)) (M.opMacro o) ≤ mOpL o)
    (hsW : ∀ s, liftCompLen I₂ E tbl stbl opL sL qL (M.sampMacro s) ≤ sW s)
    (hqW : ∀ g, liftCompLen I₂ E tbl stbl opL sL qL (M.queryMacro g) ≤ qW g) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      liftCompLen I₂ E tbl stbl opL sL qL (compilePureComp M c) ≤
        qfCompLen qOp tOpL mOpL sW qW c := by
  intro _ _ c
  have hE := fun {Γ' t'} (e : Expr O₁ Γ' t') =>
    liftExprLen_compilePureExpr_le_qf M tbl opL (fun g => qL (.inl g))
      qOp tOpL mOpL hqOp htOp hmOp e
  have hQf := fun {Γ' t'} (e : Expr O₁ Γ' t') (h : exprQFree qOp e = true) =>
    (compilePureExpr_qFree_and_tight M tbl opL qOp tOpL hqOp htOp e h).1
  have hIf : ∀ {a b : Bool} {k₁ k₂ : ℕ}, (b = true → a = true) → k₁ ≤ k₂ →
      (if a = true then k₁ else k₂) ≤ (if b = true then k₁ else k₂) := fun hab hk => by
    split_ifs
    all_goals
      first
      | exact le_rfl
      | exact hk
      | exact absurd (hab ‹_›) ‹_›
  induction c with
  | ret e => exact hE e
  | sample s e | query s e =>
    have := hE e
    have := by
      first
      | exact hsW s
      | exact hqW s
    dsimp only [compilePureComp, compWkTop1, liftCompLen, qfCompLen]
    rw [liftCompLen_renameM]
    omega
  | bind _ _ _ _ =>
    dsimp only [compilePureComp, liftCompLen, qfCompLen]
    omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
    have := hE b
    dsimp only [compilePureComp, liftCompLen, qfCompLen]
    gcongr
    exact hIf (hQf b) (by omega)
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := hE l
    have := hE mk
    dsimp only [compilePureComp, liftCompLen, qfCompLen]
    gcongr
    exact hIf (fun h => by
      obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
      simp only [hQf l hx, hQf mk hy, Bool.and_self]) (by omega)

private theorem compOpW_compilePureComp_le (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (opW₂ : O₂.Op → ℕ) (opW₁ : O₁.Op → ℕ) (sW : I₁.smp.Samp → ℕ) (qW : I₁.Tag → ℕ)
    (hOp : ∀ o, exprOpW opW₂ (M.opMacro o) ≤ opW₁ o)
    (hS : ∀ s, compOpW opW₂ (M.sampMacro s) ≤ sW s)
    (hQ : ∀ g, compOpW opW₂ (M.queryMacro g) ≤ qW g) {Γ t} (c : Comp O₁ I₁ Γ t) :
    compOpW opW₂ (compilePureComp M c) ≤ compOpW opW₁ c + compSQWeight sW qW c := by
  rw [compOpW_eq_ast, compOpW_eq_ast, compSQWeight_eq_ast, astCompM_addSpec]
  exact astCompM_compilePureComp_le M (opWSpec I₂ opW₂)
    (fun o => (Nat.zero_add _).le.trans ((exprOpW_eq_ast I₂ opW₂ _ ▸ hOp o).trans (Nat.le_add_right _ _)))
    (fun s => (Nat.zero_add _).le.trans ((compOpW_eq_ast opW₂ _ ▸ hS s).trans (Nat.le_add_left _ _)))
    (fun g => (Nat.zero_add _).le.trans ((compOpW_eq_ast opW₂ _ ▸ hQ g).trans (Nat.le_add_left _ _))) c

end PureMacroHelpers

section LiftStaticHelpers

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
  {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}

private theorem astExprM_liftStaticE (sp : AstCostSpec (atomicSig ℓ Pt) (dynExtOps O) I) :
    ∀ {Γ t} (e : Expr O Γ t),
      astExprM sp (liftStaticE e) =
        astExprM (mapStructSpec I sp (fun o => sp.cOp (.inl o)) sp.cSample sp.cQuery) e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | _ =>
    dsimp only [liftStaticE, astExprM]
    simp only [*]
    rfl

private theorem astCompM_liftStaticC (sp : AstCostSpec (atomicSig ℓ Pt) (dynExtOps O) I) :
    ∀ {Γ t} (c : Comp O I Γ t),
      astCompM sp (liftStaticC c) =
        astCompM (mapStructSpec I sp (fun o => sp.cOp (.inl o)) sp.cSample sp.cQuery) c := by
  intro _ _ c
  induction c with
  | _ =>
    dsimp only [liftStaticC, astCompM]
    simp only [astExprM_liftStaticE, *]
    rfl

private theorem tightExprLen_liftStaticE (opL : O.Op → ℕ) {Γ t} (e : Expr O Γ t) :
    tightExprLen (dynOpLen opL) (liftStaticE e) = tightExprLen opL e :=
  (tightExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim _).trans
    ((astExprM_liftStaticE _ e).trans (tightExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim e).symm)

private theorem exprOpW_liftStaticE (opW : O.Op → ℕ) {Γ t} (e : Expr O Γ t) :
    exprOpW (dynOpW opW) (liftStaticE e) = exprOpW opW e :=
  (exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt) _ _).trans
    ((astExprM_liftStaticE _ e).trans (exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt) _ e).symm)

private theorem compOpW_liftStaticC (opW : O.Op → ℕ) {Γ t} (c : Comp O I Γ t) :
    compOpW (dynOpW opW) (liftStaticC c) = compOpW opW c :=
  (compOpW_eq_ast _ _).trans ((astCompM_liftStaticC _ c).trans (compOpW_eq_ast _ c).symm)

private theorem compQWeight_liftStaticC (qW : I.Tag → ℕ) {Γ t} (c : Comp O I Γ t) :
    compQWeight qW (liftStaticC c) = compQWeight qW c :=
  (compQWeight_eq_ast _ _).trans ((astCompM_liftStaticC _ c).trans (compQWeight_eq_ast _ c).symm)

private theorem compVarCount_liftStaticC {Γ t} (c : Comp O I Γ t) :
    compVarCount (liftStaticC c) = compVarCount c :=
  (compVarCount_eq_ast _).trans ((astCompM_liftStaticC _ c).trans (compVarCount_eq_ast c).symm)

private theorem compLeafNodes_liftStaticC {Γ t} (c : Comp O I Γ t) :
    compLeafNodes (liftStaticC c) = compLeafNodes c :=
  (compLeafNodes_eq_ast _).trans ((astCompM_liftStaticC _ c).trans (compLeafNodes_eq_ast c).symm)

private theorem compSmallCtrlNodes_liftStaticC {Γ t} (c : Comp O I Γ t) :
    compSmallCtrlNodes (liftStaticC c) = compSmallCtrlNodes c :=
  (compSmallCtrlNodes_eq_ast _).trans ((astCompM_liftStaticC _ c).trans (compSmallCtrlNodes_eq_ast c).symm)

private theorem compLoopCtrlNodes_liftStaticC {Γ t} (c : Comp O I Γ t) :
    compLoopCtrlNodes (liftStaticC c) = compLoopCtrlNodes c :=
  (compLoopCtrlNodes_eq_ast _).trans ((astCompM_liftStaticC _ c).trans (compLoopCtrlNodes_eq_ast c).symm)

private theorem exprOps_liftStaticE {P : O.Op → Prop} {Q : (dynExtOps O).Op → Prop}
    (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ t} (e : Expr O Γ t), ExprOps P e → ExprOps Q (liftStaticE e) := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact fun _ => trivial
  | op o _ ih => exact fun h => ⟨hPQ o h.1, ih h.2⟩
  | _ =>
    intro h
    simp only [liftStaticE, ExprOps] at h ⊢
    tauto

private theorem compOps_liftStaticC {P : O.Op → Prop} {Q : (dynExtOps O).Op → Prop}
    (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ t} (c : Comp O I Γ t), CompOps P c → CompOps Q (liftStaticC c) := by
  intro _ _ c
  have hE := fun {Γ' t'} (e : Expr O Γ' t') => exprOps_liftStaticE hPQ e
  induction c with
  | _ =>
    intro h
    simp only [liftStaticC, CompOps] at h ⊢
    tauto

end LiftStaticHelpers

section ExtHelpers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {lam : Pt}

private abbrev FsOps (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  atomicFsOps ℓ Pt C encT

private abbrev FsExtOps (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  dynExtOps (FsOps ℓ Pt C encT)

private abbrev F8Ops (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :=
  atomicFig8Ops ℓ Pt C Dh encPt encT lam

private abbrev F8ExtOps (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :=
  dynExtOps (F8Ops ℓ Pt C Dh encPt encT lam)

private def fsToF8ExtOp :
    (FsExtOps ℓ Pt C encT).Op → (F8ExtOps ℓ Pt C Dh encPt encT lam).Op
  | .inl o => .inl (.inl o)
  | .inr o => .inr o

private def fsOpLenS : (FsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpLenTight p
  | .inr _ => 0

private def fsOpWS (ℓ : ℕ) : (FsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpWTight ℓ p
  | .inr _ => 0

private def fsOpWSExt (ℓ : ℕ) : (FsExtOps ℓ Pt C encT).Op → ℕ
  | .inl o => fsOpWS ℓ o
  | .inr (.idKey _) => 0
  | .inr (.lIds66 _) => 332

omit [DecidableEq Pt] [Zero Pt] in
private theorem fsOpWSExt_eq_dynOpW :
    fsOpWSExt ℓ (Pt := Pt) (C := C) (encT := encT) = dynOpW (fsOpWS ℓ) := by
  funext o
  rcases o with _ | (_ | _)
  all_goals rfl

private def fsOpQLS {ι' : Type} {T' : OracleSpec ι'} {pe : TEmbed (sessPrimSpec ℓ Pt) T'} :
    {o : (FsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true} → ℕ
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr (.inl _), _⟩ => 200
  | ⟨.inr (.inr s), _⟩ => sessSymTagLenSharp s

private def fsSmallHmacOp : (FsOps ℓ Pt C encT).Op → Prop
  | .inr (.inr (.hmacSha256Op w)) => w.1 < 2 ^ 32
  | _ => True

private def fsSmallHmacOpExt : (FsExtOps ℓ Pt C encT).Op → Prop
  | .inl o => fsSmallHmacOp o
  | .inr _ => True

private def fig8SmallHmacOpExt : (F8ExtOps ℓ Pt C Dh encPt encT lam).Op → Prop
  | .inl o => fig8SmallHmacOpB o = true
  | .inr _ => True

end ExtHelpers

/-! ## §2. Sharp Macro Caps (`hybOpMacroExt`, `swOpMacroExt`, `sampleIdeal`, `sampleMsgKey`) -/

section SharpFsMacros

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

local notation "coinI" => coinOnlyBaseIface ℓ Pt

private def fsSmallHmacBad : (FsOps ℓ Pt C encT).Op → ℕ
  | .inr (.inr (.hmacSha256Op w)) => if w.1 < 2 ^ 32 then 0 else 1
  | _ => 0

private def fsSmallHmacBadExt : (FsExtOps ℓ Pt C encT).Op → ℕ
  | .inl o => fsSmallHmacBad o
  | .inr _ => 0

private theorem fsSmallHmac_of_bad_zero (o : (FsOps ℓ Pt C encT).Op)
    (ho : fsSmallHmacBad o = 0) : fsSmallHmacOp o := by
  rcases o with _ | (⟨⟩ | s)
  · trivial
  · trivial
  · cases s with
    | hmacSha256Op _ =>
      dsimp only [fsSmallHmacBad] at ho
      split_ifs at ho with hlt
      exact hlt
    | _ => trivial

private theorem exprOps_fsSmallHmacExt_of_zero {Γ t}
    (e : Expr (FsExtOps ℓ Pt C encT) Γ t)
    (h : astExprM (opWSpec (coinOnlyBaseIface ℓ Pt)
        (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e ≤ 0) :
    ExprOps fsSmallHmacOpExt e :=
  exprOps_of_opW_zero (I := coinOnlyBaseIface ℓ Pt) (fun o ho => by
    cases o with
    | inl o => exact fsSmallHmac_of_bad_zero o ho
    | inr _ => trivial) h

private def hybOpQ : Unit ⊕ OtccaOp → Bool
  | .inl () | .inr .enc | .inr .dec | .inr .eqAD => false
  | _ => true

private def hybOpM : Unit ⊕ OtccaOp → ℕ
  | .inl () => 1400
  | .inr .enc => 4750
  | .inr .dec => 6450
  | .inr .saltOf | .inr .eqSalt => 20
  | .inr .eqAD => 1800
  | .inr .eqM => 120
  | .inr .eqC => 500

private def hybOpT (o : Unit ⊕ OtccaOp) : ℕ :=
  if hybOpQ o then hybOpM o else 0

private def hybOpWS : Unit ⊕ OtccaOp → ℕ
  | .inl () => 14000
  | .inr .enc => 12500
  | .inr .dec => 20000
  | .inr .eqAD => 500
  | .inr .eqM => 100
  | .inr .eqC => 300
  | .inr .saltOf | .inr .eqSalt => 0

private def hybOpVarS : Unit ⊕ OtccaOp → ℕ
  | .inl () | .inr .eqM => 5
  | .inr .enc => 40
  | .inr .dec => 90
  | .inr .eqAD => 30
  | .inr .eqC => 10
  | .inr .saltOf | .inr .eqSalt => 0

private abbrev SwOpT := OtccaOp ⊕ (OtccaOp ⊕ WireOp)

private def swOpQ : SwOpT → Bool
  | .inl .enc | .inl .dec | .inl .eqAD | .inr (.inl .enc) | .inr (.inl .dec)
  | .inr (.inl .eqAD) | .inr (.inr .hdrOf) => false
  | _ => true

private def swOpM : SwOpT → ℕ
  | .inl .enc => 3850
  | .inl .dec => 5350
  | .inr (.inl .enc) => 4750
  | .inr (.inl .dec) => 6450
  | .inl .saltOf | .inr (.inl .saltOf) => 70
  | .inl .eqAD | .inr (.inl .eqAD) => 2000
  | .inl .eqM | .inr (.inl .eqM) | .inl .eqSalt | .inr (.inl .eqSalt)
  | .inr (.inr .fitPlainOp) => 120
  | .inl .eqC | .inr (.inl .eqC) => 500
  | .inr (.inr .idsOf) => 800
  | .inr (.inr .hdrOf) => 1050
  | .inr (.inr .eqHdr) => 1160

private def swOpT (o : SwOpT) : ℕ :=
  if swOpQ o then swOpM o else 0

private def swOpWS : SwOpT → ℕ
  | .inl .enc => 10500
  | .inl .dec => 18000
  | .inr (.inl .enc) => 12500
  | .inr (.inl .dec) => 20000
  | .inl .saltOf | .inr (.inl .saltOf) => 0
  | .inl .eqAD | .inr (.inl .eqAD) => 500
  | .inl .eqM | .inr (.inl .eqM) | .inl .eqSalt | .inr (.inl .eqSalt) => 100
  | .inl .eqC | .inr (.inl .eqC) => 300
  | .inr (.inr .idsOf) => 700
  | .inr (.inr .hdrOf) => 9000
  | .inr (.inr .eqHdr) => 600
  | .inr (.inr .fitPlainOp) => 65000

local notation "fsOps" => FsOps ℓ Pt C encT
local notation "fsExtO" => FsExtOps ℓ Pt C encT
local notation "fsL" => fsOpLenS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
local notation "fsWExt" => fsOpWSExt ℓ (Pt := Pt) (C := C) (encT := encT)
local notation "fsBadExt" => fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)

private theorem fsExt_tight_compLe_lift {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    (tightLenSpec coinI (dynOpLen fsL) (fun _ => 0) Empty.elim).CompLe
      (macroLenSpec coinI
        (liftOpCost (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsL)
          (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS))
        (fun _ => 0) Empty.elim) :=
  tightLenSpec_compLe_macroLenSpec (fun o => by
    rcases o with (p | (⟨⟩ | s)) | (_ | _)
    all_goals
      dsimp only [liftOpCost, liftOpMacroL, dynOpQTbl, fsTbl, OpQTbl.sum,
        OpQTbl.none', ptEncTbl, symTbl, Option.map, Option.isSome, dynOpLen, fsOpLenS, dynOpQL,
        fsOpQLS]
      simp only [Bool.false_eq_true, ↓reduceDIte]
      omega)

private abbrev FsExprCap {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (isQFree : Bool) (bT bM bW : ℕ)
    {Γ t} (e : Expr fsExtO Γ t) : Prop :=
  (isQFree = true → qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) e = true) ∧
  (isQFree = true → tightExprLen (dynOpLen fsL) e + 6 ≤ bT) ∧
  liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsL)
    (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) e ≤ bM ∧
  exprOpW (dynOpW (fsOpWS ℓ)) e ≤ bW ∧
  ExprOps fsSmallHmacOpExt e

private theorem fsExprCap_of_ast_qf {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') {b bW : ℕ} {Γ t} (e : Expr fsExtO Γ t)
    (hq : Compile.Auto.AstMetric.exprQFree (fun o => (dynOpQTbl (fsTbl ℓ Pt pe C encT) o).isSome) e = true)
    (ht : astExprM (tightLenSpec coinI (dynOpLen fsL) (fun _ => 0) Empty.elim) e + 6 ≤ b)
    (hw : astExprM (opWSpec coinI fsWExt) e ≤ bW)
    (hb : astExprM (opWSpec coinI fsBadExt) e ≤ 0) :
    FsExprCap pe true b b bW e := by
  rw [← qFree_eq_ast] at hq
  rw [← tightExprLen_eq_ast coinI _ (fun _ => 0) Empty.elim] at ht
  rw [← exprOpW_eq_ast coinI, fsOpWSExt_eq_dynOpW] at hw
  exact ⟨fun _ => hq, fun _ => ht, (liftExprLen_of_qFree _ _ _ _ hq).le.trans (Nat.le_of_add_right_le ht),
    hw, exprOps_fsSmallHmacExt_of_zero e hb⟩

private theorem fsExprCap_of_ast_nq {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') {bT bM bW : ℕ} {Γ t} (e : Expr fsExtO Γ t)
    (hm : astExprQF (fun o => (dynOpQTbl (fsTbl ℓ Pt pe C encT) o).isSome)
      (tightLenSpec coinI (dynOpLen fsL) (fun _ => 0) Empty.elim)
      (macroLenSpec coinI
        (liftOpMacroL (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsL)
          (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS)) (fun _ => 0) Empty.elim) e ≤ bM)
    (hw : astExprM (opWSpec coinI fsWExt) e ≤ bW)
    (hb : astExprM (opWSpec coinI fsBadExt) e ≤ 0) :
    FsExprCap pe false bT bM bW e := by
  rw [← liftExprLen_eq_ast coinI _ _ _ (fun _ => 0) (fun _ => 0) Empty.elim Empty.elim] at hm
  rw [← exprOpW_eq_ast coinI, fsOpWSExt_eq_dynOpW] at hw
  exact ⟨Bool.noConfusion, Bool.noConfusion, hm, hw, exprOps_fsSmallHmacExt_of_zero e hb⟩

private theorem fsOpMacrosExt_bounds [DecidableEq Pt] {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (hℓ : ℓ < 10 ^ 6) :
    (∀ o, FsExprCap pe (hybOpQ o) (hybOpT o) (hybOpM o) (hybOpWS o) (hybOpMacroExt ℓ (Pt := Pt) C encT o) ∧
      exprVarCount (hybOpMacroExt ℓ (Pt := Pt) C encT o) ≤ hybOpVarS o) ∧
    (∀ o, FsExprCap pe (swOpQ o) (swOpT o) (swOpM o) (swOpWS o) (swOpMacroExt ℓ (Pt := Pt) C encT o)) := by
  have hTM := fsExt_tight_compLe_lift (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe
  have hW : ∀ ⦃Γ t⦄ (e : Expr fsOps Γ t), astExprM (opWSpec coinI fsWExt) (liftStaticE e) =
      astExprM (opWSpec coinI (fsOpWS ℓ)) e := fun _ _ e => astExprM_liftStaticE _ e
  have hV : ∀ ⦃Γ t⦄ (e : Expr fsOps Γ t), astExprM (varCountSpec _ fsExtO coinI) (liftStaticE e) =
      astExprM (varCountSpec _ fsOps coinI) e := fun _ _ e => astExprM_liftStaticE _ e
  have hBad : ∀ ⦃Γ t⦄ (e : Expr fsOps Γ t), astExprM (opWSpec coinI fsBadExt) (liftStaticE e) =
      astExprM (opWSpec coinI (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e :=
    fun _ _ e => astExprM_liftStaticE _ e
  have mkNq := fun {Γ t} {bM bW bV : ℕ} (e : Expr fsExtO Γ t) hm hw hb
      (hv : astExprM (varCountSpec _ fsExtO coinI) e ≤ bV) =>
    (⟨fsExprCap_of_ast_nq pe e hm hw hb, (exprVarCount_eq_ast coinI e).symm ▸ hv⟩ :
      FsExprCap pe false 0 bM bW e ∧ exprVarCount e ≤ bV)
  have hEnc : FsExprCap pe false 0 4750 12500 (hybOpMacroExt ℓ (Pt := Pt) C encT (.inr .enc)) ∧
      exprVarCount (hybOpMacroExt ℓ (Pt := Pt) C encT (.inr .enc)) ≤ 40 :=
    mkNq _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
  have hDec : FsExprCap pe false 0 6450 20000 (hybOpMacroExt ℓ (Pt := Pt) C encT (.inr .dec)) ∧
      exprVarCount (hybOpMacroExt ℓ (Pt := Pt) C encT (.inr .dec)) ≤ 90 :=
    mkNq _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
  have hEqM : FsExprCap pe true 120 120 100 (swOpMacroExt ℓ (Pt := Pt) C encT (.inl .eqM)) :=
    fsExprCap_of_ast_qf pe _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
  have hEqC : FsExprCap pe true 500 500 300 (swOpMacroExt ℓ (Pt := Pt) C encT (.inl .eqC)) :=
    fsExprCap_of_ast_qf pe _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
  refine ⟨fun o => ?_, fun o => ?_⟩
  · match o with
    | .inl () | .inr .eqAD => exact mkNq _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
    | .inr .enc => exact hEnc
    | .inr .dec => exact hDec
    | .inr .saltOf | .inr .eqSalt =>
      exact ⟨⟨fun _ => rfl, fun _ => Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
        Nat.le_of_ble_eq_true rfl, exprOps_fsSmallHmacExt_of_zero _ le_rfl⟩, Nat.le_of_ble_eq_true rfl⟩
    | .inr .eqM => exact ⟨hEqM, (exprVarCount_eq_ast coinI _).symm ▸ (by auto_ast)⟩
    | .inr .eqC => exact ⟨hEqC, (exprVarCount_eq_ast coinI _).symm ▸ (by auto_ast)⟩
  · match o with
    | .inl .enc | .inl .dec | .inl .eqAD | .inr (.inl .eqAD) | .inr (.inr .hdrOf) =>
      exact fsExprCap_of_ast_nq pe _ (by auto_ast) (by auto_ast) (by auto_ast)
    | .inr (.inl .enc) => exact hEnc.1
    | .inr (.inl .dec) => exact hDec.1
    | .inl .eqM | .inr (.inl .eqM) => exact hEqM
    | .inl .eqC | .inr (.inl .eqC) => exact hEqC
    | .inl .saltOf | .inr (.inl .saltOf) | .inl .eqSalt | .inr (.inl .eqSalt)
    | .inr (.inr .idsOf) | .inr (.inr .eqHdr) | .inr (.inr .fitPlainOp) =>
      dsimp only [swOpWS]
      exact fsExprCap_of_ast_qf pe _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

section SampBounds

variable {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
  (pe : TEmbed (sessPrimSpec ℓ Pt) T') (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T')
  (qL : (withOpQ I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none)).Tag → ℕ)

private abbrev FsSampCap {Γ t} (bL bW : ℕ) (c : Comp fsExtO I Γ t) : Prop :=
  liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsL) 200 qL c ≤ bL ∧
  compOpW (dynOpW (fsOpWS ℓ)) c ≤ bW ∧
  CompOps fsSmallHmacOpExt c

private abbrev IsBaseSamp {Γ t} (c : Comp fsOps I Γ t) : Prop :=
  ∃ (s0 : I.smp.Samp) (hs : I.smp.sDom s0 = .unit) (ht : I.smp.sTy s0 = t),
    c = Eq.rec (motive := fun u _ => Comp fsOps I Γ u) (Comp.sample s0 (hs ▸ Expr.unit)) ht

private theorem baseSampExt_bounds {Γ} (s0 : I.smp.Samp) (hs : I.smp.sDom s0 = .unit) :
    let c := Comp.sample (O := fsOps) (I := I) (Γ := Γ) s0 (hs ▸ Expr.unit)
    FsSampCap pe I E qL 220 0 (liftStaticC c) ∧ (∀ w, astCompM (opWSpec I w) c = 0) ∧ CompOps fsSmallHmacOp c := by
  have hU : ∀ {u} (e : Expr fsOps Γ u), (∃ h : u = .unit, e = h ▸ .unit) →
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsL) (fun g => qL (.inl g)) (liftStaticE e) = 4 ∧
      qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (liftStaticE e) = true ∧
      exprOpW (dynOpW (fsOpWS ℓ)) (liftStaticE e) = 0 ∧
      (∀ w, astExprM (opWSpec I w) e = 0) ∧ ExprOps fsSmallHmacOp e := by
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, fun _ => rfl, trivial⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hU (hs ▸ Expr.unit) ⟨hs, rfl⟩
  exact ⟨⟨by
      dsimp only [liftStaticC, liftCompLen, Option.isSome]
      simp only [Bool.false_eq_true, ↓reduceDIte]
      erw [h1, h2]
      decide,
    by
      dsimp only [liftStaticC, compOpW]
      rw [h3],
    compOps_liftStaticC (fun _ h => h) _ h5⟩,
    fun w => by
      dsimp only [astCompM]
      rw [h4 w]
      rfl, h5⟩

private theorem baseSampCast_bounds {Γ t} {c : Comp fsOps I Γ t} (hc : IsBaseSamp I c) :
    FsSampCap pe I E qL 220 0 (liftStaticC c) ∧ (∀ w, astCompM (opWSpec I w) c = 0) ∧ CompOps fsSmallHmacOp c := by
  rcases hc with ⟨s0, hs, rfl, rfl⟩
  exact baseSampExt_bounds pe I E qL s0 hs

private theorem sampleIdeal_bounds
    (hqInl : ∀ g, qL (.inl g) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g)
    {smp : ∀ {Δ} (b : AtomicBaseUnif), Comp fsOps I Δ (.base b.sort)}
    (hSmp : ∀ {Δ} b, IsBaseSamp I (smp (Δ := Δ) b)) :
    FsSampCap pe I E qL 4200 34000 (liftStaticC (sampleIdealComp ℓ Pt C encT smp)) := by
  have hB := baseSampCast_bounds pe I E qL (hSmp (Δ := [B 32, slotAdT]) .bv128)
  have hsu1 := hB.1.1
  have hsW1 := (hB.2.1 (fsOpWS ℓ)).le
  have hBadOf := (hB.2.1 (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))).le
  refine ⟨?_, by
      rw [compOpW_liftStaticC, compOpW_eq_ast]
      auto_ast,
    compOps_liftStaticC (fun _ h => h) _
      (compOps_of_opW_zero (I := I) fsSmallHmac_of_bad_zero (by auto_ast))⟩
  have hTM := fsExt_tight_compLe_lift (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe
  have hRet : liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsL)
      (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) (liftStaticE
        (.pair (.pair (.letE (.pair (lHeaderExpr ℓ Pt C encT (.var (.succ (.succ .zero))))
          (.var (.succ .zero))) (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT)))
          (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT (.var (.succ (.succ .zero)))) :
          Expr fsOps [.base .u64, B 32, slotAdT] _)) ≤ 3100 := by
    rw [liftExprLen_eq_ast coinI _ _ _ (fun _ => 0) (fun _ => 0) Empty.elim Empty.elim]
    auto_ast
  dsimp only [sampleIdealComp, sampleU64Comp, liftStaticC, liftCompLen]
  rw [show (fun g => qL (.inl g)) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS from funext hqInl]
  generalize liftExprLen _ _ _ (liftStaticE (.pair (.pair (.letE _ _) _) _)) = retL at hRet ⊢
  generalize liftCompLen I E _ (fun _ => none) _ 200 qL (liftStaticC (smp _)) = suL at hsu1 ⊢
  simp only [liftExprLen, qFree, liftStaticE, opPure, dynOpQTbl, fsTbl, OpQTbl.sum, OpQTbl.none',
    Option.map, Option.isSome, Bool.not_false, Bool.and_self, Bool.false_eq_true,
    ↓reduceIte, tightExprLen, dynOpLen, fsOpLenS, pureOpLenTight, isCompMFTbl0Op]
  omega

private theorem sampleMsgKey_bounds
    (hqInl : ∀ g, qL (.inl g) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g) {Γ}
    {smp : ∀ {Δ} (b : AtomicBaseUnif), Comp fsOps I Δ (.base b.sort)}
    (hSmp : ∀ {Δ} b, IsBaseSamp I (smp (Δ := Δ) b)) :
    FsSampCap pe I E qL 750 0 (liftStaticC (sampleMsgKeyComp ℓ Pt C encT (Γ := Γ) smp)) := by
  have hS := fun {Δ} b => baseSampCast_bounds pe I E qL (hSmp (Δ := Δ) b)
  refine ⟨?_, by
      rw [compOpW_liftStaticC]
      dsimp only [sampleMsgKeyComp, compOpW, exprOpW]
      rw [compOpW_eq_ast, compOpW_eq_ast, compOpW_eq_ast, (hS _).2.1, (hS _).2.1, (hS _).2.1],
    compOps_liftStaticC (fun _ h => h) _ ⟨(hS _).2.2, (hS _).2.2, (hS _).2.2, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩
  have := (hS (Δ := Γ) .bv256).1.1
  have := (hS (Δ := .base AtomicBaseUnif.bv256.sort :: Γ) .bv128).1.1
  have := (hS (Δ := .base AtomicBaseUnif.bv128.sort :: .base AtomicBaseUnif.bv256.sort :: Γ) .bv256).1.1
  dsimp only [sampleMsgKeyComp, liftStaticC, liftStaticE, liftCompLen]
  rw [show (fun g => qL (.inl g)) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS from funext hqInl]
  simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
  omega

end SampBounds

end SharpFsMacros

/-! ## §3. Unified Sharp Source Bounds (`HybridCosted` & `slotSalt{Enc,Dec}C`) -/

section SourceBodies

variable {CK MK AD M C : Type}
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  [SampleableType MK] [SampleableType CK]
  (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C)
  (G : ℕ → PRGScheme CK (CK × MK))
  {ι : Type} {T : OracleSpec ι}

private abbrev FSig (CK MK AD M C : Type) := fsSig CK MK AD Unit M C

private abbrev FSU := unifSamplers (S := FSig CK MK AD M C) fsStateSampleSort (fun _ => 1)

private abbrev HOps :=
  Ops.sum
    (prgOps (S := FSig CK MK AD M C)
      (Ty.prod Ty.nat (Ty.base .ss)) (Ty.prod (Ty.base .ss) (Ty.base .rs))
      (fun pw => PRGScheme.gen (G (Prod.fst pw)) (Prod.snd pw)) 1)
    (otccaOps (S := FSig CK MK AD M C)
      (Ty.base .rs) (Ty.prod Ty.nat (Ty.base .ad)) (Ty.base .ad)
      (Ty.base .msg) (Ty.base .ct) ae 1 Ty.unit (fun _ => ()))

private abbrev HT (CK MK AD M C : Type) := Ty (FSig CK MK AD M C)

private def slotOtccaLenSharp : OTCCATag → ℕ
  | .enc => 14400
  | .dec => 12000

private structure HybCost (I : Iface (FSig CK MK AD M C) T) where
  sL : I.smp.Samp → ℕ
  sW : I.smp.Samp → ℕ
  sSC : I.smp.Samp → ℕ
  qL : I.Tag → ℕ
  qW : I.Tag → ℕ
  qQ : I.Tag → ℕ
  qSC : I.Tag → ℕ

local notation "hybSpecT(" I "," K ")" =>
  tightLenSpec (O := HOps ae G) I hybOpT (fun s => HybCost.sL K s + 6) (fun g => HybCost.qL K g + 6)
local notation "hybSpecM(" I "," K ")" =>
  macroLenSpec (O := HOps ae G) I (fun o => hybOpM o + 6)
    (fun s => HybCost.sL K s + 6) (fun g => HybCost.qL K g + 6)
local notation "hybSpecW(" I "," K ")" =>
  addSpec (opWSpec (O := HOps ae G) I hybOpWS) (sqWeightSpec (O := HOps ae G) I (HybCost.sW K) (HybCost.qW K))
local notation "hybSpecSC(" I "," K ")" =>
  addSpec (smallCtrlSpec _ (HOps ae G) I) (sqWeightSpec (O := HOps ae G) I (HybCost.sSC K) (HybCost.qSC K))
local notation "hybSpecV(" I ")" =>
  addSpec (varCountSpec _ (HOps ae G) I) (opWSpec (O := HOps ae G) I hybOpVarS)

omit [SampleableType MK] [SampleableType CK] in
private theorem hybOpT_compLe_hybOpM {I : Iface (FSig CK MK AD M C) T} (K : HybCost I) :
    (hybSpecT(I, K)).CompLe (hybSpecM(I, K)) :=
  tightLenSpec_compLe_macroLenSpec fun o => by
    dsimp only [hybOpT]
    split_ifs
    all_goals omega

private abbrev HybCap {I : Iface (FSig CK MK AD M C) T} (K : HybCost I)
    (bL bW bQ bSC bLC bV : ℕ) {Γ t} (c : Comp (HOps ae G) I Γ t) : Prop :=
  qfCompLen hybOpQ hybOpT hybOpM K.sL K.qL c ≤ bL ∧
  compOpW hybOpWS c + compSQWeight K.sW K.qW c ≤ bW ∧
  compQWeight K.qQ c ≤ bQ ∧
  compSmallCtrlNodes c + compSQWeight K.sSC K.qSC c ≤ bSC ∧
  compLoopCtrlNodes c ≤ bLC ∧
  compVarCount c + compOpW hybOpVarS c ≤ bV

private abbrev HybAstCap1 {I : Iface (FSig CK MK AD M C) T} (K : HybCost I)
    (bL bW bQ bSC bLC bV : ℕ) {Γ t} (c : Comp (HOps ae G) I Γ t) : Prop :=
  astCompQF (fun o => !hybOpQ o) (hybSpecT(I, K)) (hybSpecM(I, K)) c ≤ bL ∧
  astCompM (hybSpecW(I, K)) c ≤ bW ∧
  astCompM (qWeightSpec (O := HOps ae G) I K.qQ) c ≤ bQ ∧
  astCompM (hybSpecSC(I, K)) c ≤ bSC ∧
  astCompM (loopCtrlSpec _ (HOps ae G) I) c ≤ bLC ∧
  astCompM (hybSpecV(I)) c ≤ bV

private abbrev HybAstCap {I : Iface (FSig CK MK AD M C) T} (K : HybCost I)
    (bL bW bQ bSC bLC bV : ℕ) {argTy t : HT CK MK AD M C}
    (f : ∀ ⦃Δ : List (HT CK MK AD M C)⦄, Comp (HOps ae G) I (argTy :: Δ) t) : Prop :=
  (∀ ⦃Δ⦄, astCompQF (fun o => !hybOpQ o) (hybSpecT(I, K)) (hybSpecM(I, K)) (f (Δ := Δ)) ≤ bL) ∧
  (∀ ⦃Δ⦄, astCompM (hybSpecW(I, K)) (f (Δ := Δ)) ≤ bW) ∧
  (∀ ⦃Δ⦄, astCompM (qWeightSpec (O := HOps ae G) I K.qQ) (f (Δ := Δ)) ≤ bQ) ∧
  (∀ ⦃Δ⦄, astCompM (hybSpecSC(I, K)) (f (Δ := Δ)) ≤ bSC) ∧
  (∀ ⦃Δ⦄, astCompM (loopCtrlSpec _ (HOps ae G) I) (f (Δ := Δ)) ≤ bLC) ∧
  (∀ ⦃Δ⦄, astCompM (hybSpecV(I)) (f (Δ := Δ)) ≤ bV)

omit [SampleableType MK] [SampleableType CK] in
private theorem hybCap_iff_ast {I : Iface (FSig CK MK AD M C) T} (K : HybCost I)
    (bL bW bQ bSC bLC bV : ℕ) {Γ t} (c : Comp (HOps ae G) I Γ t) :
    HybCap ae G K bL bW bQ bSC bLC bV c ↔ HybAstCap1 ae G K bL bW bQ bSC bLC bV c := by
  dsimp only [HybCap, HybAstCap1]
  rw [qfCompLen_eq_ast (O := HOps ae G) (I := I) hybOpQ hybOpT hybOpM K.sL K.qL,
    compOpW_eq_ast (O := HOps ae G) (I := I) hybOpWS,
    compSQWeight_eq_ast (O := HOps ae G) (I := I) K.sW K.qW, astCompM_addSpec,
    compQWeight_eq_ast (O := HOps ae G) (I := I) K.qQ,
    compSmallCtrlNodes_eq_ast (O := HOps ae G) (I := I),
    compSQWeight_eq_ast (O := HOps ae G) (I := I) K.sSC K.qSC, astCompM_addSpec,
    compLoopCtrlNodes_eq_ast (O := HOps ae G) (I := I),
    compVarCount_eq_ast (O := HOps ae G) (I := I),
    compOpW_eq_ast (O := HOps ae G) (I := I) hybOpVarS, astCompM_addSpec]

omit [SampleableType MK] [SampleableType CK] in
private theorem hybAstCap_of_forall {I : Iface (FSig CK MK AD M C) T} {K : HybCost I}
    {bL bW bQ bSC bLC bV : ℕ} {argTy t : HT CK MK AD M C}
    {f : ∀ ⦃Δ : List (HT CK MK AD M C)⦄, Comp (HOps ae G) I (argTy :: Δ) t}
    (h : ∀ ⦃Δ⦄, HybAstCap1 ae G K bL bW bQ bSC bLC bV (f (Δ := Δ))) :
    HybAstCap ae G K bL bW bQ bSC bLC bV f :=
  ⟨fun ⦃Δ⦄ => (h (Δ := Δ)).1, fun ⦃Δ⦄ => (h (Δ := Δ)).2.1, fun ⦃Δ⦄ => (h (Δ := Δ)).2.2.1,
    fun ⦃Δ⦄ => (h (Δ := Δ)).2.2.2.1, fun ⦃Δ⦄ => (h (Δ := Δ)).2.2.2.2.1,
    fun ⦃Δ⦄ => (h (Δ := Δ)).2.2.2.2.2⟩

private abbrev DecSpec {I : Iface (FSig CK MK AD M C) T} (K : HybCost I)
    (specialDec : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) I Δ (.opt (.base .msg)))) : Prop :=
  ∀ sDec, specialDec = some sDec →
    ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
      HybCap ae G K (qfExprLen hybOpQ hybOpT hybOpM e + 150) (exprOpW hybOpWS e) 12000 5 0
        (exprVarCount e + exprOpW hybOpVarS e + 5) (sDec e)

private abbrev IdealSpec {I : Iface (FSig CK MK AD M C) T} (K : HybCost I)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) →
      Comp (HOps ae G) I Δ (.base .ct)) : Prop :=
  ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
    HybCap ae G K (qfExprLen hybOpQ hybOpT hybOpM e + 4250) (exprOpW hybOpWS e + 34000) 0 11 0
      (exprVarCount e + exprOpW hybOpVarS e + 20) (sampleIdeal e)

private abbrev EncSpec {I : Iface (FSig CK MK AD M C) T} (K : HybCost I)
    (specialEnc : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) I Δ (.base .ct))) : Prop :=
  ∀ sEnc, specialEnc = some sEnc →
    ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
      HybCap ae G K (2 * qfExprLen hybOpQ hybOpT hybOpM e + 4550) (2 * exprOpW hybOpWS e + 34000)
        14400 17 0 (2 * (exprVarCount e + exprOpW hybOpVarS e) + 30) (sEnc e)

private abbrev UnifSampOK {I₀ : Iface (FSig CK MK AD M C) T} (K : HybCost (I₀.withSamp FSU)) : Prop :=
  (∀ b, K.sL (.inr (.base b)) ≤ 220) ∧ (∀ b, K.sW (.inr (.base b)) = 0) ∧ (∀ b, K.sSC (.inr (.base b)) ≤ 2)

private theorem rHyb_genUpTo_ast {I₀ : Iface (FSig CK MK AD M C) T}
    {K : HybCost (I₀.withSamp FSU)} (hU : UnifSampOK K) (maxSkip jPos : ℕ) :
    HybAstCap ae G K 5650 30000 0 30 2 60
      (fun ⦃Δ⦄ => genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) := by
  rcases K with ⟨sL, sW, sSC, qL, qW, qQ, qSC⟩
  have ⟨hL0, hL1, hW0, hW1, hS0, hS1⟩ :
      sL (.inr (.base false)) ≤ 220 ∧ sL (.inr (.base true)) ≤ 220 ∧
      sW (.inr (.base false)) = 0 ∧ sW (.inr (.base true)) = 0 ∧
      sSC (.inr (.base false)) ≤ 2 ∧ sSC (.inr (.base true)) ≤ 2 :=
    ⟨hU.1 false, hU.1 true, hU.2.1 false, hU.2.1 true, hU.2.2 false, hU.2.2 true⟩
  have hTM := hybOpT_compLe_hybOpM ae G ⟨sL, sW, sSC, qL, qW, qQ, qSC⟩
  refine ⟨fun ⦃Δ⦄ => by auto_ast, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => by auto_ast,
    fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => by auto_ast, fun ⦃Δ⦄ => by auto_ast⟩
  all_goals
    rw [← astCompM_addSpec]
    auto_ast

omit [SampleableType MK] [SampleableType CK] in
private theorem hybCap_weaken_qf {I : Iface (FSig CK MK AD M C) T} {K : HybCost I}
    {bL bW bQ bSC bLC bV bL' bW' bV' : ℕ} {Γ t} {c : Comp (HOps ae G) I Γ t}
    (h : HybCap ae G K bL bW bQ bSC bLC bV c) (hL : bL ≤ bL') (hW : bW ≤ bW') (hV : bV ≤ bV') :
    HybAstCap1 ae G K bL' bW' bQ bSC bLC bV' c :=
  (hybCap_iff_ast ae G K bL' bW' bQ bSC bLC bV' c).mp
    ⟨h.1.trans hL, h.2.1.trans hW, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.trans hV⟩

omit [SampleableType MK] [SampleableType CK] in
private theorem rHyb_decIdx_ast {I : Iface (FSig CK MK AD M C) T} {K : HybCost I} (mSlot : ℕ)
    (specialDec : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) I Δ (.opt (.base .msg)))) (hSpec : DecSpec ae G K specialDec) :
    HybAstCap ae G K 8000 21000 12000 15 0 160
      (fun ⦃Δ⦄ => decIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot specialDec) := by
  have hTM := hybOpT_compLe_hybOpM ae G K
  refine hybAstCap_of_forall ae G fun ⦃Δ⦄ => ?_
  cases hsp : specialDec with
  | none => exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩
  | some sDec =>
    obtain ⟨hls, hws, hqs, hscs, hlcs, hvs⟩ := hybCap_weaken_qf ae G
      (hSpec sDec hsp (Δ := (.prod (.prod (.opt (.base .msg))
          (.prod .nat (.prod (.base .ad) (.base .ct)))) hsTy) :: Δ)
        (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0))))) (.snd (.snd (.snd (.fst .v0))))))
      (bL' := 333) (bW' := 0) (bV' := 8)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

omit [SampleableType MK] [SampleableType CK] in
private theorem rHyb_encIdx_ast {I : Iface (FSig CK MK AD M C) T} {K : HybCost I} (mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) I Δ (.base .ct))
    (hId : IdealSpec ae G K sampleIdeal)
    (specialEnc : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) I Δ (.base .ct))) (hSpec : EncSpec ae G K specialEnc) :
    HybAstCap ae G K 19500 120000 14400 45 0 180
      (fun ⦃Δ⦄ => encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) := by
  rcases K with ⟨sL, sW, sSC, qL, qW, qQ, qSC⟩
  have hTM := hybOpT_compLe_hybOpM ae G ⟨sL, sW, sSC, qL, qW, qQ, qSC⟩
  refine hybAstCap_of_forall ae G fun ⦃Δ⦄ => ?_
  dsimp only [HybAstCap1]
  obtain ⟨hli1, hwi1, hqi1, hsci1, hlci1, hvi1⟩ := hybCap_weaken_qf ae G
    (hId (Δ := (.prod (.prod .nat (.prod (.base .ad) (.base .msg))) hsTy) :: Δ)
      (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))))
    (bL' := 4330) (bW' := 34000) (bV' := 22)
    (by
      dsimp only [Expr.v0, qfExprLen, exprQFree, tightExprLen]
      simp only [Bool.and_true, ↓reduceIte]
      omega)
    (Nat.zero_add 34000).le (Nat.le_of_ble_eq_true rfl)
  dsimp only [] at hli1 hwi1 hqi1 hsci1 hlci1 hvi1
  cases hsp : specialEnc with
  | none => exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩
  | some sEnc =>
    obtain ⟨hls, hws, hqs, hscs, hlcs, hvs⟩ := hybCap_weaken_qf ae G
      (hSpec sEnc hsp (Δ := (.prod (.prod .nat (.prod (.base .ad) (.base .msg))) hsTy) :: Δ)
        (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0)))))
      (bL' := 4820) (bW' := 34000) (bV' := 36)
      (by
        dsimp only [Expr.v0, qfExprLen, exprQFree, tightExprLen]
        simp only [Bool.and_true, ↓reduceIte]
        omega)
      (Nat.zero_add 34000).le (Nat.le_of_ble_eq_true rfl)
    dsimp only [] at hls hws hqs hscs hlcs hvs
    exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

private theorem rHyb_trCh_caps {I₀ : Iface (FSig CK MK AD M C) T} {K : HybCost (I₀.withSamp FSU)}
    (hU : UnifSampOK K) (maxSkip jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (hId : IdealSpec ae G K sampleIdeal)
    (specialEnc : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct)))
    (hSpecE : EncSpec ae G K specialEnc) (Γ : List (HT CK MK AD M C)) :
    HybCap ae G K 27000 155000 14400 85 2 320
      (transmitBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc) ∧
    HybCap ae G K 27500 150000 14400 90 2 320
      (challengeBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc) := by
  have hTM := hybOpT_compLe_hybOpM ae G K
  obtain ⟨hlg, hwg, hqg, hscg, hlcg, hvg⟩ := rHyb_genUpTo_ast ae G hU maxSkip jPos
  obtain ⟨hle, hwe, hqe, hsce, hlce, hve⟩ := rHyb_encIdx_ast ae G mSlot sampleIdeal hId specialEnc hSpecE
  dsimp only [] at hlg hwg hqg hscg hlcg hvg hle hwe hqe hsce hlce hve
  exact ⟨(hybCap_iff_ast ae G K _ _ _ _ _ _ _).mpr
      ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩,
    (hybCap_iff_ast ae G K _ _ _ _ _ _ _).mpr
      ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩⟩

private theorem rHyb_corruptSender_caps {I₀ : Iface (FSig CK MK AD M C) T}
    {K : HybCost (I₀.withSamp FSU)} (hU : UnifSampOK K)
    (qR : ℕ) (la : Bool) (Γ : List (HT CK MK AD M C)) :
    qfCompLen hybOpQ hybOpT hybOpM K.sL K.qL
      (corruptSenderBody (I₀ := I₀) (Γ := Γ) ae G 1 1 qR la) ≤ 6500 ∧
    compOpW hybOpWS (corruptSenderBody (I₀ := I₀) (Γ := Γ) ae G 1 1 qR la) +
      compSQWeight K.sW K.qW (corruptSenderBody (I₀ := I₀) (Γ := Γ) ae G 1 1 qR la) ≤ 20000 := by
  rcases K with ⟨sL, sW, sSC, qL, qW, qQ, qSC⟩
  have ⟨hL0, hL1, hW0, hW1⟩ :
      sL (.inr (.base false)) ≤ 220 ∧ sL (.inr (.base true)) ≤ 220 ∧
      sW (.inr (.base false)) = 0 ∧ sW (.inr (.base true)) = 0 :=
    ⟨hU.1 false, hU.1 true, hU.2.1 false, hU.2.1 true⟩
  have hTM := hybOpT_compLe_hybOpM ae G ⟨sL, sW, sSC, qL, qW, qQ, qSC⟩
  rw [qfCompLen_eq_ast (O := HOps ae G) (I := I₀.withSamp FSU) hybOpQ hybOpT hybOpM sL qL,
    compOpW_eq_ast (O := HOps ae G) (I := I₀.withSamp FSU) hybOpWS,
    compSQWeight_eq_ast (O := HOps ae G) (I := I₀.withSamp FSU) sW qW]
  cases la
  all_goals exact ⟨by auto_ast, by auto_ast⟩

private theorem rHyb_dlIj_caps {I₀ : Iface (FSig CK MK AD M C) T} {K : HybCost (I₀.withSamp FSU)}
    (hU : UnifSampOK K) (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : DecSpec ae G K specialDec) (Γ : List (HT CK MK AD M C)) :
    HybCap ae G K 34300 90000 24000 105 4 660
      (deliverBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la specialDec) ∧
    HybCap ae G K 32800 90000 24000 105 4 650
      (injectBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la specialDec) := by
  have hTM := hybOpT_compLe_hybOpM ae G K
  obtain ⟨hlg, hwg, hqg, hscg, hlcg, hvg⟩ := rHyb_genUpTo_ast ae G hU maxSkip jPos
  obtain ⟨hld, hwd, hqd, hscd, hlcd, hvd⟩ := rHyb_decIdx_ast ae G mSlot specialDec hSpecD
  dsimp only [] at hlg hwg hqg hscg hlcg hvg hld hwd hqd hscd hlcd hvd
  have hRec : HybAstCap ae G K 24800 85000 24000 90 4 500
      (fun ⦃Δ⦄ => receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) := by
    cases la
    all_goals
      exact ⟨fun ⦃Δ⦄ => by auto_ast, fun ⦃Δ⦄ => by auto_ast, fun ⦃Δ⦄ => by auto_ast,
        fun ⦃Δ⦄ => by auto_ast, fun ⦃Δ⦄ => by auto_ast, fun ⦃Δ⦄ => by auto_ast⟩
  obtain ⟨hlr, hwr, hqr, hscr, hlcr, hvr⟩ := hRec
  dsimp only [] at hlr hwr hqr hscr hlcr hvr
  exact ⟨(hybCap_iff_ast ae G K _ _ _ _ _ _ _).mpr
      ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩,
    (hybCap_iff_ast ae G K _ _ _ _ _ _ _).mpr
      ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩⟩

end SourceBodies

section SlotSaltBodies

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)

private abbrev swSrcOps := saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1
private abbrev swSrcIface := slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1

private def slotSwSampLSharp : (swSrcIface (ℓ := ℓ) (Pt := Pt) C encT).smp.Samp → ℕ
  | .inl () => 4200
  | .inr (.base false) => 750
  | .inr _ => 220

private def slotSwSampWS : (swSrcIface (ℓ := ℓ) (Pt := Pt) C encT).smp.Samp → ℕ
  | .inl () => 34000
  | .inr _ => 0

private theorem slotSaltEncDec_capsS (nf : Bool) (qSim : ℕ) :
    let cE := slotSaltEncC (Γ := []) (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim
    let cD := slotSaltDecC (Γ := []) (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim
    (qfCompLen swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110) cE ≤ 13900 ∧
      compOpW swOpWS cE + compSQWeight (slotSwSampWS C encT) (fun _ => 0) cE ≤ 100000) ∧
    (qfCompLen swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110) cD ≤ 11500 ∧
      compOpW swOpWS cD + compSQWeight (slotSwSampWS C encT) (fun _ => 0) cD ≤ 100000) := by
  let Isw := swSrcIface (ℓ := ℓ) (Pt := Pt) C encT
  let sL := slotSwSampLSharp (ℓ := ℓ) (Pt := Pt) C encT
  let sW := slotSwSampWS (ℓ := ℓ) (Pt := Pt) C encT
  let spT := tightLenSpec (O := swSrcOps (ℓ := ℓ) C encT) Isw swOpT (fun s => sL s + 6) (fun _ => 110 + 6)
  let spM := macroLenSpec (O := swSrcOps (ℓ := ℓ) C encT) Isw (fun o => swOpM o + 6) (fun s => sL s + 6)
    (fun _ => 110 + 6)
  have hTM : spT.CompLe spM := tightLenSpec_compLe_macroLenSpec fun o => by
    dsimp only [swOpT]
    split_ifs
    all_goals omega
  have hAst := fun {Γ t bL bW} (c : Comp (swSrcOps (ℓ := ℓ) C encT) Isw Γ t)
      (hL : astCompQF (fun o => !swOpQ o) spT spM c ≤ bL)
      (hW : astCompM (opWSpec Isw swOpWS) c + astCompM (sqWeightSpec Isw sW (fun _ => 0)) c ≤ bW) => by
    rw [← qfCompLen_eq_ast (O := swSrcOps (ℓ := ℓ) C encT) swOpQ swOpT swOpM sL _] at hL
    rw [← compOpW_eq_ast (O := swSrcOps (ℓ := ℓ) C encT) swOpWS,
      ← compSQWeight_eq_ast (O := swSrcOps (ℓ := ℓ) C encT) sW _] at hW
    exact And.intro hL hW
  refine ⟨hAst _ (by auto_ast) (by auto_ast), ?_⟩
  cases nf
  all_goals exact hAst _ (by auto_ast) (by auto_ast)

end SlotSaltBodies

/-! ## §4. Sharp Router Macro Bounds & Exported Multi-FS Tight/Sharp Transfers -/

section Fig8Base

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "hdrI" => withAtomicSmp (fsaeadHeaderIface ℓ Pt)
local notation "midE" => TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
local notation "f8T" => f8Tbl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
  (encPt := encPt) (encT := encT) (lam := lam) (W := FsG Pt ℓ)
local notation "f8PT" => ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)
local notation "peF" => TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
local notation "fsT" => fsTbl ℓ Pt peF C encT
local notation "slotI" => slotOtccaTargetIface ℓ Pt
local notation "coinI" => coinOnlyBaseIface ℓ Pt
local notation "F8O" => F8ExtOps ℓ Pt C Dh encPt encT lam
local notation "F8L" => f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
  (encPt := encPt) (encT := encT) (lam := lam)
local notation "F8W" => f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
  (encPt := encPt) (encT := encT) (lam := lam)
local notation "f8HmacOp" => fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
  (encPt := encPt) (encT := encT) (lam := lam)
local notation "lFsE" => liftFsExprExt ℓ Pt C Dh encPt encT lam

private theorem astExprM_liftFsExprExt {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (sp : AstCostSpec (atomicSig ℓ Pt) F8O I) :
    ∀ {Γ t} (e : Expr (FsExtOps ℓ Pt C encT) Γ t),
      astExprM sp (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
        astExprM (mapStructSpec I sp (fun o => sp.cOp (fsToF8ExtOp o)) sp.cSample sp.cQuery) e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    rcases o with o | (_ | _)
    all_goals
      dsimp only [liftFsExprExt, astExprM, fsToF8ExtOp, mapStructSpec]
      erw [ih]
      rfl
  | _ =>
    dsimp only [liftFsExprExt, astExprM]
    simp only [*]
    rfl

private theorem astCompM_liftFsSlotCompExt (sp : AstCostSpec (atomicSig ℓ Pt) F8O slotI) :
    ∀ {Γ t} (c : Comp (FsExtOps ℓ Pt C encT) slotI Γ t),
      astCompM sp (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
        astCompM (mapStructSpec slotI sp
          (fun o => sp.cOp (fsToF8ExtOp o)) sp.cSample sp.cQuery) c := by
  intro _ _ c
  induction c with
  | _ =>
    dsimp only [liftFsSlotCompExt, astCompM]
    simp only [astExprM_liftFsExprExt, *]
    rfl

private theorem exprOps_liftFsExprExt :
    ∀ {Γ t} (e : Expr (FsExtOps ℓ Pt C encT) Γ t),
      ExprOps fsSmallHmacOpExt e → ExprOps f8HmacOp (lFsE e) := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact fun _ => trivial
  | op o _ ih =>
    intro h
    rcases o with (_ | (⟨⟩ | s)) | (_ | _)
    · exact ⟨rfl, ih h.2⟩
    · exact ⟨rfl, ih h.2⟩
    · refine ⟨?_, ih h.2⟩
      cases s with
      | hmacSha256Op _ => exact decide_eq_true h.1
      | _ => rfl
    all_goals exact ⟨trivial, ih h.2⟩
  | _ =>
    intro h
    simp only [liftFsExprExt, ExprOps] at h ⊢
    tauto

private theorem liftBaseSampExt_bounds [SampleableType Pt]
    (s : (coinI).smp.Samp) {Γ} (e : Expr F8O Γ .unit) :
    liftCompLen hdrI midE (dynOpQTbl f8T) f8PT (dynOpLen F8L) 200
        (dynTagQL hdrI midE f8T f8PT (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
        (liftBaseSampExt ℓ Pt C Dh encPt encT lam s e) =
      liftExprLen (dynOpQTbl f8T) (dynOpLen F8L) (dynOpQL f8T (f8OpQL (W := FsG Pt ℓ))) e + 200 +
        (if qFree (dynOpQTbl f8T) e = true then 0 else 12) ∧
    compOpW (dynOpW F8W) (liftBaseSampExt ℓ Pt C Dh encPt encT lam s e) = exprOpW (dynOpW F8W) e ∧
    (ExprOps f8HmacOp e → CompOps f8HmacOp (liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)) := by
  rcases s with _ | _ | (_ | _)
  all_goals
    exact ⟨by
        dsimp only [liftBaseSampExt, liftCompLen, ptStbl, Option.isSome]
        simp only [Bool.false_eq_true, ↓reduceDIte]
        rfl,
      rfl, fun h => h⟩

private theorem exprOps_elimDynExpr_smallHmac :
    ∀ {Γ t} (e : Expr F8O Γ t), ExprOps f8HmacOp e →
      ExprOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) o = true)
        (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact fun _ => trivial
  | op o _ ih =>
    intro h
    rcases o with _ | (isB | odd)
    · exact ⟨h.1, ih h.2⟩
    · cases isB
      all_goals exact ⟨ih h.2, trivial⟩
    · cases odd
      all_goals exact ⟨ih h.2, ⟨rfl, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩⟩
  | _ =>
    intro h
    simp only [elimDynExpr, ExprOps] at h ⊢
    tauto

private theorem compOps_elimDynComp_smallHmac {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ t} (c : Comp F8O I Γ t), CompOps f8HmacOp c →
      CompOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) o = true)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) := by
  intro _ _ c
  have hE := fun {Γ' t'} (e : Expr F8O Γ' t') => exprOps_elimDynExpr_smallHmac e
  induction c with
  | _ =>
    intro h
    simp only [elimDynComp, CompOps] at h ⊢
    tauto

private theorem qFree_liftStaticE_f8 :
    ∀ {Γ t} (e : Expr (F8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      qFree (dynOpQTbl f8T) (liftStaticE e) = qFree f8T e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih =>
    dsimp only [liftStaticE, qFree, dynOpQTbl]
    rw [Option.isSome_map, ih]
  | _ => simp only [liftStaticE, qFree, *]

private theorem liftExprLen_liftStaticE_f8 :
    ∀ {Γ t} (e : Expr (F8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      liftExprLen (dynOpQTbl f8T) (dynOpLen F8L) (dynOpQL f8T (f8OpQL (W := FsG Pt ℓ))) (liftStaticE e) =
        liftExprLen f8T F8L (f8OpQL (W := FsG Pt ℓ)) e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    conv_lhs => unfold liftExprLen
    conv_rhs => unfold liftExprLen
    rw [qFree_liftStaticE_f8]
    split_ifs
    · exact tightExprLen_liftStaticE F8L _
    · have hmap : (dynOpQTbl f8T (.inl o)).isSome = (f8T o).isSome := Option.isSome_map
      dsimp only [liftStaticE]
      by_cases hs : (f8T o).isSome = true
      · simp only [hs, hmap.trans hs, ↓reduceDIte, dynOpQL, ih]
      · have hf := Bool.eq_false_iff.mpr hs
        simp only [hf, hmap.trans hf, Bool.false_eq_true, ↓reduceDIte, dynOpLen, ih]
  | _ =>
    conv_lhs => unfold liftExprLen
    conv_rhs => unfold liftExprLen
    rw [qFree_liftStaticE_f8]
    split_ifs
    · exact tightExprLen_liftStaticE F8L _
    · dsimp only [liftStaticE]
      simp only [*]

private theorem liftCompLen_liftStaticC_f8 {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (qL : (withOpQ I E f8T (fun _ => none)).Tag → ℕ)
    (hqOp : ∀ g, qL (.inl g) = f8OpQL (W := FsG Pt ℓ) g) :
    ∀ {Γ t} (c : Comp (F8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      liftCompLen I E (dynOpQTbl f8T) (fun _ => none) (dynOpLen F8L) 200
          (dynTagQL I E f8T (fun _ => none) qL) (liftStaticC c) =
        liftCompLen I E f8T (fun _ => none) F8L 200 qL c := by
  have h1 : (fun g => dynTagQL I E f8T (fun _ => none) qL (.inl g)) =
      dynOpQL f8T (f8OpQL (W := FsG Pt ℓ)) := funext fun ⟨o, h⟩ => by
    cases o with
    | inl o => exact hqOp _
    | inr _ => exact nomatch h
  have h2 : (fun g => qL (.inl g)) = f8OpQL (W := FsG Pt ℓ) := funext hqOp
  intro _ _ c
  induction c with
  | _ =>
    dsimp only [liftStaticC, liftCompLen]
    try rw [h1, h2]
    simp only [qFree_liftStaticE_f8, liftExprLen_liftStaticE_f8, dynTagQL, *]

private theorem qFree_liftFsExprExt :
    ∀ {Γ t} (e : Expr (FsExtOps ℓ Pt C encT) Γ t),
      qFree (dynOpQTbl f8T) (lFsE e) = qFree (dynOpQTbl fsT) e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    rcases o with (_ | (⟨⟩ | _)) | (_ | _)
    all_goals
      dsimp only [liftFsExprExt, qFree]
      erw [ih]
      rfl
  | _ => simp only [liftFsExprExt, qFree, *]

private theorem fsToF8_spec_eq (sp₁ : AstCostSpec (atomicSig ℓ Pt) F8O coinI)
    (sp₂ : AstCostSpec (atomicSig ℓ Pt) (FsExtOps ℓ Pt C encT) coinI)
    (h : mapStructSpec coinI sp₁ (fun o => sp₁.cOp (fsToF8ExtOp o)) sp₁.cSample sp₁.cQuery = sp₂)
    {Γ t} (e : Expr (FsExtOps ℓ Pt C encT) Γ t) : astExprM sp₁ (lFsE e) = astExprM sp₂ e :=
  (astExprM_liftFsExprExt sp₁ e).trans (congrArg (fun s => astExprM s e) h)

private theorem tightExprLen_liftFsExprExt {Γ t} (e : Expr (FsExtOps ℓ Pt C encT) Γ t) :
    tightExprLen (dynOpLen F8L) (lFsE e) = tightExprLen (dynOpLen fsOpLenS) e :=
  (tightExprLen_eq_ast coinI _ (fun _ => 0) Empty.elim _).trans <|
    (fsToF8_spec_eq _ _ (by
      dsimp only [mapStructSpec, tightLenSpec]
      congr 1
      funext o
      rcases o with (_ | (⟨⟩ | _)) | (_ | _)
      all_goals rfl) e).trans (tightExprLen_eq_ast coinI _ (fun _ => 0) Empty.elim e).symm

private theorem liftExprLen_liftFsExprExt :
    ∀ {Γ t} (e : Expr (FsExtOps ℓ Pt C encT) Γ t),
      liftExprLen (dynOpQTbl f8T) (dynOpLen F8L) (dynOpQL f8T (f8OpQL (W := FsG Pt ℓ))) (lFsE e) =
        liftExprLen (dynOpQTbl fsT) (dynOpLen fsOpLenS) (dynOpQL fsT fsOpQLS) e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | _ =>
    conv_lhs => unfold liftExprLen
    conv_rhs => unfold liftExprLen
    rw [qFree_liftFsExprExt]
    split_ifs with h
    · exact tightExprLen_liftFsExprExt _
    · clear h
      first
      | (rename_i o _ ih
         rcases o with (_ | (⟨⟩ | _)) | (_ | _)
         all_goals
           dsimp only [liftFsExprExt, dynOpQTbl, f8Tbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
             ptEncTbl, symTbl, Option.map, Option.isSome, dynOpLen, f8OpL, fsOpLenS, dynOpQL, f8OpQL, fsOpQLS]
           simp only [Bool.false_eq_true, ↓reduceDIte]
           erw [ih]
           rfl)
      | (dsimp only [liftFsExprExt]
         simp only [*])

private theorem exprOpW_liftFsExprExt {Γ t} (e : Expr (FsExtOps ℓ Pt C encT) Γ t) :
    exprOpW (dynOpW F8W) (lFsE e) = exprOpW (dynOpW (fsOpWS ℓ)) e :=
  (exprOpW_eq_ast coinI _ _).trans <|
    (fsToF8_spec_eq _ _ (by
      dsimp only [mapStructSpec, opWSpec]
      congr 1
      funext o
      rcases o with (_ | (⟨⟩ | _)) | (_ | _)
      all_goals rfl) e).trans (exprOpW_eq_ast coinI _ e).symm

private def constTagQL {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (opQL : {o : O.Op // (tbl o).isSome = true} → ℕ) (qVal : ℕ) :
    (withOpQ I E tbl (fun _ => none)).Tag → ℕ
  | .inl g₁ => opQL g₁
  | .inr (.inl s) => nomatch s.2
  | .inr (.inr _) => qVal

private theorem compQWeight_compilePureAuxComp_fsMulti [SampleableType Pt]
    (idOf : Party → IdentityKey) (qep qR B0 : ℕ) (w : FSHdrTag → ℕ) {Γ t}
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ t) :
    compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) w
        (compilePureAuxComp
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) c) =
      compQWeight w c := by
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
  erw [compQWeight_compilePureAuxComp (M := M)]
  rw [show (fun s => compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) w (M.sampMacro s)) = fun _ => 0 from
      funext fun s => by
        cases s
        all_goals rfl,
    show (fun g => compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) w (M.queryMacro g)) = w from
      funext fun g => by
        cases g
        all_goals rfl]
  exact compSQWeight_eq_qWeight (fun _ => rfl) c

section RouterAndTransfers

variable [SampleableType Pt] {K : MlKem} {decT : PublicKey → Option Pt}

/-- Sharp per-tag lifted-length cap for `routerQueryMacroExt` (at `sL = 200`, `chalLen = 1100`). -/
@[expose] def routerQLenCap : FSHdrTag → ℕ
  | .tr => 116000 | .ch => 119000 | .cs => 24000 | .cr => 7000 | .dl => 152000 | .ij => 146000

/-- Sharp `qFree`-aware per-tag lifted-length cap values. -/
@[expose] def routerQLenCapSharpVal : FSHdrTag → ℕ
  | .tr => 92000 | .ch => 94000 | .cs => 17000 | .cr => 5000 | .dl => 125000 | .ij => 122000

/-- Sharp per-tag `compOpW` cap for `routerQueryMacroExt`. -/
@[expose] def routerQOpWCap : FSHdrTag → ℕ
  | .tr => 450000 | .ch => 450000 | .cs => 60000 | .cr => 5000 | .dl => 420000 | .ij => 420000

private def slotPhantomTEmbed :
    TEmbed (IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ)
        LibsignalCiphertextWithSalt32)
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)) where
  emb
    | .inl t => .inl t
    | .inr _ => .inl 0
  cast
    | .inl _, a => a
    | .inr (.inl _), _ => none
    | .inr (.inr _), _ => none

private def multiFsPhantomTEmbed :
    TEmbed (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ))
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)) where
  emb
    | .inl t => .inl t
    | .inr ⟨_, q⟩ => .inr (.inr q)
  cast
    | .inl _, a => a
    | .inr ⟨_, _⟩, a => a

local notation "Eslot" => slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
local notation "E1M" => multiFsPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
local notation "f8QL" => dynTagQL hdrI midE f8T f8PT
  (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100))
local notation "f8PureL" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "LCt" => LibsignalCiphertextWithSalt32
local notation "rAe" => lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
local notation "rG" => lChainPRG C.F
local notation "rFSig" => FSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LCt
local notation "rHT" => HT (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LCt
local notation "rHO" => HOps rAe rG

local notation "rIprg" => Iface.withSamp (prgIface rFSig)
  (idealSamplers (S := rFSig) (Ty.prod Ty.nat (Ty.base FSort.ad))
    (Ty.base FSort.ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
local notation "rImul" => otccaIface (S := rFSig)
  (Ty.prod Ty.nat (Ty.base FSort.ad))
  (Ty.base FSort.msg) (Ty.base FSort.ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
local notation "rIpU" => Iface.withSamp rIprg FSU
local notation "rImU" => Iface.withSamp rImul FSU

private abbrev F8HdrComp := Comp F8O hdrI

private abbrev f8LiftL {Γ t}
    (c : F8HdrComp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) Γ t) : ℕ :=
  liftCompLen hdrI midE (dynOpQTbl f8T) f8PT (dynOpLen F8L) 200 f8QL c

private abbrev f8OpWExt {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ t}
    (c : Comp F8O I Γ t) : ℕ :=
  compOpW (dynOpW F8W) c

private abbrev f8HmacExt {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ t}
    (c : Comp F8O I Γ t) : Prop :=
  CompOps f8HmacOp c

private def rCostP : HybCost rIpU where
  sL
    | .inl (.inr ()) => 4200
    | _ => 220
  sW
    | .inl (.inr ()) => 34000
    | _ => 0
  sSC _ := 1
  qL _ := 0
  qW _ := 0
  qQ _ := 0
  qSC _ := 1

private def rCostM : HybCost rImU where
  sL
    | .inl () => 4200
    | .inr _ => 220
  sW
    | .inl () => 34000
    | .inr _ => 0
  sSC
    | .inl () => 10
    | .inr _ => 2
  qL _ := 110
  qW _ := 0
  qQ
    | .enc => slotOtccaLenSharp .enc
    | .dec => slotOtccaLenSharp .dec
  qSC _ := 2

private def rSLCM : (rImU).smp.Samp → ℕ
  | .inl () => 1
  | .inr _ => 0

local notation "rCP" => rCostP (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
local notation "rCM" => rCostM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
local notation "rSLM" => rSLCM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)

private abbrev rIdealP {Δ} (e : Expr rHO Δ (.prod .nat (.base .ad))) :=
  Comp.sample (O := rHO) (I := rIpU) (.inl (.inr ())) e

private abbrev rIdealM {Δ} (e : Expr rHO Δ (.prod .nat (.base .ad))) :=
  Comp.sample (O := rHO) (I := rImU) (.inl ()) e

private abbrev rEncM {Δ} (e : Expr rHO Δ (.prod (.prod .nat (.base .ad)) (.base .msg))) :=
  Comp.bind (Comp.query (O := rHO) (I := rImU) .enc e)
    (.caseOpt (.var .zero) (rIdealM (.fst (exprWk1 e))) (.ret (.var .zero)))

private abbrev rDecM {Δ} (e : Expr rHO Δ (.prod (.prod .nat (.base .ad)) (.base .ct))) :=
  Comp.query (O := rHO) (I := rImU) .dec e

local notation "rQLCoin" =>
  constTagQL coinI (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ)) (dynOpQTbl fsT) (dynOpQL fsT fsOpQLS) 0
local notation "rQL100" => constTagQL slotI Eslot (dynOpQTbl fsT) (dynOpQL fsT fsOpQLS) 100
local notation "rQL50" => constTagQL slotI Eslot (dynOpQTbl fsT) (dynOpQL fsT fsOpQLS) 50

private abbrev RouterCap {Γ t} (lCap wCap : ℕ)
    (c : F8HdrComp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) Γ t) : Prop :=
  f8LiftL c ≤ lCap ∧ f8OpWExt c ≤ wCap ∧ f8HmacExt c

omit [SampleableType Pt] in
private theorem liftStatic_liftFs_eq {Δ t} (e : Expr (FsOps ℓ Pt C encT) Δ t) :
    liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) =
      liftFsExprExt ℓ Pt C Dh encPt encT lam (liftStaticE e) := by
  induction e with
  | op o _ ih =>
    rcases o with _ | (_ | _)
    all_goals
      dsimp only [liftStaticE, liftFsExpr, liftFsExprExt]
      exact congrArg (Expr.op _) ih
  | _ => simp only [liftStaticE, liftFsExpr, liftFsExprExt, *]

omit [SampleableType Pt] in
private theorem smallEnv_of_varOrFst {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (env : ∀ ⦃u⦄, Var Γ u → Expr F8O Δ u)
    (h : ∀ ⦃u⦄ (v : Var Γ u),
      (∃ w, env v = .var w) ∨ (∃ b, ∃ w : Var Δ (.prod u b), env v = .fst (.var w))) :
    SmallEnvMap (dynOpQTbl f8T) (dynOpLen F8L) (dynOpW F8W) env ∧
      ∀ {u} (v : Var Γ u), ExprOps f8HmacOp (env v) := by
  refine ⟨fun _ v => ?_, fun v => ?_⟩
  all_goals
    rcases h v with ⟨_, heq⟩ | ⟨_, _, heq⟩
    all_goals
      rw [heq]
      first
      | exact ⟨rfl, Nat.le_of_ble_eq_true rfl, rfl, rfl⟩
      | trivial

omit [SampleableType Pt] in
private theorem smallEnv_swapFst2 (qTy : rHT) :
    SmallEnvMap (dynOpQTbl f8T) (dynOpLen F8L) (dynOpW F8W)
      (envSwapFst2 (S := atomicSig ℓ Pt) (O := F8O)
        (a := mapTy hybBaseTy qTy) (b := hybSessStTy ℓ Pt) (r := .tbl (saltSlotStAtomTy ℓ Pt))) ∧
    ∀ {u} (v : Var [mapTy hybBaseTy qTy, hybSessStTy ℓ Pt] u),
      ExprOps f8HmacOp (envSwapFst2 (S := atomicSig ℓ Pt) (O := F8O)
        (a := mapTy hybBaseTy qTy) (b := hybSessStTy ℓ Pt) (r := .tbl (saltSlotStAtomTy ℓ Pt)) v) :=
  smallEnv_of_varOrFst _ fun _ v => by
    rcases v with _ | (_ | w')
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩
    · exact nomatch w'

private structure FsCompHom {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    (I₁ : Iface (atomicSig ℓ Pt) T₁) (I₂ : Iface (atomicSig ℓ Pt) T₂)
    (f : ∀ {Γ t}, Comp (FsExtOps ℓ Pt C encT) I₁ Γ t → Comp F8O I₂ Γ t) : Prop where
  ret : ∀ {Γ t} (e : Expr _ Γ t), f (.ret e) = .ret (lFsE e) := by exact fun _ => rfl
  bind : ∀ {Γ a b} (c₁ : Comp _ _ Γ a) (c₂ : Comp _ _ (a :: Γ) b),
    f (.bind c₁ c₂) = .bind (f c₁) (f c₂) := by exact fun _ _ => rfl
  ite : ∀ {Γ t} b (c₁ c₂ : Comp _ _ Γ t),
    f (.ite b c₁ c₂) = .ite (lFsE b) (f c₁) (f c₂) := by exact fun _ _ _ => rfl
  caseOpt : ∀ {Γ a t} (o : Expr _ Γ (.opt a)) (c₁ : Comp _ _ Γ t) c₂,
    f (.caseOpt o c₁ c₂) = .caseOpt (lFsE o) (f c₁) (f c₂) := by exact fun _ _ _ => rfl
  caseSum : ∀ {Γ a b t} (s : Expr _ Γ (.sum a b)) (c₁ : Comp _ _ (a :: Γ) t) c₂,
    f (.caseSum s c₁ c₂) = .caseSum (lFsE s) (f c₁) (f c₂) := by exact fun _ _ _ => rfl
  iter : ∀ {Γ t} n (e : Expr _ Γ t) body,
    f (.iter n e body) = .iter n (lFsE e) (f body) := by exact fun _ _ _ => rfl
  findM : ∀ {Γ a} n (l : Expr _ Γ (.list a)) p,
    f (.findM n l p) = .findM n (lFsE l) (f p) := by exact fun _ _ _ => rfl
  anyM : ∀ {Γ a} n (l : Expr _ Γ (.list a)) p,
    f (.anyM n l p) = .anyM n (lFsE l) (f p) := by exact fun _ _ _ => rfl
  mapM : ∀ {Γ a b} n (l : Expr _ Γ (.list a)) (m : Comp _ _ (a :: Γ) b),
    f (.mapM n l m) = .mapM n (lFsE l) (f m) := by exact fun _ _ _ => rfl
  consumeFirstM : ∀ {Γ a} n (l : Expr _ Γ (.list a)) p (m : Expr _ (a :: Γ) a),
    f (.consumeFirstM n l p m) = .consumeFirstM n (lFsE l) (f p) (lFsE m) := by exact fun _ _ _ _ => rfl
  foldM : ∀ {Γ a b} n (l : Expr _ Γ (.list a)) (z : Expr _ Γ b) step,
    f (.foldM n l z step) = .foldM n (lFsE l) (lFsE z) (f step) := by exact fun _ _ _ _ => rfl

private abbrev FsLiftBound {ι₁ ι₂ : Type} {T₁ : OracleSpec.{0, 0} ι₁} {T₂ : OracleSpec.{0, 0} ι₂}
    {I₁ : Iface (atomicSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    (E₁ : TEmbed T₁ (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (E₂ : TEmbed T₂ (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (stbl₂ : SampQTbl I₂ (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (qL₁ : (withOpQ I₁ E₁ (dynOpQTbl fsT) (fun _ => none)).Tag → ℕ)
    (qL₂ : (withOpQ I₂ E₂ (dynOpQTbl f8T) stbl₂).Tag → ℕ)
    {Γ t} (c : Comp (FsExtOps ℓ Pt C encT) I₁ Γ t) (fc : Comp F8O I₂ Γ t) : Prop :=
  liftCompLen I₂ E₂ (dynOpQTbl f8T) stbl₂ (dynOpLen F8L) 200 qL₂ fc ≤
    liftCompLen I₁ E₁ (dynOpQTbl fsT) (fun _ => none) (dynOpLen fsOpLenS) 200 qL₁ c ∧
  compOpW (dynOpW F8W) fc ≤ compOpW (dynOpW (fsOpWS ℓ)) c ∧
  (CompOps fsSmallHmacOpExt c → CompOps f8HmacOp fc)

private theorem liftBaseSampStep_le {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
    (I₁ : Iface (atomicSig ℓ Pt) T₁) (E₁ : TEmbed T₁ (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (qL₁ : (withOpQ { I₁ with smp := (coinI).smp } E₁ (dynOpQTbl fsT) (fun _ => none)).Tag → ℕ)
    (hq₁ : (fun g => qL₁ (.inl g)) = dynOpQL fsT fsOpQLS)
    (s : (coinI).smp.Samp) {Γ} (e : Expr (FsExtOps ℓ Pt C encT) Γ ((coinI).smp.sDom s)) :
    FsLiftBound (I₁ := { I₁ with smp := (coinI).smp }) E₁ midE f8PT qL₁ f8QL
      (Comp.sample (I := { I₁ with smp := (coinI).smp }) s e)
      (liftBaseSampExt ℓ Pt C Dh encPt encT lam s (lFsE e)) := by
  obtain ⟨h1, h2, h3⟩ := liftBaseSampExt_bounds s (lFsE e)
  refine ⟨?_, (h2.trans (exprOpW_liftFsExprExt e)).le, fun h => h3 (exprOps_liftFsExprExt e h)⟩
  dsimp only [liftCompLen]
  rw [dite_eq_right_iff.mpr fun h => Bool.noConfusion h]
  rw [hq₁, h1, qFree_liftFsExprExt, liftExprLen_liftFsExprExt]

omit [SampleableType Pt] in
private theorem liftFsPureComp_bounds {S₁ : Sig} {O₁ : Ops S₁} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec.{0, 0} ι₁} {T₂ : OracleSpec.{0, 0} ι₂}
    {I₀ : Iface S₁ T₁} {I₁ : Iface (atomicSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    {E₁ : TEmbed T₁ (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ))}
    {E₂ : TEmbed T₂ (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ))}
    {stbl₂ : SampQTbl I₂ (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ))}
    {qL₁ : (withOpQ I₁ E₁ (dynOpQTbl fsT) (fun _ => none)).Tag → ℕ}
    {qL₂ : (withOpQ I₂ E₂ (dynOpQTbl f8T) stbl₂).Tag → ℕ}
    (hq₁ : (fun g => qL₁ (.inl g)) = dynOpQL fsT fsOpQLS)
    (hq₂ : (fun g => qL₂ (.inl g)) = dynOpQL f8T (f8OpQL (W := FsG Pt ℓ)))
    (f : ∀ {Γ t}, Comp (FsExtOps ℓ Pt C encT) I₁ Γ t → Comp F8O I₂ Γ t) (hHom : FsCompHom I₁ I₂ f)
    (hS : ∀ {Γ} (s : I₁.smp.Samp) (e : Expr _ Γ (I₁.smp.sDom s)),
      FsLiftBound E₁ E₂ stbl₂ qL₁ qL₂ (.sample s e) (f (.sample s e)))
    (hQ : ∀ {Γ} (g : I₁.Tag) (e : Expr _ Γ (I₁.dom g)),
      FsLiftBound E₁ E₂ stbl₂ qL₁ qL₂ (.query g e) (f (.query g e)))
    (M : PureMacroBundle O₁ (FsExtOps ℓ Pt C encT) I₀ I₁)
    (qOp : O₁.Op → Bool) (tOpL mOpL opW₁ : O₁.Op → ℕ) (sL sW : I₀.smp.Samp → ℕ) (qL qW : I₀.Tag → ℕ)
    (hOp : ∀ o, FsExprCap peF (qOp o) (tOpL o) (mOpL o) (opW₁ o) (M.opMacro o))
    (hSmp : ∀ s, FsSampCap peF I₁ E₁ qL₁ (sL s) (sW s) (M.sampMacro s))
    (hQry : ∀ g, liftCompLen I₁ E₁ (dynOpQTbl fsT) (fun _ => none) (dynOpLen fsOpLenS) 200 qL₁ (M.queryMacro g) ≤ qL g ∧
      compOpW (dynOpW (fsOpWS ℓ)) (M.queryMacro g) ≤ qW g ∧ CompOps fsSmallHmacOpExt (M.queryMacro g))
    {Γ t} {bL bW : ℕ} (c : Comp O₁ I₀ Γ t)
    (hL : qfCompLen qOp tOpL mOpL sL qL c ≤ bL) (hW : compOpW opW₁ c + compSQWeight sW qW c ≤ bW) :
    liftCompLen I₂ E₂ (dynOpQTbl f8T) stbl₂ (dynOpLen F8L) 200 qL₂ (f (compilePureComp M c)) ≤ bL ∧
    compOpW (dynOpW F8W) (f (compilePureComp M c)) ≤ bW ∧ CompOps f8HmacOp (f (compilePureComp M c)) := by
  have hLift : ∀ {Γ' t'} (d : Comp (FsExtOps ℓ Pt C encT) I₁ Γ' t'), FsLiftBound E₁ E₂ stbl₂ qL₁ qL₂ d (f d) := by
    have hE := fun {Γ' t'} (e : Expr (FsExtOps ℓ Pt C encT) Γ' t') =>
      exprOps_liftFsExprExt (Dh := Dh) (encPt := encPt) (lam := lam) e
    intro _ _ d
    induction d with
    | sample s e => exact hS s e
    | query g e => exact hQ g e
    | ret e =>
      rw [hHom.ret]
      exact ⟨by
          dsimp only [liftCompLen]
          rw [hq₂, hq₁, liftExprLen_liftFsExprExt],
        (exprOpW_liftFsExprExt e).le, hE e⟩
    | bind _ _ i1 i2 =>
      rw [hHom.bind]
      exact ⟨Nat.add_le_add_right (Nat.add_le_add i1.1 i2.1) 6, Nat.add_le_add i1.2.1 i2.2.1,
        fun ⟨h1, h2⟩ => ⟨i1.2.2 h1, i2.2.2 h2⟩⟩
    | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      first
      | rw [hHom.ite]
      | rw [hHom.caseOpt]
      | rw [hHom.caseSum]
      exact ⟨by
          dsimp only [liftCompLen]
          rw [hq₂, hq₁]
          simp only [qFree_liftFsExprExt, liftExprLen_liftFsExprExt]
          gcongr
          all_goals
            first
            | exact i1.1
            | exact i2.1,
        by
          simp only [compOpW, exprOpW_liftFsExprExt]
          exact Nat.add_le_add (Nat.add_le_add_left i1.2.1 _) i2.2.1,
        fun ⟨he, h1, h2⟩ => ⟨hE _ he, i1.2.2 h1, i2.2.2 h2⟩⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      first
      | rw [hHom.iter]
      | rw [hHom.findM]
      | rw [hHom.anyM]
      | rw [hHom.mapM]
      | rw [hHom.consumeFirstM]
      | rw [hHom.foldM]
      exact ⟨by
          dsimp only [liftCompLen]
          rw [hq₂, hq₁]
          simp only [qFree_liftFsExprExt, liftExprLen_liftFsExprExt]
          gcongr
          exact ih.1,
        by
          simp only [compOpW, exprOpW_liftFsExprExt]
          gcongr
          exact ih.2.1,
        fun h => by
          dsimp only [CompOps] at h ⊢
          first
          | exact ⟨hE _ h.1, ih.2.2 h.2⟩
          | exact ⟨hE _ h.1, ih.2.2 h.2.1, hE _ h.2.2⟩
          | exact ⟨hE _ h.1, hE _ h.2.1, ih.2.2 h.2.2⟩⟩
  obtain ⟨hFL, hFW, hFH⟩ := hLift (compilePureComp M c)
  exact ⟨hFL.trans ((liftCompLen_compilePureComp_le_qf M E₁ (dynOpQTbl fsT) (fun _ => none)
      (dynOpLen fsOpLenS) 200 qL₁ qOp tOpL mOpL sL qL (fun o hq => (hOp o).1 hq)
      (fun o hq => (hOp o).2.1 hq) (fun o => hq₁.symm ▸ (hOp o).2.2.1)
      (fun s => (hSmp s).1) (fun g => (hQry g).1) c).trans hL),
    hFW.trans ((compOpW_compilePureComp_le M (dynOpW (fsOpWS ℓ)) opW₁ sW qW
      (fun o => (hOp o).2.2.2.1) (fun s => (hSmp s).2.1) (fun g => (hQry g).2.1) c).trans hW),
    hFH (compOps_compilePureComp M (fun o => (hOp o).2.2.2.2) (fun s => (hSmp s).2.2) (fun g => (hQry g).2.2) c)⟩

private theorem slotOtccaImplExt_bounds (hℓ : ℓ < 10 ^ 6) (stage : Bool) (qSim : ℕ) :
    ∀ g : OTCCATag,
      RouterCap (slotOtccaLenSharp g) 105000 (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g) := by
  have hED := slotSaltEncDec_capsS (ℓ := ℓ) (Pt := Pt) C encT stage qSim
  have hStep := fun {Γ t} (c : Comp _ _ Γ t) {B : ℕ} hB hW =>
    liftFsPureComp_bounds (I₁ := slotI) (I₂ := hdrI) (E₁ := Eslot) (E₂ := midE) (stbl₂ := f8PT)
      (qL₁ := rQL50) (qL₂ := f8QL) rfl rfl (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none) {}
      (fun s e => liftBaseSampStep_le slotI Eslot rQL50 rfl s e)
      (fun g _ => by
        cases g
        all_goals
          refine ⟨?_, Nat.zero_le _, fun _ => trivial⟩
          dsimp only [liftNoQuerySlotCompExt, liftCompLen, liftExprLen, qFree, tightExprLen,
            constTagQL, Expr.renameM]
          simp only [↓reduceIte]
          omega)
      (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) swOpQ swOpT swOpM swOpWS (slotSwSampLSharp C encT)
      (slotSwSampWS C encT) (fun _ => 110) (fun _ => 0)
      (fsOpMacrosExt_bounds (C := C) (encT := encT) peF hℓ).2
      (fun s => by
        rcases s with ⟨⟩ | (_ | _ | (_ | _))
        · exact sampleIdeal_bounds peF slotI Eslot rQL50 (fun _ => rfl) (fun b => ⟨.base b, rfl, rfl, rfl⟩)
        case inr.base.false =>
          exact sampleMsgKey_bounds peF slotI Eslot rQL50 (fun _ => rfl) (fun b => ⟨.base b, rfl, rfl, rfl⟩)
        all_goals exact (baseSampExt_bounds peF slotI Eslot rQL50 _ rfl).1)
      (fun g => by
        cases g
        all_goals exact ⟨Nat.le_of_ble_eq_true rfl, le_rfl, compOps_liftStaticC (fun _ h => h) _ trivial⟩)
      (bL := B) (bW := 100000) c hB hW
  have hWrap : ∀ {Γ₀ : List (Ty (atomicSig ℓ Pt))} {a b r : Ty (atomicSig ℓ Pt)} {B cap : ℕ}
      (step : Comp F8O hdrI Γ₀ (.prod r (saltSlotStAtomTy ℓ Pt)))
      (ren : ∀ ⦃u⦄, Var Γ₀ u → Var [saltSlotStAtomTy ℓ Pt, .prod (.prod .nat a) b, .tbl (saltSlotStAtomTy ℓ Pt)] u),
      RouterCap B 100000 step → B + 300 ≤ cap →
      RouterCap cap 105000
        (.bind (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero)))))
          (.bind (step.renameM ren)
            (.ret (.pair (.fst (.var .zero))
              (.tset (.var (.succ (.succ (.succ .zero))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))) := by
    rintro Γ₀ a b r B cap step ren ⟨hL, hW, hH⟩ hB
    exact ⟨by
        dsimp only [f8LiftL, liftCompLen] at hL ⊢
        rw [liftCompLen_renameM]
        simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
        omega,
      by
        dsimp only [f8OpWExt, compOpW, exprOpW] at hW ⊢
        rw [compOpW_renameM]
        omega,
      by
        dsimp only [f8HmacExt, CompOps, ExprOps] at hH ⊢
        simp only [compOps_renameM, hH, and_self]⟩
  intro g
  cases g with
  | enc => exact hWrap _ _ (hStep _ hED.1.1 hED.1.2) (by decide)
  | dec => exact hWrap _ _ (hStep _ hED.2.1 hED.2.2) (by decide)

omit [Zero Pt] [SampleableType Pt] in
private theorem routerQueryMacroExt_common_steps :
    IdealSpec rAe rG rCP rIdealP ∧
    EncSpec rAe rG rCP (some (fun x => rIdealP (.fst x))) ∧
    DecSpec rAe rG rCP (some (fun _ => Comp.ret (I := rIpU) .none)) ∧
    IdealSpec rAe rG rCM rIdealM ∧
    EncSpec rAe rG rCM (some rEncM) ∧
    DecSpec rAe rG rCM (some rDecM) := by
  have hFstQf : ∀ {Δ a b} (x : Expr rHO Δ (.prod a b)),
      qfExprLen hybOpQ hybOpT hybOpM (.fst x) ≤ qfExprLen hybOpQ hybOpT hybOpM x + 21 := fun x => by
    change (if exprQFree hybOpQ x = true then tightExprLen hybOpT x + 9
      else qfExprLen hybOpQ hybOpT hybOpM x + 21) ≤ _
    split_ifs with hq
    · rw [qfExprLen_eq_tight_of_qFree hybOpQ hybOpT hybOpM x hq]
      omega
    · omega
  refine ⟨fun e => ⟨(Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (by decide : 4200 + 6 ≤ 4250) _),
      le_rfl, le_rfl, (by decide : 1 + 1 ≤ 11), le_rfl, Nat.le_add_right _ _⟩,
    fun _ h _ e => Option.some.inj h ▸ ⟨by
        have := hFstQf e
        change qfExprLen _ _ _ (.fst e) + 4200 + 6 ≤ _
        omega,
      Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) _, Nat.zero_le _,
      Nat.le_of_ble_eq_true rfl, le_rfl, (Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_add_right _ _)⟩,
    fun _ h _ _ => Option.some.inj h ▸ ⟨Nat.le_add_left _ _, Nat.zero_le _, Nat.zero_le _,
      Nat.le_of_ble_eq_true rfl, le_rfl, Nat.zero_le _⟩,
    fun e => ⟨(Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (by decide : 4200 + 6 ≤ 4250) _),
      le_rfl, le_rfl, le_rfl, le_rfl, Nat.le_add_right _ _⟩,
    fun _ h Δ e => Option.some.inj h ▸ by
      let eW : Expr rHO (.opt (Ty.base (S := rFSig) .ct) :: Δ) _ := exprWk1 e
      have hFst := (hFstQf eW).trans
        (Nat.add_le_add_right (qfExprLen_renameM hybOpQ hybOpT hybOpM (fun ⦃_⦄ v => v.succ) e).le 21)
      refine ⟨by
          change qfExprLen _ _ _ e + 110 + 6 + (6 + (qfExprLen _ _ _ (.fst eW) + 4200 + 6) + 6 + 21) + 6 ≤ _
          omega,
        by
          change exprOpW hybOpWS e + (0 + exprOpW hybOpWS eW + 0) + (0 + (34000 + 0)) ≤ _
          dsimp only [eW, exprWk1]
          rw [exprOpW_renameM hybOpWS (fun ⦃_⦄ v => v.succ) e]
          omega,
        Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, le_rfl, by
          change exprVarCount e + (1 + exprVarCount eW + 1) +
            (exprOpW hybOpVarS e + (0 + exprOpW hybOpVarS eW + 0)) ≤ _
          dsimp only [eW, exprWk1]
          rw [exprVarCount_renameM (fun ⦃_⦄ v => v.succ) e, exprOpW_renameM hybOpVarS (fun ⦃_⦄ v => v.succ) e]
          omega⟩,
    fun _ h _ e => Option.some.inj h ▸ ⟨Nat.add_le_add_left (by decide : 110 + 6 ≤ 150) _,
      Nat.le_of_eq (Nat.add_zero _), le_rfl, Nat.le_of_ble_eq_true rfl, le_rfl, Nat.le_add_right _ _⟩⟩

private theorem router_wrapL {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S' T'} {a b t : Ty S'} (qOp : O'.Op → Bool) (tOpL mOpL : O'.Op → ℕ)
    (sL : I'.smp.Samp → ℕ) (qL : I'.Tag → ℕ) (c : Comp O' I' [.prod a b, a, b] t) :
    qfCompLen qOp tOpL mOpL sL qL (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) ≤
      qfCompLen qOp tOpL mOpL sL qL c + 50 := by
  dsimp only [qfCompLen]
  simp only [qfExprLen, exprQFree, tightExprLen, Bool.and_true, ↓reduceIte]
  omega

omit [Zero Pt] [SampleableType Pt] in
private theorem router_multiSmp_bounds :
    ∀ s,
      let sm := (multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s
      FsSampCap peF slotI Eslot rQL100 ((rCM).sL s) ((rCM).sW s) sm ∧
      astCompM (qWeightSpec slotI slotOtccaLenSharp) sm = 0 ∧
      1 + 1 + astCompM (smallCtrlSpec _ _ slotI) sm ≤ 1 + (rCM).sSC s ∧
      astCompM (loopCtrlSpec _ _ slotI) sm = rSLM s ∧
      astCompM (varCountSpec _ _ slotI) sm ≤ 2 * (rCM).sSC s := fun s => by
  dsimp only
  rw [← compQWeight_eq_ast, ← compSmallCtrlNodes_eq_ast, ← compLoopCtrlNodes_eq_ast, ← compVarCount_eq_ast]
  rcases s with u | (_ | _ | (_ | _))
  · cases u
    refine ⟨sampleIdeal_bounds (C := C) (encT := encT) peF slotI Eslot rQL100 (fun _ => rfl)
        (fun b => ⟨.base b, rfl, rfl, rfl⟩),
      rfl, ?_, rfl, ?_⟩
    · dsimp only [multiMacroBundleExt, multiMacroBundle, rCostM]
      erw [compSmallCtrlNodes_liftStaticC]
      dsimp only [sampleIdealComp, sampleU64Comp, compSmallCtrlNodes]
      omega
    · dsimp only [multiMacroBundleExt, multiMacroBundle, rCostM]
      erw [compVarCount_liftStaticC]
      dsimp only [sampleIdealComp, sampleU64Comp, saltOfSlotAdExpr, lHeaderExpr, pkLitExpr,
        signalEncodeSerOnlyExpr, idKeyLitExpr, exprWkTop1, opPure, opSym, opPtEncPk]
      simp only [compVarCount, exprVarCount]
      erw [exprVarCount_renameM]
      dsimp only [exprVarCount]
      omega
  all_goals
    exact ⟨(baseSampExt_bounds (C := C) (encT := encT) peF slotI Eslot rQL100 _ rfl).1,
      rfl, Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl⟩

omit [Zero Pt] [SampleableType Pt] in
private theorem router_multiQry_bounds :
    ∀ g,
      let qm := (multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g
      liftCompLen slotI Eslot (dynOpQTbl fsT) (fun _ => none) (dynOpLen fsOpLenS) 200 rQL100 qm ≤ 110 ∧
      compOpW (dynOpW (fsOpWS ℓ)) qm = 0 ∧
      CompOps fsSmallHmacOpExt qm ∧
      astCompM (qWeightSpec slotI slotOtccaLenSharp) qm = (rCM).qQ g ∧
      1 + 1 + astCompM (smallCtrlSpec _ _ slotI) qm ≤ 1 + 2 ∧
      astCompM (loopCtrlSpec _ _ slotI) qm = 0 ∧
      astCompM (varCountSpec _ _ slotI) qm ≤ 4 := fun g => by
  dsimp only
  rw [← compQWeight_eq_ast, ← compSmallCtrlNodes_eq_ast, ← compLoopCtrlNodes_eq_ast, ← compVarCount_eq_ast]
  cases g
  all_goals exact ⟨Nat.le_of_ble_eq_true rfl, rfl, trivial, rfl, Nat.le_of_ble_eq_true rfl, rfl,
    Nat.le_of_ble_eq_true rfl⟩

private theorem router_real_bounds (hℓ : ℓ < 10 ^ 6) {Γ t} {L0 W0 : ℕ} (src : Comp rHO rIpU Γ t)
    (hL0 : qfCompLen hybOpQ hybOpT hybOpM (rCP).sL (fun _ => 0) src ≤ L0)
    (hW0 : compOpW hybOpWS src + compSQWeight (rCP).sW (fun _ => 0) src ≤ W0) :
    RouterCap L0 W0 (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
      (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) :=
  liftFsPureComp_bounds (I₁ := coinI) (I₂ := hdrI)
    (E₁ := coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ)) (E₂ := midE) (stbl₂ := f8PT)
    (qL₁ := rQLCoin) (qL₂ := f8QL) rfl rfl (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam) {}
    (fun s e => liftBaseSampStep_le coinI (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ)) rQLCoin rfl s e)
    (fun g _ => nomatch g) (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
    hybOpQ hybOpT hybOpM hybOpWS (rCP).sL (rCP).sW (fun _ => 0) (fun _ => 0)
    (fun o => (fsOpMacrosExt_bounds (C := C) (encT := encT) peF hℓ).1 o |>.1)
    (fun s => by
      rcases s with (e | ⟨⟩) | (_ | _ | (_ | _))
      · exact nomatch e
      · exact sampleIdeal_bounds peF coinI _ rQLCoin (fun _ => rfl) (fun b => ⟨.base b, rfl, rfl, rfl⟩)
      all_goals exact (baseSampExt_bounds peF coinI _ rQLCoin _ rfl).1)
    (fun g => nomatch g) src hL0 hW0

private theorem router_wrap_real_bounds (hℓ : ℓ < 10 ^ 6) {qTy rTy : rHT} {L0 W0 : ℕ}
    (body : Comp rHO rIpU [.prod qTy stTy, qTy, stTy] (.prod rTy stTy))
    (hL0 : qfCompLen hybOpQ hybOpT hybOpM (rCP).sL (fun _ => 0) body ≤ L0)
    (hW0 : compOpW hybOpWS body + compSQWeight (rCP).sW (fun _ => 0) body ≤ W0) :
    RouterCap (L0 + 50) W0 (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
      (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))) :=
  router_real_bounds (Dh := Dh) (encPt := encPt) (lam := lam) hℓ _
    ((router_wrapL _ _ _ _ _ body).trans (Nat.add_le_add_right hL0 50))
    (by simpa only [compOpW, exprOpW, compSQWeight, Nat.zero_add] using hW0)

private theorem router_wrap_slot_bounds (hℓ : ℓ < 10 ^ 6) (stage : Bool) (qSim : ℕ)
    {qTy rTy : rHT} {L0 W0 Q0 QL0 SC0 LC0 SQ0 V0 : ℕ}
    (body : Comp rHO rImU [.prod qTy stTy, qTy, stTy] (.prod rTy stTy))
    (hB : HybCap rAe rG rCM L0 W0 QL0 SC0 LC0 V0 body)
    (hQ1Cap : QL0 < 12000 * (Q0 + 1)) (hSQ : compSQWeight rSLM (fun _ => 0) body ≤ SQ0) :
    RouterCap ((L0 + 50) + QL0 + 9 * ((V0 + 2) + 2 * SC0) + 105 * (SC0 + 2) + 915 * (LC0 + SQ0) + 300)
      (W0 + 105000 * Q0)
      (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim
        (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT)
          (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))) := by
  obtain ⟨hl, hw, hq, hsc, hlc, hv⟩ := hB
  let src := Comp.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body
  let M := multiMacroBundleExt (Pt := Pt) ℓ C encT
  let cMid := liftFsSlotCompExt ℓ Pt C Dh encPt encT lam (compilePureComp M src)
  let qMidF8 := constTagQL slotI Eslot (dynOpQTbl f8T) (dynOpQL f8T (f8OpQL (W := FsG Pt ℓ))) 100
  let sImpl := slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim
  let mS : ∀ (s : (slotI).smp.Samp) {Δ}, Expr F8O Δ .unit → Comp F8O hdrI Δ _ :=
    fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e
  have hHyb := (fsOpMacrosExt_bounds (C := C) (encT := encT) peF hℓ).1
  have hSmp := router_multiSmp_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hQry := router_multiQry_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hSlot := slotOtccaImplExt_bounds (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hℓ stage qSim
  have hLeaf : ∀ {Γ t} (e : Expr (FsExtOps ℓ Pt C encT) Γ t) (k : ℕ),
      liftExprLen (dynOpQTbl f8T) (dynOpLen F8L) (dynOpQL f8T (f8OpQL (W := FsG Pt ℓ))) (lFsE e) + k +
        (if qFree (dynOpQTbl f8T) (lFsE e) = true then 0 else 12) ≤
      liftExprLen (dynOpQTbl fsT) (dynOpLen fsOpLenS) (dynOpQL fsT fsOpQLS) e + k +
        (if qFree (dynOpQTbl fsT) e = true then 0 else 12) := fun e _ => by
    rw [qFree_liftFsExprExt, liftExprLen_liftFsExprExt]
  obtain ⟨hMidL, hMidW, hMidH⟩ := liftFsPureComp_bounds (I₁ := slotI) (I₂ := slotI) (E₁ := Eslot) (E₂ := Eslot)
    (stbl₂ := fun _ => none) (qL₁ := rQL100) (qL₂ := qMidF8) rfl rfl
    (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam) {}
    (fun _ e => ⟨hLeaf e 200, (exprOpW_liftFsExprExt e).le, exprOps_liftFsExprExt e⟩)
    (fun _ e => ⟨hLeaf e 100, (exprOpW_liftFsExprExt e).le, exprOps_liftFsExprExt e⟩)
    M hybOpQ hybOpT hybOpM hybOpWS (rCM).sL (rCM).sW (fun _ => 110) (fun _ => 0)
    (fun o => (hHyb o).1) (fun s => (hSmp s).1) (fun g => ⟨(hQry g).1, (hQry g).2.1.le, (hQry g).2.2.1⟩) src
    ((router_wrapL _ _ _ _ _ body).trans (Nat.add_le_add_right hl 50))
    (by
      change (0 + compOpW hybOpWS body) + (0 + compSQWeight (rCM).sW (rCM).qW body) ≤ W0
      omega)
  let liftSp := fun (sp : AstCostSpec (atomicSig ℓ Pt) F8O slotI) =>
    mapStructSpec slotI sp (fun o => sp.cOp (fsToF8ExtOp o)) sp.cSample sp.cQuery
  have hMidAst := fun (sp : AstCostSpec (atomicSig ℓ Pt) F8O slotI)
      {fOp : (rHO).Op → ℕ} {fS : (rImU).smp.Samp → ℕ} {fQ : (rImU).Tag → ℕ}
      (hOp : ∀ o, sp.cLetE + astExprM (liftSp sp) (M.opMacro o) ≤ fOp o)
      (hS : ∀ s, sp.cBind + sp.cRet + astCompM (liftSp sp) (M.sampMacro s) ≤ fS s)
      (hQ : ∀ g, sp.cBind + sp.cRet + astCompM (liftSp sp) (M.queryMacro g) ≤ fQ g) =>
    (astCompM_liftFsSlotCompExt sp _).trans_le (astCompM_compilePureComp_le M _ hOp hS hQ src)
  have hMidQ : compQWeight slotOtccaLenSharp cMid ≤ QL0 := by
    have hLe := hMidAst (qWeightSpec slotI slotOtccaLenSharp) (fOp := fun _ => 0) (fS := fun _ => 0) (fQ := (rCM).qQ)
      (fun o => (Nat.zero_add _).le.trans (astExprM_qWeightSpec_zero (I := slotI) slotOtccaLenSharp _))
      (fun s => (Nat.zero_add _).le.trans (hSmp s).2.1.le) (fun g => (Nat.zero_add _).le.trans (hQry g).2.2.2.1.le)
    change astCompM (qWeightSpec slotI slotOtccaLenSharp) cMid ≤
      astCompM (qWeightSpec (O := rHO) rImU (rCM).qQ) src at hLe
    rw [← compQWeight_eq_ast, ← compQWeight_eq_ast] at hLe
    exact hLe.trans (by simpa only [src, compQWeight, Nat.zero_add] using hq)
  have hMidSC : compSmallCtrlNodes cMid ≤ SC0 + 2 := by
    have hLe := hMidAst (smallCtrlSpec _ F8O slotI) (fOp := fun _ => 0) (fS := fun s => 1 + (rCM).sSC s)
      (fQ := fun _ => 1 + 2) (fun o => (Nat.zero_add _).le.trans (astExprM_smallCtrlSpec_zero (I := slotI) _))
      (fun s => (hSmp s).2.2.1) (fun g => (hQry g).2.2.2.2.1)
    change astCompM (smallCtrlSpec _ F8O slotI) cMid ≤
      astCompM (addSpec (smallCtrlSpec _ rHO rImU) (sqWeightSpec (O := rHO) rImU (rCM).sSC (rCM).qSC)) src at hLe
    rw [← astCompM_addSpec, ← compSmallCtrlNodes_eq_ast, ← compSmallCtrlNodes_eq_ast, ← compSQWeight_eq_ast] at hLe
    dsimp only [cMid, src, compSmallCtrlNodes, compSQWeight] at hLe ⊢
    omega
  have hMidLC : compLoopCtrlNodes cMid ≤ LC0 + SQ0 := by
    have hLe := hMidAst (loopCtrlSpec _ F8O slotI) (fOp := fun _ => 0) (fS := fun s => 0 + rSLM s)
      (fQ := fun _ => 0 + 0) (fun o => (Nat.zero_add _).le.trans (astExprM_loopCtrlSpec_zero (I := slotI) _))
      (fun s => (Nat.zero_add _).le.trans ((hSmp s).2.2.2.1.trans (Nat.zero_add _).symm).le)
      (fun g => (Nat.zero_add _).le.trans (hQry g).2.2.2.2.2.1.le)
    change astCompM (loopCtrlSpec _ F8O slotI) cMid ≤
      astCompM (addSpec (loopCtrlSpec _ rHO rImU) (sqWeightSpec (O := rHO) rImU rSLM (fun _ => 0))) src at hLe
    rw [← astCompM_addSpec, ← compLoopCtrlNodes_eq_ast, ← compLoopCtrlNodes_eq_ast, ← compSQWeight_eq_ast] at hLe
    dsimp only [cMid, src, compLoopCtrlNodes, compSQWeight] at hLe ⊢
    omega
  have hMidV : compVarCount cMid ≤ (V0 + 2) + 2 * SC0 := by
    have hLe := hMidAst (varCountSpec _ F8O slotI) (fOp := fun o => 0 + hybOpVarS o + 0)
      (fS := fun s => 0 + 0 + 2 * (rCM).sSC s) (fQ := fun _ => 0 + 0 + 2 * 2)
      (fun o => Nat.add_le_add_right (Nat.add_le_add_left ((exprVarCount_eq_ast slotI _).symm ▸ (hHyb o).2) 0) 0)
      (fun s => Nat.add_le_add_left (hSmp s).2.2.2.2 (0 + 0))
      (fun g => Nat.add_le_add_left (hQry g).2.2.2.2.2.2 (0 + 0))
    change astCompM (varCountSpec _ F8O slotI) cMid ≤ astCompM (addSpec (addSpec (varCountSpec _ rHO rImU)
      (opWSpec (O := rHO) rImU hybOpVarS))
      (sqWeightSpec (O := rHO) rImU (fun s => 2 * (rCM).sSC s) (fun _ => 2 * 2))) src at hLe
    rw [← astCompM_addSpec, ← astCompM_addSpec, ← compVarCount_eq_ast, ← compVarCount_eq_ast,
      ← compOpW_eq_ast (O := rHO) (I := rImU) hybOpVarS, ← compSQWeight_eq_ast] at hLe
    have := compSQWeight_scale_mono (s₁ := fun s => 2 * (rCM).sSC s) (s₂ := (rCM).sSC)
      (q₁ := fun _ => 2 * 2) (q₂ := (rCM).qSC) 2 (fun _ => le_rfl) (fun _ => le_rfl) body
    dsimp only [cMid, src, compVarCount, exprVarCount, compOpW, exprOpW, compSQWeight] at hLe ⊢
    omega
  change RouterCap _ _ (.bind (substQueryComp (I₁ := slotI) (I₂ := hdrI) mS sImpl
      (envSwapFst2 (S := atomicSig ℓ Pt) (O := F8O) (a := mapTy hybBaseTy qTy) (b := hybSessStTy ℓ Pt)
        (r := .tbl (saltSlotStAtomTy ℓ Pt))) (.snd (.var (.succ .zero))) cMid)
      (.ret (.pair (.fst (.fst (.var .zero))) (.pair (.snd (.fst (.var .zero))) (.snd (.var .zero))))))
  refine ⟨?_, ?_,
    ⟨compOps_substQueryComp (I₁ := slotI) (I₂ := fsaeadHeaderIface ℓ Pt) (mapSamp := mS)
      (fun s _ e he => (liftBaseSampExt_bounds s e).2.2 he) (fun g => (hSlot g).2.2)
      (.snd (.var (.succ .zero))) (fun _ v => (smallEnv_swapFst2 qTy).2 v) trivial cMid hMidH,
      ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
  · have hSubL := liftCompLen_substQueryComp_sharp
        (I₁ := slotI) (I₂ := hdrI) Eslot midE (dynOpQTbl f8T) (fun _ => none) f8PT (fun _ => rfl)
        (dynOpLen F8L) (dynOpW F8W) 200 qMidF8 f8QL (fun _ => rfl) mS
        (fun s _ e => (liftBaseSampExt_bounds s e).1.le) sImpl slotOtccaLenSharp (fun g => (hSlot g).1)
        15 le_rfl (smallEnv_swapFst2 qTy).1 (rExpr := .snd (.var (.succ .zero))) (Nat.le_of_ble_eq_true rfl) cMid
    have hSubL' : f8LiftL (substQueryComp (I₁ := slotI) (I₂ := hdrI) mS sImpl
          (envSwapFst2 (S := atomicSig ℓ Pt) (O := F8O) (a := mapTy hybBaseTy qTy) (b := hybSessStTy ℓ Pt)
            (r := .tbl (saltSlotStAtomTy ℓ Pt))) (.snd (.var (.succ .zero))) cMid) ≤
        (L0 + 50) + QL0 + 9 * ((V0 + 2) + 2 * SC0) + 105 * (SC0 + 2) + 915 * (LC0 + SQ0) :=
      hSubL.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hMidL hMidQ)
        (Nat.mul_le_mul_left 9 hMidV)) (Nat.mul_le_mul_left 105 hMidSC)) (Nat.mul_le_mul_left 915 hMidLC))
    dsimp only [f8LiftL, liftCompLen] at hSubL' ⊢
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
    exact (Nat.add_le_add_right (Nat.add_le_add_right hSubL' _) 6).trans (by omega)
  · have hDiv := compQWeight_lin_mono (q₁ := fun _ => 1) (q₂ := slotOtccaLenSharp) 12000 1
      (fun g => by
        cases g
        all_goals decide) cMid
    have hScl := compQWeight_lin_mono (q₁ := fun g => compOpW (dynOpW F8W) (sImpl g))
      (q₂ := fun _ => 1) 1 105000 (fun g => by simpa only [Nat.one_mul, Nat.mul_one] using (hSlot g).2.1) cMid
    have hQLe : compQWeight (fun g => compOpW (dynOpW F8W) (sImpl g)) cMid ≤ 105000 * Q0 :=
      (Nat.one_mul _).symm.le.trans (hScl.trans (Nat.mul_le_mul_left 105000 (by omega)))
    have hSubW := compOpW_substQueryComp_le (I₁ := slotI) (I₂ := hdrI) (dynOpQTbl f8T) (dynOpLen F8L)
      (dynOpW F8W) mS (fun s _ e => (liftBaseSampExt_bounds s e).2.1.le)
      sImpl 0 (smallEnv_swapFst2 qTy).1 (rExpr := .snd (.var (.succ .zero))) le_rfl cMid
    dsimp only [f8OpWExt, compOpW, exprOpW]
    rw [Nat.add_zero]
    exact hSubW.trans ((Nat.add_le_add (Nat.add_le_add hMidW hQLe) (Nat.mul_zero _).le).trans (Nat.add_zero _).le)

private theorem router_init_bounds :
    RouterCap 700 0 (initRealSessCompExt ℓ Pt C Dh encPt encT lam) ∧
    RouterCap 700 0 (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) := by
  constructor
  all_goals
    refine ⟨by
        dsimp only [f8LiftL, initRealSessCompExt, initSlotSessCompExt, initHybSessStExprExt,
          emptySaltSlotAtomExpr, liftStaticE, initHSE, compilePureExpr, liftFsExprExt, liftCompLen,
          ptStbl, Option.isSome]
        simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
        omega,
      le_rfl, by
        dsimp only [f8HmacExt, initRealSessCompExt, initSlotSessCompExt, initHybSessStExprExt,
          emptySaltSlotAtomExpr, liftStaticE, initHSE, compilePureExpr, liftFsExprExt, CompOps, ExprOps]
        repeat' constructor⟩

omit [SampleableType Pt] in
private theorem router_pub_bounds {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} :
    let e := liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (lPubOfExpr ℓ Pt C encT (Γ := .prod a (.prod b wireSaltCtT) :: Γ) (.snd (.snd (.var .zero)))))
    liftExprLen (dynOpQTbl f8T) (dynOpLen F8L) (dynOpQL f8T (f8OpQL (W := FsG Pt ℓ))) e ≤ 1450 ∧
    exprOpW (dynOpW F8W) e ≤ 7200 ∧ ExprOps f8HmacOp e :=
  ⟨by
      rw [liftStatic_liftFs_eq, liftExprLen_liftFsExprExt, liftExprLen_of_qFree _ _ _ _ rfl,
        tightExprLen_liftStaticE]
      dsimp only [lPubOfExpr, opPure, tightExprLen, fsOpLenS, pureOpLenTight, isCompMFTbl0Op]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega,
    by
      rw [liftStatic_liftFs_eq, exprOpW_liftFsExprExt, exprOpW_liftStaticE]
      dsimp only [lPubOfExpr, opPure, exprOpW, fsOpWS, pureOpWTight]
      omega,
    by
      rw [liftStatic_liftFs_eq]
      exact exprOps_liftFsExprExt _ (exprOps_liftStaticE (fun _ h => h) _ (by
        dsimp only [lPubOfExpr, opPure, ExprOps]
        repeat' constructor))⟩

omit [SampleableType Pt] in
private theorem router_map_bounds {Γ : List (Ty (atomicSig ℓ Pt))}
    (v1 : Var Γ (.opt (fsRrT PlainT))) (v2 : Var Γ lpubT) :
    let e := liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (.var v1) (.var v2))
    tightExprLen (dynOpLen F8L) e ≤ 400 ∧ qFree (dynOpQTbl f8T) e = true ∧
    exprOpW (dynOpW F8W) e = 0 ∧ ExprOps f8HmacOp e :=
  ⟨by
      rw [tightExprLen_liftStaticE F8L]
      simp only [mapRrWithPubExpr, exprWk1, tightExprLen, tightExprLen_renameM]
      omega,
    by
      rw [qFree_liftStaticE_f8]
      simp only [mapRrWithPubExpr, exprWk1, qFree, qFree_renameM, Bool.and_self],
    (exprOpW_eq_ast coinI _ _).trans (astExprM_liftStaticE _ _),
    exprOps_liftStaticE (fun _ h => h) _ (by
      dsimp only [mapRrWithPubExpr, exprWk1, ExprOps]
      repeat' constructor)⟩

private theorem router_dispatch_bounds (stage : Bool) (j : ℕ) (g : FSHdrTag)
    (rStep : F8HdrComp [(hdrI).dom (toFsTag g), .prod .bool (.opt (hybSessStTy ℓ Pt))]
      (.prod ((hdrI).cod (toFsTag g)) (.prod .bool (.opt (hybSessStTy ℓ Pt)))))
    (sStep : F8HdrComp [(hdrI).dom (toFsTag g), .prod .bool (.opt (slotSessStTy ℓ Pt))]
      (.prod ((hdrI).cod (toFsTag g)) (.prod .bool (.opt (slotSessStTy ℓ Pt)))))
    {renR renS} {lR lS wR wS lCap wCap : ℕ}
    (hR : RouterCap lR wR rStep) (hS : RouterCap lS wS sStep)
    (hLCap : lR + lS + 1731 ≤ lCap) (hWCap : wR + wS ≤ wCap) :
    let runRealBranch : F8HdrComp [.prod .nat ((hdrI).dom (toFsTag g)), routerStTy ℓ Pt]
        (.prod ((hdrI).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
      .bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.var .zero))))
        (.bind (.ret (.snd (.var (.succ .zero)))) (.bind (rStep.renameM renR)
          (.ret (.pair (.fst (.var .zero)) (.pair (.tset (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
            (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)))
            (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))
    let runSlotBranch : F8HdrComp [.prod .nat ((hdrI).dom (toFsTag g)), routerStTy ℓ Pt]
        (.prod ((hdrI).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
      .bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.var .zero))))
        (.bind (.ret (.snd (.var (.succ .zero)))) (.bind (sStep.renameM renS)
          (.ret (.pair (.fst (.var .zero)) (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
            (.tset (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
              (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero))))))))
    RouterCap lCap wCap
      (.ite (.eqN (.fst (.var .zero)) (.nat j))
        (.bind (Comp.query (O := F8O) (I := hdrI) (toFsTag g) (.snd (.var .zero)))
          (.ret (.pair (.var .zero) (.var (.succ (.succ .zero))))))
        (.ite (.lt (.fst (.var .zero)) (.nat j))
          (if stage then runRealBranch else runSlotBranch)
          (if stage then runSlotBranch else runRealBranch))) := by
  intro runRealBranch runSlotBranch
  obtain ⟨hRL, hRW, hRH⟩ := hR
  obtain ⟨hSL, hSW, hSH⟩ := hS
  have hQChal : f8QL (.inr (.inr (toFsTag g))) = 1100 := rfl
  cases stage
  all_goals
    refine ⟨by
        dsimp only [f8LiftL, runRealBranch, runSlotBranch] at hRL hSL ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
          hQChal, liftExprLen, qFree, tightExprLen, Bool.and_true]
        clear * - hRL hSL hLCap
        omega,
      by
        dsimp only [f8OpWExt, runRealBranch, runSlotBranch] at hRW hSW ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]
        clear * - hRW hSW hWCap
        omega,
      by
        dsimp only [f8HmacExt, runRealBranch, runSlotBranch] at hRH hSH ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps, compOps_renameM, hRH, hSH, and_self]⟩

private theorem runLazyPubSessExt_bounds {sTy : Ty (atomicSig ℓ Pt)}
    (mkInit : F8HdrComp [] sTy)
    (trS : F8HdrComp [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy))
    (chS : F8HdrComp [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy))
    (csS : F8HdrComp [.unit, sTy] (.prod (.opt fsSendStT) sTy))
    (crS : F8HdrComp [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy))
    (dlS ijS : F8HdrComp [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy))
    {lI : ℕ} (hI : RouterCap lI 0 mkInit) :
    let run := runLazyPubSessExt ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS
    ((∀ {lT wT}, RouterCap lT wT trS → RouterCap (lI + lT + 270) wT (run .tr)) ∧
      (∀ {lT wT}, RouterCap lT wT chS → RouterCap (lI + lT + 340) wT (run .ch)) ∧
      (∀ {lT wT}, RouterCap lT wT csS → RouterCap (lI + lT + 270) wT (run .cs)) ∧
      (∀ {lT wT}, RouterCap lT wT crS → RouterCap (lI + lT + 340) wT (run .cr))) ∧
    ((∀ {lT wT}, RouterCap lT wT dlS → RouterCap (lI + lT + 2250) (wT + 7200) (run .dl)) ∧
      (∀ {lT wT}, RouterCap lT wT ijS → RouterCap (lI + lT + 2250) (wT + 7200) (run .ij))) := by
  obtain ⟨hIL, hIW, hIH⟩ := hI
  obtain ⟨hPL, hPW, hPH⟩ := router_pub_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) (Γ := [.prod .bool (.opt sTy)])
  obtain ⟨hML, hMQ, hMW, hMH⟩ := router_map_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam)
    (Γ := [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) sTy, .prod fig8PubAdT lctT, sTy,
      .opt sTy, lpubT, (fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
    .zero (.succ (.succ (.succ (.succ (.succ .zero)))))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    rintro _ _ ⟨hTL, hTW, hTH⟩
    refine ⟨by
        dsimp only [f8LiftL, runLazyPubSessExt, ensureSessInitExt] at hIL hTL ⊢
        simp only [liftCompLen, liftCompLen_renameM]
        rw [show (fun g => f8QL (.inl g)) = dynOpQL f8T (f8OpQL (W := FsG Pt ℓ)) from rfl]
        simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, hMQ, ↓reduceIte]
        try split_ifs
        all_goals
          clear * - hIL hTL hPL hML
          omega,
      by
        dsimp only [f8OpWExt, runLazyPubSessExt, ensureSessInitExt] at hIW hTW ⊢
        simp only [compOpW, compOpW_renameM, exprOpW, hMW]
        clear * - hIW hTW hPW
        omega,
      by
        dsimp only [f8HmacExt, runLazyPubSessExt, ensureSessInitExt] at hIH hTH ⊢
        simp only [CompOps, ExprOps, compOps_renameM, hIH, hTH, hPH, hMH, and_self]⟩

private theorem routerQueryMacroExt_bounds (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    RouterCap (routerQLenCapSharpVal g) (routerQOpWCap g)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) := by
  let N := authHopCutoff maxForwardJumps qR la
  let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0
  obtain ⟨hInitR, hInitS⟩ := router_init_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam)
  obtain ⟨hIdP, hSpecP, hDecP, hIdM, hSpecM, hDecM⟩ :=
    routerQueryMacroExt_common_steps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hUP : UnifSampOK rCP := ⟨fun _ => le_rfl, fun _ => rfl, fun _ => Nat.le_of_ble_eq_true rfl⟩
  have hUM : UnifSampOK rCM := ⟨fun _ => le_rfl, fun _ => rfl, fun _ => le_rfl⟩
  have hTrR := rHyb_trCh_caps rAe rG hUP maxForwardJumps jPosR jPosR _ hIdP _ hSpecP
  have hTrS := rHyb_trCh_caps rAe rG hUM maxForwardJumps N N _ hIdM _ hSpecM
  have hDlR := rHyb_dlIj_caps rAe rG hUP maxForwardJumps qSim jPosR jPosR la _ hDecP
  have hDlS := rHyb_dlIj_caps rAe rG hUM maxForwardJumps qSim N N la _ hDecM
  let mkRun := fun {sTy mkInit trS chS csS crS dlS ijS} (hI : RouterCap 700 0 mkInit) =>
    runLazyPubSessExt_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (sTy := sTy) mkInit trS chS csS crS dlS ijS hI
  cases g with
  | tr | ch =>
    first
    | exact router_dispatch_bounds stage j .tr _ _
        ((mkRun hInitR).1.1 (router_wrap_real_bounds hℓ _ (hTrR _).1.1 (hTrR _).1.2.1))
        ((mkRun hInitS).1.1 (router_wrap_slot_bounds hℓ stage qSim _ (hTrS _).1 (Q0 := 1) (SQ0 := 3) (by decide)
          (Nat.le_of_ble_eq_true rfl))) (by decide) (by decide)
    | exact router_dispatch_bounds stage j .ch _ _
        ((mkRun hInitR).1.2.1 (router_wrap_real_bounds hℓ _ (hTrR _).2.1 (hTrR _).2.2.1))
        ((mkRun hInitS).1.2.1 (router_wrap_slot_bounds hℓ stage qSim _ (hTrS _).2 (Q0 := 1) (SQ0 := 3) (by decide)
          (Nat.le_of_ble_eq_true rfl))) (by decide) (by decide)
  | cs =>
    have hCS := rHyb_corruptSender_caps rAe rG (I₀ := rIprg) hUP qSim la [.unit, stTy]
    obtain ⟨hRL, hRW, hRH⟩ : RouterCap 6520 20000 (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la) := by
      dsimp only [realCsStepExt]
      generalize corruptSenderBody (I₀ := rIprg) (Γ := [.unit, stTy]) rAe rG 1 1 qSim la = csb at hCS ⊢
      exact router_real_bounds hℓ _
        (by
          dsimp only [rCostP, qfCompLen, qfExprLen, exprQFree, tightExprLen] at hCS ⊢
          simp only [↓reduceIte]
          omega)
        (by
          dsimp only [rCostP, compOpW, exprOpW, compSQWeight] at hCS ⊢
          omega)
    exact router_dispatch_bounds stage j .cs _ _ ((mkRun hInitR).1.2.2.1 ⟨hRL, hRW, hRH⟩)
      ((mkRun hInitS).1.2.2.1 (⟨by
          dsimp only [f8LiftL, slotCsStepExt] at hRL ⊢
          simp only [liftCompLen, liftCompLen_renameM, liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
          omega,
        by
          dsimp only [f8OpWExt, slotCsStepExt] at hRW ⊢
          simp only [compOpW, compOpW_renameM, exprOpW]
          omega,
        by
          dsimp only [f8HmacExt, slotCsStepExt] at hRH ⊢
          simp only [CompOps, ExprOps, compOps_renameM, hRH, and_self]⟩ :
        RouterCap 6720 20000 (slotCsStepExt ℓ Pt C Dh encPt encT lam qSim la))) (by decide) (by decide)
  | cr =>
    have hCr : RouterCap 100 0 (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam)) ∧
        RouterCap 100 0 (liftStaticC (slotCrStep ℓ Pt C Dh encPt encT lam)) := by
      constructor
      all_goals
        exact ⟨Nat.le_of_ble_eq_true rfl, le_rfl, by
          dsimp only [f8HmacExt, realCrStep, slotCrStep, liftStaticC, liftStaticE, CompOps, ExprOps]
          repeat' constructor⟩
    exact router_dispatch_bounds stage j .cr _ _
      ((mkRun hInitR).1.2.2.2 hCr.1) ((mkRun hInitS).1.2.2.2 hCr.2) (by decide) (by decide)
  | dl | ij =>
    first
    | exact router_dispatch_bounds stage j .dl _ _
        ((mkRun hInitR).2.1 (router_wrap_real_bounds hℓ _ (hDlR _).1.1 (hDlR _).1.2.1))
        ((mkRun hInitS).2.1 (router_wrap_slot_bounds hℓ stage qSim _ (hDlS _).1 (Q0 := 2) (by decide)
          (le_of_eq (by dsimp only [deliverBody, receiveBody, prependNewSkippedBody, genUpToC,
            genUpToBody, genStepKcBody, decIdxBody, callC, compSQWeight, rSLCM])))) (by decide) (by decide)
    | exact router_dispatch_bounds stage j .ij _ _
        ((mkRun hInitR).2.2 (router_wrap_real_bounds hℓ _ (hDlR _).2.1 (hDlR _).2.2.1))
        ((mkRun hInitS).2.2 (router_wrap_slot_bounds hℓ stage qSim _ (hDlS _).2 (Q0 := 2) (by decide)
          (le_of_eq (by dsimp only [injectBody, receiveBody, prependNewSkippedBody, genUpToC,
            genUpToBody, genStepKcBody, decIdxBody, callC, compSQWeight, rSLCM])))) (by decide) (by decide)

local notation "sessFsL" =>
  liftCompLen hdrI midE (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) f8PT
    sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100))

local notation "DDHSt" => CryptoGames.CKA.DDH.State (BitVec 256) Pt
local notation "RSend" => RatchetSenderState (BitVec 256)
local notation "RRecv" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "MsgAd" => LibsignalMsgPublicPart × Plain ℓ
local notation "CtPair" => ℕ × LibsignalCiphertextWithSalt32
local notation "SigCKA" =>
  ckaSig (BitVec 256) DDHSt (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    RSend RRecv MsgAd CtPair

local notation "multiFsAdIface" =>
  fsaeadMultiHeaderAdIface (BitVec 256) DDHSt (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    RSend RRecv MsgAd CtPair ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

local notation "multiFsPrngCodec" =>
  prngSMCodec (BitVec 256) DDHSt (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) RSend RRecv MsgAd CtPair

local notation "multiFsPrngCodecDF" =>
  prngSMCodecDF (BitVec 256) DDHSt (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) RSend RRecv MsgAd CtPair

local notation "sessFsLSum(" RS ")" =>
  sessFsL (CostedReduction.init RS) + sessFsL (CostedReduction.handle RS) + sessFsL (CostedReduction.finish RS)

local notation "sessOpWSum(" RS ")" =>
  compOpW (sessOpWTight ℓ) (CostedReduction.init RS) +
    compOpW (sessOpWTight ℓ) (CostedReduction.handle RS) +
    compOpW (sessOpWTight ℓ) (CostedReduction.finish RS)

local notation "fig8SmallHmac(" R ")" =>
  RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) o = true) R

/-- Bundled 7-tuple of sharp source bounds on a multi-session FS-AEAD shallow reduction `R₀`. -/
structure MultiFsSrcBounds {κ : Type} {G : OracleSpec κ} {CG : GameCodec _ G}
    (B0 L W QL QW V SC LC : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      multiFsAdIface G CG .unit .unit .bool .bool) : Prop where
  qfLen :
    qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish ≤ L
  opW : compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W
  qLen :
    compQWeight routerQLenCap R₀.init + compQWeight routerQLenCap R₀.handle +
      compQWeight routerQLenCap R₀.finish ≤ QL
  qOpW :
    compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ QW
  varC :
    (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle +
        compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish +
        compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V
  smallCtrl :
    compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC
  loopCtrl :
    compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle + compLoopCtrlNodes R₀.finish ≤ LC

private theorem elimDynRed_sessFs_bounds {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction F8O hdrI G Cd rIn aIn aOut out) :
    let E := elimDynRed f8PureL R
    let RS := fig8ToSessOps K decT E
    sessFsL RS.init + sessFsL RS.handle + sessFsL RS.finish ≤
      f8LiftL R.init + f8LiftL R.handle + f8LiftL R.finish + 400 ∧
    sessOpWSum(RS) ≤ f8OpWExt R.init + f8OpWExt R.handle + f8OpWExt R.finish ∧
    (f8HmacExt R.init → f8HmacExt R.handle → f8HmacExt R.finish → fig8SmallHmac(E)) := by
  have hElL := fun {Γ t} (c : Comp F8O hdrI Γ t) =>
    (liftCompLen_elimDynComp_le f8PureL hdrI midE f8T f8PT F8L 75
      (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (fun _ => Bool.true_and _)
      (fun _ => Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : F8L (.inl (.inl .idKeySerialize)) ≤ 94) _)
      (fun _ => Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : F8L (.inl (.inl (.bytesCat 33 33))) ≤ 94) _) c).trans
      (liftCompLen_mono _ _ _ _ (fun _ => le_rfl) (by decide : 75 ≤ 200) (fun _ => le_rfl) c)
  have hElW := fun {Γ t} (c : Comp F8O hdrI Γ t) =>
    compOpW_elimDynComp_le f8PureL F8W
      (fun _ => (Nat.add_comm _ _).le.trans
        (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : F8W (.inl (.inl .idKeySerialize)) ≤ 88) _))
      (fun _ => (Nat.add_comm _ _).le.trans
        (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : F8W (.inl (.inl (.bytesCat 33 33))) ≤ 156) _)) c
  refine ⟨?_, ?_, fun hI hH hF =>
    ⟨⟨trivial, trivial, (compOps_renameM _ _).2 (compOps_elimDynComp_smallHmac R.init hI),
        ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
     ⟨trivial, trivial, trivial, (compOps_renameM _ _).2 (compOps_elimDynComp_smallHmac R.handle hH),
        ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
     ⟨trivial, trivial, trivial, (compOps_renameM _ _).2 (compOps_elimDynComp_smallHmac R.finish hF)⟩⟩⟩
  · have := hElL R.init
    have := hElL R.handle
    have := hElL R.finish
    dsimp only [fig8ToSessOps, inlOpsRed]
    simp only [liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt)]
    dsimp only [f8LiftL, elimDynRed, liftCompLen, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at *
    simp only [liftCompLen_renameM, liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
    omega
  · have := hElW R.init
    have := hElW R.handle
    have := hElW R.finish
    dsimp only [fig8ToSessOps, inlOpsRed]
    simp only [compOpW_inlOpsC]
    rw [show (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) = F8W from funext fun o => by
        rcases o with (p | (_ | _)) | _
        all_goals rfl]
    dsimp only [f8OpWExt, elimDynRed, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at *
    simp only [compOpW_renameM]
    omega

private structure F8PureExprCap {Γ t} (bL bV : ℕ) (e : Expr F8O Γ t) : Prop where
  len : tightExprLen (dynOpLen F8L) e ≤ bL
  opW : exprOpW (dynOpW F8W) e = 0
  varC : exprVarCount e ≤ bV
  qf : qFree (dynOpQTbl f8T) e = true
  ops : ExprOps f8HmacOp e

omit [SampleableType Pt] in
private theorem f8PureExprCap_liftStatic {Γ t} {bL bV : ℕ}
    (e : Expr (F8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hL : tightExprLen F8L e ≤ bL) (hW : exprOpW F8W e = 0)
    (hV : exprVarCount e ≤ bV) (hF : qFree f8T e = true)
    (hO : ExprOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) e) :
    F8PureExprCap bL bV (liftStaticE e) :=
  ⟨(tightExprLen_liftStaticE F8L e).le.trans hL, (exprOpW_liftStaticE F8W e).trans hW,
   by
     rw [exprVarCount_eq_ast coinI, astExprM_liftStaticE]
     erw [← exprVarCount_eq_ast coinI]
     exact hV,
   (qFree_liftStaticE_f8 e).trans hF, exprOps_liftStaticE (fun _ h => h) e hO⟩

private structure AdapterBounds {S₁ : Sig} {fSort : S₁.Base → Ty (atomicSig ℓ Pt)}
    {κ : Type} {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (A : PureAuxAdapters fSort F8O
      C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool) : Prop where
  splitIn_eq : A.splitIn = fig8SplitInExt ℓ Pt C Dh encPt encT lam
  adaptAIn_eq : A.adaptAIn = .unit
  adaptAOut_eq : A.adaptAOut = .var .zero
  adaptOut_eq : A.adaptOut = .var .zero
  qCap : F8PureExprCap 700 40 A.adaptQ
  rCap : F8PureExprCap 3000 100 A.adaptR

omit [SampleableType Pt] in
private theorem ckaAdaptersExt_bounds :
    AdapterBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) ∧
    AdapterBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) := by
  constructor
  all_goals
    refine ⟨rfl, rfl, rfl, rfl,
      f8PureExprCap_liftStatic _ ?_ ?_ ?_ ?_ ?_,
      f8PureExprCap_liftStatic _ ?_ ?_ ?_ ?_ ?_⟩
    all_goals
      dsimp only [fig8AdaptQ, fig8AdaptQDF, fig8AdaptR, fig8AdaptRDF]
      first
      | dsimp only [tightExprLen]
        omega
      | simp only [exprOpW]
      | dsimp only [exprVarCount]
        omega
      | simp only [qFree, Bool.and_self]
      | dsimp only [ExprOps]
        repeat' constructor

private structure PhaseB where
  L : ℕ
  QL : ℕ
  V : ℕ
  Lf : ℕ
  SC : ℕ
  LC : ℕ
  W : ℕ
  QW : ℕ

private structure PhaseLiftCap {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T} (E : TEmbed T (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (stbl : SampQTbl I (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (qL : (withOpQ I E (dynOpQTbl f8T) stbl).Tag → ℕ)
    (qCap qWCap : I.Tag → ℕ) {Γ t} (c : Comp F8O I Γ t) (B : PhaseB) : Prop where
  len : liftCompLen I E (dynOpQTbl f8T) stbl (dynOpLen F8L) 200 qL c ≤ B.L
  qLen : compQWeight qCap c = B.QL
  varC : compVarCount c ≤ B.V
  leaf : compLeafNodes c ≤ B.Lf
  smallC : compSmallCtrlNodes c ≤ B.SC
  loopC : compLoopCtrlNodes c = B.LC
  opW : f8OpWExt c ≤ B.W
  qOpW : compQWeight qWCap c = B.QW
  hmac : f8HmacExt c

omit [SampleableType Pt] in
private theorem compilePureAuxRedLift_phaseCaps
    {ι κ : Type} {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T}
    (E : TEmbed T (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (stbl : SampQTbl I (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (qL : (withOpQ I E (dynOpQTbl f8T) stbl).Tag → ℕ)
    (hqInl : ∀ g, qL (.inl g) = dynOpQL f8T (f8OpQL (W := FsG Pt ℓ)) g)
    (qCap qWCap : I.Tag → ℕ) {G : OracleSpec κ} {C₁ : GameCodec SigCKA G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (A : PureAuxAdapters (S₁ := SigCKA) (fSortCKA ℓ Pt) F8O
      C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hA : AdapterBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) A)
    (σ₀ : Ty SigCKA) (cI cH cF : Comp (F8Ops ℓ Pt C Dh encPt encT lam) I _ _) {BI BH BF : PhaseB}
    (hI : PhaseLiftCap E stbl qL qCap qWCap (liftStaticC cI) BI)
    (hH : PhaseLiftCap E stbl qL qCap qWCap (liftStaticC cH) BH)
    (hF : PhaseLiftCap E stbl qL qCap qWCap (liftStaticC cF) BF) :
    let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt) A σ₀ cI cH cF
    PhaseLiftCap E stbl qL qCap qWCap Cmid.init
        ⟨BI.L + 300, BI.QL, BI.V + 10, BI.Lf + 6, BI.SC + 10, BI.LC, BI.W, BI.QW⟩ ∧
    PhaseLiftCap E stbl qL qCap qWCap Cmid.handle
        ⟨BH.L + 4000, BH.QL, BH.V + 150, BH.Lf + 6, BH.SC + 10, BH.LC, BH.W, BH.QW⟩ ∧
    PhaseLiftCap E stbl qL qCap qWCap Cmid.finish
        ⟨BF.L + 200, BF.QL, BF.V + 20, BF.Lf + 6, BF.SC + 10, BF.LC, BF.W, BF.QW⟩ := by
  have hfn : (fun g => qL (.inl g)) = dynOpQL f8T (f8OpQL (W := FsG Pt ℓ)) := funext hqInl
  have hBind4 : ∀ {Γ Δ a b cTy d u} (e1 : Expr F8O Γ a) (e2 : Expr F8O (a :: Γ) b) (e3 : Expr F8O (b :: a :: Γ) cTy)
      (ρ : ∀ ⦃x⦄, Var Δ x → Var (cTy :: b :: a :: Γ) x) (body : Comp F8O I Δ d)
      (e4 : Expr F8O (d :: cTy :: b :: a :: Γ) u) {l1 l2 l3 l4 v1 v2 v3 v4 dL dV : ℕ} {B : PhaseB},
      F8PureExprCap l1 v1 e1 → F8PureExprCap l2 v2 e2 → F8PureExprCap l3 v3 e3 → F8PureExprCap l4 v4 e4 →
      PhaseLiftCap E stbl qL qCap qWCap body B → l1 + l2 + l3 + l4 + 24 ≤ dL → v1 + v2 + v3 + v4 ≤ dV →
      PhaseLiftCap E stbl qL qCap qWCap
        (.bind (.ret e1) (.bind (.ret e2) (.bind (.ret e3) (.bind (body.renameM ρ) (.ret e4)))))
        ⟨B.L + dL, B.QL, B.V + dV, B.Lf + 6, B.SC + 10, B.LC, B.W, B.QW⟩ := by
    rintro _ _ _ _ _ _ _ e1 e2 e3 ρ body e4 _ _ _ _ _ _ _ _ _ _ _
      ⟨hl1, hw1, hv1, hq1, ho1⟩ ⟨hl2, hw2, hv2, hq2, ho2⟩ ⟨hl3, hw3, hv3, hq3, ho3⟩ ⟨hl4, hw4, hv4, hq4, ho4⟩
      ⟨hbl, hbql, hbv, hblf, hbsc, hblc, hbw, hbqw, hbh⟩ hdL hdV
    refine ⟨by
        dsimp only [liftCompLen]
        rw [liftCompLen_renameM, hfn, liftExprLen_of_qFree _ _ _ _ hq1, liftExprLen_of_qFree _ _ _ _ hq2,
          liftExprLen_of_qFree _ _ _ _ hq3, liftExprLen_of_qFree _ _ _ _ hq4]
        omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨ho1, ho2, ho3, (compOps_renameM _ _).2 hbh, ho4⟩⟩
    all_goals
      simp only [f8OpWExt, compOpW, compOpW_renameM, hw1, hw2, hw3, hw4, compQWeight, compQWeight_renameM,
        compVarCount, compVarCount_renameM, compLeafNodes, compLeafNodes_renameM, compSmallCtrlNodes,
        compSmallCtrlNodes_renameM, compLoopCtrlNodes, compLoopCtrlNodes_renameM] at hbw ⊢
      omega
  let hVar := fun {Γ : List (Ty (atomicSig ℓ Pt))} {t} (v : Var Γ t) =>
    (⟨Nat.le_of_ble_eq_true rfl, rfl, le_rfl, rfl, trivial⟩ : F8PureExprCap 20 1 (.var (O := F8O) v))
  let hFst := fun {Γ : List (Ty (atomicSig ℓ Pt))} {a b} (v : Var Γ (.prod a b)) =>
    (⟨Nat.le_of_ble_eq_true rfl, rfl, le_rfl, rfl, trivial⟩ : F8PureExprCap 20 1 (.fst (.var (O := F8O) v)))
  let hSnd := fun {Γ : List (Ty (atomicSig ℓ Pt))} {a b} (v : Var Γ (.prod a b)) =>
    (⟨Nat.le_of_ble_eq_true rfl, rfl, le_rfl, rfl, trivial⟩ : F8PureExprCap 20 1 (.snd (.var (O := F8O) v)))
  have hRen := fun {Γ Δ t bL bV} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {e : Expr F8O Γ t} (h : F8PureExprCap bL bV e) =>
    (⟨(tightExprLen_renameM _ ρ e).le.trans h.len, (exprOpW_renameM _ ρ e).trans h.opW,
      (exprVarCount_renameM ρ e).le.trans h.varC, (qFree_renameM _ ρ e).trans h.qf,
      (exprOps_renameM e ρ).2 h.ops⟩ : F8PureExprCap bL bV (e.renameM ρ))
  let hLet := fun {Γ a b l1 l2 v1 v2} {e1 : Expr F8O Γ a} {e2 : Expr F8O (a :: Γ) b}
      (h1 : F8PureExprCap l1 v1 e1) (h2 : F8PureExprCap l2 v2 e2) =>
    (⟨Nat.add_le_add_right (Nat.add_le_add h1.len h2.len) 6, by simp only [exprOpW, h1.opW, h2.opW, Nat.add_zero],
      Nat.add_le_add h1.varC h2.varC, by simp only [qFree, h1.qf, h2.qf, Bool.and_self], ⟨h1.ops, h2.ops⟩⟩ :
      F8PureExprCap (l1 + l2 + 6) (v1 + v2) (.letE e1 e2))
  let hPair := fun {Γ a b l1 l2 v1 v2} {e1 : Expr F8O Γ a} {e2 : Expr F8O Γ b}
      (h1 : F8PureExprCap l1 v1 e1) (h2 : F8PureExprCap l2 v2 e2) =>
    (⟨Nat.add_le_add_right (Nat.add_le_add h1.len h2.len) 18, by simp only [exprOpW, h1.opW, h2.opW, Nat.add_zero],
      Nat.add_le_add h1.varC h2.varC, by simp only [qFree, h1.qf, h2.qf, Bool.and_self], ⟨h1.ops, h2.ops⟩⟩ :
      F8PureExprCap (l1 + l2 + 18) (v1 + v2) (.pair e1 e2))
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [compilePureAuxRedLift, Comp.wkTop2, Expr.wkTop1]
    rw [hA.splitIn_eq, hA.adaptAIn_eq]
    have hSp : F8PureExprCap 100 2 (fig8SplitInExt ℓ Pt C Dh encPt encT lam) :=
      ⟨Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl, rfl, by
        dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, ExprOps]
        repeat' constructor⟩
    exact hBind4 _ _ _ _ _ _ hSp (hSnd .zero) (hFst (.succ .zero))
      (hPair (hLet (hFst .zero) (hRen _ (⟨Nat.le_of_ble_eq_true rfl, rfl, Nat.zero_le 1, rfl, trivial⟩ :
        F8PureExprCap 4 1 (Expr.unit (O := F8O) (Γ := [.unit])))))
        (hPair (hSnd .zero) (hVar (.succ (.succ .zero))))) hI (by decide) (by decide)
  · dsimp only [compilePureAuxRedLift, Comp.wkTop3, Expr.wkTop1, callAdaptR]
    exact hBind4 _ _ _ _ _ _ (hSnd .zero) (hLet (hVar (.succ (.succ .zero))) (hRen _ hA.qCap))
      (hFst (.succ (.succ .zero)))
      (hPair (hLet (hFst .zero) (hRen _ hA.rCap)) (hPair (hSnd .zero) (hVar (.succ (.succ (.succ .zero))))))
      hH (by decide) (by decide)
  · dsimp only [compilePureAuxRedLift, Comp.wkTop3, Expr.wkTop1]
    rw [hA.adaptAOut_eq, hA.adaptOut_eq]
    exact hBind4 _ _ _ _ _ _ (hSnd .zero) (hLet (hVar (.succ (.succ .zero))) (hRen _ (hVar .zero)))
      (hFst (.succ (.succ .zero))) (hLet (hVar .zero) (hRen _ (hVar .zero))) hF (by decide) (by decide)

private theorem elimDynRed_fb_none {κ : Type} {G : OracleSpec κ} {a b : Ty (atomicSig ℓ Pt)}
    {C₂ : GameCodec (atomicSig ℓ Pt) G} (hR : C₂.R = .sum (.opt a) b)
    (R_src : CostedReduction F8O hdrI G C₂ .unit .unit .bool .bool)
    (hEq : R_src = ⟨.unit, .ret (.pair .unit .unit),
      hR ▸ .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩) :
    let R := elimDynRed f8PureL R_src
    let RS := fig8ToSessOps K decT R
    sessFsL RS.init + sessFsL RS.handle + sessFsL RS.finish ≤ 1000 ∧
    sessOpWSum(RS) = 0 ∧ fig8SmallHmac(R) := by
  subst hEq
  cases C₂ with
  | mk Q_ R_ cQ cR cC =>
    dsimp only at hR
    subst hR
    obtain ⟨hL, hW, hH⟩ := elimDynRed_sessFs_bounds (K := K) (decT := decT)
      ({ σ := .unit
         init := .ret (.pair .unit .unit)
         handle := .ret (.pair (.inl .none) .unit)
         finish := .ret (.bool false) } :
        CostedReduction F8O hdrI G ⟨Q_, .sum (.opt a) b, cQ, cR, cC⟩ .unit .unit .bool .bool)
    refine ⟨hL.trans ?_, Nat.eq_zero_of_le_zero hW, hH ?_ ?_ trivial⟩
    · dsimp only [f8LiftL, liftCompLen]
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
      omega
    all_goals
      dsimp only [f8HmacExt, CompOps, ExprOps]
      repeat' constructor

private abbrev redSum {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (f : ∀ {Γ t}, Comp O I Γ t → ℕ) (R : CostedReduction O I G Cd rIn aIn aOut out) : ℕ :=
  f R.init + f R.handle + f R.finish

private theorem elimDynRed_multiFs_guarded {κ : Type} {G : OracleSpec κ} {C₁ : GameCodec _ G}
    {a b : Ty (atomicSig ℓ Pt)} {C₂ : GameCodec (atomicSig ℓ Pt) G} (hR : C₂.R = .sum (.opt a) b)
    (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (j qep qR B0 L W QL QW V SC SQ LC : ℕ)
    (A : PureAuxAdapters (fSortCKA ℓ Pt) F8O
      C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hA : AdapterBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) A)
    (qCap : FSHdrTag → ℕ) (hqCap : ∀ g, routerQLenCapSharpVal g ≤ qCap g)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      multiFsAdIface G C₁ .unit .unit .bool .bool)
    (R_src : CostedReduction F8O hdrI G C₂ .unit .unit .bool .bool)
    (hPos : (ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0) →
      let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
      R_src = substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := hdrI)
        (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
        (fun s {_} e => Comp.sample (I := hdrI) s e)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
        (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt) A R₀.σ
          (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle)
          (compilePureAuxComp M₀ R₀.finish)))
    (hNeg : ¬(ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0) →
      R_src = ⟨.unit, .ret (.pair .unit .unit),
        hR ▸ .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩)
    (hQF : redSum (qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)) R₀ ≤ L)
    (hW : redSum (compOpW ckaOpW) R₀ ≤ W)
    (hQL : redSum (compQWeight qCap) R₀ ≤ QL)
    (hQW : redSum (compQWeight routerQOpWCap) R₀ ≤ QW)
    (hV : redSum (fun c => compVarCount c + compOpW ckaVarC c + compQWeight (fun _ : FSHdrTag => 1) c) R₀ ≤ V)
    (hLC : redSum compLoopCtrlNodes R₀ ≤ LC) :
    let R := elimDynRed f8PureL R_src
    let RS := fig8ToSessOps K decT R
    ((redSum compSmallCtrlNodes R₀ ≤ SC →
      sessFsL RS.init + sessFsL RS.handle + sessFsL RS.finish ≤
        L + QL + 9 * V + 215 * SC + 1180 * LC + 12000) ∧
     (2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC →
      2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
        compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
        compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ SQ →
      sessFsL RS.init + sessFsL RS.handle + sessFsL RS.finish ≤
        L + QL + 9 * V + 105 * SC + 210 * SQ + 1000 * LC + 15000)) ∧
    sessOpWSum(RS) ≤ W + QW ∧ fig8SmallHmac(R) := by
  by_cases hG : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  · intro R RS
    dsimp only [R, RS]
    rw [hPos hG]
    let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    let I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0
    let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt) A R₀.σ
      (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish)
    let rtr := routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR
    let mapSmp : ∀ (s : I₁.smp.Samp) {Δ}, Expr F8O Δ _ → Comp F8O hdrI Δ _ :=
      fun s {_} e => Comp.sample (I := hdrI) s e
    let Rraw := substQueryRed (I₁ := I₁) (I₂ := hdrI)
      (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam)) mapSmp rtr Cmid
    have hRtr := routerQueryMacroExt_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) hℓ stage la j qR
    let qL1 := constTagQL I₁ E1M f8T (f8OpQL (W := FsG Pt ℓ)) 100
    let qL1D := dynTagQL I₁ E1M f8T (fun _ => none) qL1
    have hM0s : ∀ s, liftCompLen I₁ E1M f8T (fun _ => none) F8L 200 qL1 (M₀.sampMacro s) ≤ 210 ∧
        compOpW F8W (M₀.sampMacro s) = 0 ∧ CompOps (fun o => fig8SmallHmacOpB o = true) (M₀.sampMacro s) ∧
        compVarCount (M₀.sampMacro s) = 0 ∧ compLeafNodes (M₀.sampMacro s) ≤ 1 ∧
        compSmallCtrlNodes (M₀.sampMacro s) ≤ 1 ∧ compLoopCtrlNodes (M₀.sampMacro s) = 0 := fun s => by
      cases s
      all_goals exact ⟨Nat.le_of_ble_eq_true rfl, rfl, trivial, rfl, le_rfl, le_rfl, rfl⟩
    have hM0q : ∀ g, liftCompLen I₁ E1M f8T (fun _ => none) F8L 200 qL1 (M₀.queryMacro g) ≤ 115 ∧
        compOpW F8W (M₀.queryMacro g) = 0 ∧ CompOps (fun o => fig8SmallHmacOpB o = true) (M₀.queryMacro g) ∧
        compVarCount (M₀.queryMacro g) = 1 ∧ compLeafNodes (M₀.queryMacro g) ≤ 1 ∧
        compSmallCtrlNodes (M₀.queryMacro g) ≤ 1 ∧ compLoopCtrlNodes (M₀.queryMacro g) = 0 := fun g => by
      cases g
      all_goals exact ⟨Nat.le_of_ble_eq_true rfl, rfl, trivial, rfl, le_rfl, le_rfl, rfl⟩
    have hBase : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) multiFsAdIface Γ t),
        PhaseLiftCap E1M (fun _ => none) qL1D qCap routerQOpWCap (liftStaticC (compilePureAuxComp M₀ c))
          ⟨qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) c,
           compQWeight qCap c,
           compVarCount c + compOpW ckaVarC c + compQWeight (fun _ : FSHdrTag => 1) c,
           compSmallCtrlNodes c + compLoopCtrlNodes c + 1,
           compSmallCtrlNodes c + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) c,
           compLoopCtrlNodes c, compOpW ckaOpW c, compQWeight routerQOpWCap c⟩ := fun c =>
      ⟨(le_of_eq (liftCompLen_liftStaticC_f8 _ E1M qL1 (fun _ => rfl) _)).trans
          (liftCompLen_compilePureAuxComp_le_qf M₀ _ _ _ _ _ _ ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115)
            (ckaOpMacro_qFree (W := FsG Pt ℓ) defaultIdOf B0) (ckaOpMacro_tightLen defaultIdOf B0)
            (ckaOpMacro_liftLen (W := FsG Pt ℓ) defaultIdOf B0) (fun s => (hM0s s).1) (fun g => (hM0q g).1) c),
        (compQWeight_liftStaticC (I := I₁) qCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 qCap c),
        by
          rw [compVarCount_liftStaticC, compVarCount_compilePureAuxComp,
            show (fun s => compVarCount (M₀.sampMacro s)) = fun _ => 0 from funext fun s => (hM0s s).2.2.2.1,
            show (fun g => compVarCount (M₀.queryMacro g)) = fun _ => 1 from funext fun g => (hM0q g).2.2.2.1,
            compSQWeight_eq_qWeight (I := multiFsAdIface) (qW := fun _ => 1) (fun _ => rfl) c]
          have h1 := compOpW_mono (ckaOpMacro_varCount (ℓ := ℓ) (Pt := Pt) (C := C)
            (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) defaultIdOf B0) c
          dsimp only [M₀, fsMultiPureAuxBundle] at h1 ⊢
          omega,
        by
          rw [compLeafNodes_liftStaticC, compLeafNodes_compilePureAuxComp]
          have h1 := (compSQWeight_scale_mono (s₂ := fun _ => 1) (q₂ := fun _ => 1) 1
            (fun s => (hM0s s).2.2.2.2.1.trans (Nat.one_mul 1).symm.le)
            (fun g => (hM0q g).2.2.2.2.1.trans (Nat.one_mul 1).symm.le) c).trans
            ((Nat.one_mul _).le.trans (compSQWeight_one_le_leaf_small c).1)
          have h2 := two_mul_compLeafNodes_le c
          dsimp only at h1 ⊢
          omega,
        by
          rw [compSmallCtrlNodes_liftStaticC, compSmallCtrlNodes_compilePureAuxComp]
          exact Nat.add_le_add_left (compSQWeight_scale_mono (s₂ := fun _ : CKASamp => 1)
            (q₂ := fun _ : FSHdrTag => 1) 2 (fun s => Nat.add_le_add_right (hM0s s).2.2.2.2.2.1 1)
            (fun g => Nat.add_le_add_right (hM0q g).2.2.2.2.2.1 1) c) _,
        by
          rw [compLoopCtrlNodes_liftStaticC, compLoopCtrlNodes_compilePureAuxComp]
          exact Nat.add_eq_left.mpr (Nat.eq_zero_of_le_zero <|
            (compSQWeight_scale_mono (s₂ := fun _ => 1) (q₂ := fun _ => 1) 0
              (fun s => (hM0s s).2.2.2.2.2.2.le) (fun g => (hM0q g).2.2.2.2.2.2.le) c).trans (Nat.zero_mul _).le),
        (compOpW_liftStaticC (I := I₁) F8W _).le.trans
          (compOpW_compilePureAuxComp_le M₀ F8W ckaOpW (ckaOpMacro_opW hℓ defaultIdOf B0)
            (fun s => (hM0s s).2.1) (fun g => (hM0q g).2.1) c),
        (compQWeight_liftStaticC (I := I₁) routerQOpWCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap c),
        compOps_liftStaticC (fun _ h => h) _
          (compOps_compilePureAuxComp M₀ (P := fun o => fig8SmallHmacOpB o = true)
            (exprOps_ckaOpMacro_smallHmac defaultIdOf B0)
            (fun s => (hM0s s).2.2.1) (fun g => (hM0q g).2.2.1) c)⟩
    obtain ⟨hCmidI, hCmidH, hCmidF⟩ := compilePureAuxRedLift_phaseCaps E1M (fun _ => none) qL1D
      (fun ⟨o, h⟩ => by
        cases o with
        | inl _ => rfl
        | inr _ => exact nomatch h)
      qCap routerQOpWCap A hA R₀.σ _ _ _ (hBase R₀.init) (hBase R₀.handle) (hBase R₀.finish)
    let rI : Expr F8O [.unit] (routerStTy ℓ Pt) :=
      liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam)
    let rH : Expr F8O [.prod Cmid.σ (routerStTy ℓ Pt), C₂.Q] (routerStTy ℓ Pt) := .snd (.var .zero)
    let rF : Expr F8O [.prod Cmid.σ (routerStTy ℓ Pt), .bool] (routerStTy ℓ Pt) := .snd (.var .zero)
    have hMapSampL : ∀ (s : I₁.smp.Samp) {Δ} (e : Expr F8O Δ _),
        f8LiftL (mapSmp s e) ≤ liftExprLen (dynOpQTbl f8T) (dynOpLen F8L) (fun g => f8QL (.inl g)) e +
          200 + (if qFree (dynOpQTbl f8T) e = true then 0 else 12) := fun s _ e => by
      dsimp only [f8LiftL, mapSmp, liftCompLen]
      split_ifs
      all_goals
        dsimp only [dynTagQL, f8WithChalLen]
        omega
    have hInitRE : liftExprLen (dynOpQTbl f8T) (dynOpLen F8L) (fun g => f8QL (.inl g)) rI ≤ 100 := by
      change liftExprLen _ _ (dynOpQL f8T (f8OpQL (W := FsG Pt ℓ))) _ ≤ 100
      rw [liftExprLen_liftStaticE_f8, liftExprLen_of_qFree _ _ _ _ rfl]
      exact Nat.le_of_ble_eq_true rfl
    have hEnvI := smallEnv_of_varOrFst (envId1 (O := F8O) (a := .unit)) fun _ v =>
      match v with
      | .zero => Or.inl ⟨_, rfl⟩
    have hEnvFst := fun {b : Ty (atomicSig ℓ Pt)} =>
      smallEnv_of_varOrFst (envFst2 (O := F8O) (a := Cmid.σ) (b := b) (r := routerStTy ℓ Pt)) fun _ v =>
        match v with
        | .zero => Or.inr ⟨_, _, rfl⟩
        | .succ .zero => Or.inl ⟨_, rfl⟩
    obtain ⟨hElimL, hElimW, hElimH⟩ := elimDynRed_sessFs_bounds (K := K) (decT := decT) Rraw
    have hRtrL : ∀ g, f8LiftL (rtr g) ≤ qCap g := fun g => (hRtr g).1.trans (hqCap g)
    have hLenWrap : ∀ {bI bH bF B : ℕ},
        f8LiftL (substQueryComp (I₁ := I₁) (I₂ := hdrI) mapSmp rtr envId1 rI Cmid.init) ≤ bI →
        f8LiftL (substQueryComp (I₁ := I₁) (I₂ := hdrI) mapSmp rtr envFst2 rH Cmid.handle) ≤ bH →
        f8LiftL (substQueryComp (I₁ := I₁) (I₂ := hdrI) mapSmp rtr envFst2 rF Cmid.finish) ≤ bF →
        bI + bH + bF + 650 ≤ B → sessFsLSum(fig8ToSessOps K decT (elimDynRed f8PureL Rraw)) ≤ B :=
      fun hI hH hF hB => hElimL.trans <| by
        dsimp only [f8LiftL, Rraw, substQueryRed, liftCompLen, rI, rH, rF] at hI hH hF ⊢
        simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
        omega
    have hSubPhase : ∀ {Γ Δ t} (env : ∀ ⦃u⦄, Var Γ u → Expr F8O Δ u) (rE : Expr F8O Δ (routerStTy ℓ Pt))
        (K : ℕ), 15 ≤ K → K ≤ 100 →
        liftExprLen (dynOpQTbl f8T) (dynOpLen F8L) (fun g => f8QL (.inl g)) rE ≤ K →
        exprOpW (dynOpW F8W) rE ≤ 0 → ExprOps f8HmacOp rE →
        (SmallEnvMap (dynOpQTbl f8T) (dynOpLen F8L) (dynOpW F8W) env ∧
          ∀ {u} (v : Var Γ u), ExprOps f8HmacOp (env v)) →
        ∀ {B : PhaseB} (c : Comp F8O I₁ Γ t), PhaseLiftCap E1M (fun _ => none) qL1D qCap routerQOpWCap c B →
        let sub := substQueryComp (I₁ := I₁) (I₂ := hdrI) mapSmp rtr env rE c
        f8LiftL sub ≤ B.L + B.QL + 9 * B.V + 178 * B.Lf + 12 * B.SC + 1000 * B.LC ∧
        f8LiftL sub ≤ B.L + B.QL + 9 * B.V + (90 + K) * B.SC + (900 + K) * B.LC ∧
        f8OpWExt sub ≤ B.W + B.QW ∧ f8HmacExt sub :=
      fun {Γ Δ t} env rE K hK hK100 hrL hrW hrO hEnv {B} c hc =>
      ⟨(liftCompLen_substQueryComp_ultra E1M midE (dynOpQTbl f8T) (fun _ => none) f8PT (fun _ => rfl)
            (dynOpLen F8L) (dynOpW F8W) 200 qL1D f8QL (fun _ => rfl) mapSmp hMapSampL rtr qCap hRtrL
            100 (by decide) (envMap := env) (rExpr := rE) hEnv.1 (hrL.trans hK100) c).trans (by
            obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _⟩ := hc
            omega),
        (liftCompLen_substQueryComp_sharp E1M midE (dynOpQTbl f8T) (fun _ => none) f8PT (fun _ => rfl)
            (dynOpLen F8L) (dynOpW F8W) 200 qL1D f8QL (fun _ => rfl) mapSmp hMapSampL rtr qCap hRtrL
            K hK (envMap := env) (rExpr := rE) hEnv.1 hrL c).trans
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc.len (le_of_eq hc.qLen))
            (Nat.mul_le_mul_left 9 hc.varC)) (Nat.mul_le_mul_left (90 + K) hc.smallC))
            (le_of_eq (congrArg ((900 + K) * ·) hc.loopC))),
        by
          dsimp only [f8OpWExt]
          have hSub := compOpW_substQueryComp_le (I₁ := I₁) (I₂ := hdrI)
            (dynOpQTbl f8T) (dynOpLen F8L) (dynOpW F8W) mapSmp (fun _ _ _ => le_rfl) rtr 0 hEnv.1 hrW c
          have hQ : compQWeight (fun g => compOpW (dynOpW F8W) (rtr g)) c ≤ B.QW := by
            have h1 := compQWeight_lin_mono 1 1 (fun g => by simpa only [Nat.one_mul] using (hRtr g).2.1) c
            simpa only [Nat.one_mul, hc.qOpW] using h1
          exact hSub.trans ((Nat.add_le_add (Nat.add_le_add hc.opW hQ) (Nat.mul_zero _).le).trans (Nat.add_zero _).le),
        compOps_substQueryComp (I₁ := I₁) (I₂ := hdrI) (mapSamp := mapSmp) (fun _ _ _ he => he)
          (fun g => (hRtr g).2.2) (envMap := env) (rExpr := rE) (fun _ v => hEnv.2 v) hrO c hc.hmac⟩
    have hSub2 := fun {b t} {B : PhaseB} (c : Comp F8O I₁ [Cmid.σ, b] t)
        (hc : PhaseLiftCap E1M (fun _ => none) qL1D qCap routerQOpWCap c B) =>
      hSubPhase (envFst2 (a := Cmid.σ) (b := b) (r := routerStTy ℓ Pt)) (.snd (.var .zero)) 15 le_rfl (by decide)
        (Nat.le_of_ble_eq_true rfl) le_rfl trivial hEnvFst c hc
    obtain ⟨hUI, hSI, hWI, hOI⟩ := hSubPhase envId1 rI 100 (by decide) le_rfl hInitRE
      (exprOpW_liftStaticE F8W _).le (by
        dsimp only [rI, initRouterStExpr, liftStaticE, ExprOps]
        repeat' constructor) hEnvI Cmid.init hCmidI
    obtain ⟨hUH, hSH, hWH, hOH⟩ := hSub2 Cmid.handle hCmidH
    obtain ⟨hUF, hSF, hWF, hOF⟩ := hSub2 Cmid.finish hCmidF
    dsimp only [redSum] at hQF hW hQL hQW hV hLC
    dsimp only at hUI hUH hUF hSI hSH hSF hWI hWH hWF
    refine ⟨⟨fun hSC => ?_, fun hSC hSQ => hLenWrap hSI hSH hSF (by omega)⟩,
      hElimW.trans <| by
        dsimp only [f8OpWExt, Rraw, substQueryRed, compOpW, exprOpW, rI, rH, rF] at hWI hWH hWF ⊢
        omega,
      hElimH ⟨hOI, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ ⟨hOH, ⟨trivial, ⟨trivial, trivial⟩⟩⟩ ⟨hOF, trivial⟩⟩
    have hsq : ∀ {O : Ops SigCKA} {Γ t} (c : Comp O multiFsAdIface Γ t),
        compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) c ≤ compSmallCtrlNodes c :=
      fun c => (compSQWeight_one_le_leaf_small c).2
    have := hsq R₀.init
    have := hsq R₀.handle
    have := hsq R₀.finish
    dsimp only [redSum] at hSC
    exact hLenWrap hUI hUH hUF (by omega)
  · obtain ⟨hL, hW', hO⟩ := elimDynRed_fb_none (K := K) (decT := decT) hR R_src (hNeg hG)
    exact ⟨⟨fun _ => hL.trans (by omega), fun _ _ => hL.trans (by omega)⟩,
      hW'.le.trans (Nat.zero_le _), hO⟩

/-- Generic tight transfer for `elimDynRed LiftF (compileFsMultiAtomicExt ...)` (`redFSAuth`). -/
theorem elimDynRed_compileFsMultiAtomicExt_tight_le (hℓ : ℓ < 10 ^ 6)
    (stage la : Bool) (j qep qR B0 L W QL QW V SC LC : ℕ)
    (hqep : qep < 2 ^ 95) (hB0 : B0 < 2 ^ 95)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      multiFsAdIface (Fig8G Pt ℓ) multiFsPrngCodec .unit .unit .bool .bool)
    (hB : MultiFsSrcBounds B0 L W QL QW V SC LC R₀) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    let RS := fig8ToSessOps K decT R
    sessFsLSum(RS) ≤ L + QL + 9 * V + 215 * SC + 1180 * LC + 12000 ∧
    sessOpWSum(RS) ≤ W + QW ∧ fig8SmallHmac(R) := by
  have _ := hqep
  have _ := hB0
  obtain ⟨⟨hLc, _⟩, hW, hO⟩ := elimDynRed_multiFs_guarded (K := K) (decT := decT)
    (C₂ := fig8SmCodec ℓ Pt) rfl hℓ stage la j qep qR B0 L W QL QW V SC 0 LC
    (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) ckaAdaptersExt_bounds.1
    routerQLenCap (fun g => by
      cases g
      all_goals decide) R₀
    (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    (fun hG => by
      simp only [compileFsMultiAtomicExt, hG, and_self, ↓reduceIte]
      rfl)
    (fun hG => by simp only [compileFsMultiAtomicExt, hG, ↓reduceIte])
    hB.qfLen hB.opW hB.qLen hB.qOpW hB.varC hB.loopCtrl
  exact ⟨hLc hB.smallCtrl, hW, hO⟩

/-- Unconditional sharp `qFree`-aware DF transfer core. -/
theorem elimDynRed_compileFsMultiDFAtomicExt_sharp_core (hℓ : ℓ < 10 ^ 6) (stage la : Bool)
    (j qep qR B0 : ℕ) {L W QL QW V SC SQ LC : ℕ}
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      multiFsAdIface (Fig8DFG Pt ℓ) multiFsPrngCodecDF .unit .unit .bool .bool)
    (hQF : qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish ≤ L)
    (hW : compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W)
    (hQL : compQWeight routerQLenCapSharpVal R₀.init + compQWeight routerQLenCapSharpVal R₀.handle +
      compQWeight routerQLenCapSharpVal R₀.finish ≤ QL)
    (hQW : compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ QW)
    (hV : (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V)
    (hSC : 2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC)
    (hSQ : 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
      compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
      compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ SQ)
    (hLC : compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle + compLoopCtrlNodes R₀.finish ≤ LC) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    let RS := fig8ToSessOps K decT R
    sessFsLSum(RS) ≤ L + QL + 9 * V + 105 * SC + 210 * SQ + 1000 * LC + 15000 ∧
    sessOpWSum(RS) ≤ W + QW ∧ fig8SmallHmac(R) := by
  obtain ⟨⟨_, hLs⟩, hW', hO⟩ := elimDynRed_multiFs_guarded (K := K) (decT := decT)
    (C₂ := fig8SmCodecDF ℓ Pt) rfl hℓ stage la j qep qR B0 L W QL QW V SC SQ LC
    (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) ckaAdaptersExt_bounds.2
    routerQLenCapSharpVal (fun _ => le_rfl) R₀
    (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    (fun hG => by
      simp only [compileFsMultiDFAtomicExt, hG, and_self, ↓reduceIte]
      rfl)
    (fun hG => by simp only [compileFsMultiDFAtomicExt, hG, ↓reduceIte])
    hQF hW hQL hQW hV hLC
  exact ⟨hLs hSC hSQ, hW', hO⟩

/-- Tight bound for `elimDynRed LiftF dummyFsStage2AtomicProgExt` (fallback branch). -/
theorem elimDynRed_dummyFsStage2AtomicProgExt_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam)
    let RS := fig8ToSessOps K decT R
    sessFsLSum(RS) ≤ 6000 ∧ sessOpWSum(RS) = 0 ∧ fig8SmallHmac(R) := by
  intro R RS
  by_cases hG : ℓ < 10 ^ 6
  · let cH : Comp (F8Ops ℓ Pt C Dh encPt encT lam) hdrI
        (mapCtx (S₁ := SigCKA) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit, (multiFsPrngCodecDF).Q])
        (mapTy (S₁ := SigCKA) (fSortCKA ℓ Pt) (.prod (multiFsPrngCodecDF).R .unit)) :=
      .caseSum (.var (.succ .zero)) (.caseSum (.var .zero) (.caseSum (.var .zero)
        (.caseSum (.var .zero) (.caseSum (.var .zero)
          (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) .unit))
          (.ret (.pair (.inl (.inl (.inl (.inl (.inr .none))))) .unit)))
        (.ret (.pair (.inl (.inl (.inl (.inr .none)))) .unit)))
        (.ret (.pair (.inl (.inl (.inr .none))) .unit)))
        (.ret (.pair (.inl (.inr .none)) .unit)))
        (.ret (.pair (.inr .none) .unit))
    let R_pos := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (I₂ := hdrI) (C₁ := multiFsPrngCodecDF)
      (fSortCKA ℓ Pt) (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) .unit (.ret (.pair .unit .unit)) cH
      (.ret (.bool false))
    dsimp only [R, RS]
    rw [show dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam = R_pos from by
      dsimp only [dummyFsStage2AtomicProgExt, guardRed, R_pos, ckaDFToFig8AdaptersExt, cH]
      simp only [hG, ↓reduceIte]
      rfl]
    have mkCap := fun {Γ t L V Lf SC} (c : Comp (F8Ops ℓ Pt C Dh encPt encT lam) hdrI Γ t)
        (hL : f8LiftL (liftStaticC c) ≤ L) (hV : compVarCount c ≤ V) (hLf : compLeafNodes c ≤ Lf)
        (hSC : compSmallCtrlNodes c ≤ SC) (hLC : compLoopCtrlNodes c = 0) (hW : compOpW F8W c = 0)
        (hQ : compQWeight (fun _ => 0) (liftStaticC c) = 0) (hH : f8HmacExt (liftStaticC c)) =>
      (⟨hL, hQ, (compVarCount_liftStaticC c).le.trans hV, (compLeafNodes_liftStaticC c).le.trans hLf,
        (compSmallCtrlNodes_liftStaticC c).le.trans hSC, (compLoopCtrlNodes_liftStaticC c).trans hLC,
        (compOpW_liftStaticC F8W c).le.trans hW.le, hQ, hH⟩ :
        PhaseLiftCap midE f8PT f8QL (fun _ => 0) (fun _ => 0) (liftStaticC c) ⟨L, 0, V, Lf, SC, 0, 0, 0⟩)
    obtain ⟨hCI, hCH, hCF⟩ := compilePureAuxRedLift_phaseCaps midE f8PT f8QL (fun _ => rfl) (fun _ => 0) (fun _ => 0)
      (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) ckaAdaptersExt_bounds.2 .unit
      (.ret (.pair .unit .unit)) cH (.ret (.bool false))
      (BI := ⟨30, 0, 0, 1, 1, 0, 0, 0⟩) (BH := ⟨800, 0, 10, 10, 20, 0, 0, 0⟩) (BF := ⟨10, 0, 0, 1, 1, 0, 0, 0⟩)
      (mkCap _ (Nat.le_of_ble_eq_true rfl) le_rfl le_rfl le_rfl rfl rfl rfl ⟨trivial, trivial⟩)
      (mkCap cH (by
          dsimp only [f8LiftL, cH, liftStaticC, liftStaticE, liftCompLen, liftExprLen, qFree, tightExprLen]
          simp only [Bool.and_true, ↓reduceIte]
          omega)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl rfl (by
          dsimp only [f8HmacExt, liftStaticC, liftStaticE, cH, CompOps, ExprOps]
          repeat' constructor))
      (mkCap _ (Nat.le_of_ble_eq_true rfl) le_rfl le_rfl le_rfl rfl rfl rfl trivial)
    obtain ⟨hL, hW, hH⟩ := elimDynRed_sessFs_bounds (K := K) (decT := decT) R_pos
    exact ⟨hL.trans ((Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hCI.len hCH.len) hCF.len) 400).trans
        (by decide)),
      Nat.eq_zero_of_le_zero (hW.trans (Nat.add_le_add (Nat.add_le_add hCI.opW hCH.opW) hCF.opW)),
      hH hCI.hmac hCH.hmac hCF.hmac⟩
  · have hNeg : dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam =
        ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩ := by
      dsimp only [dummyFsStage2AtomicProgExt, guardRed, dummyRed]
      simp only [hG, ↓reduceIte, Expr.wkClosed, Expr.renameM]
    obtain ⟨hL, hW, hO⟩ := elimDynRed_fb_none (K := K) (decT := decT) (C₂ := fig8SmCodecDF ℓ Pt) rfl _ hNeg
    exact ⟨hL.trans (by omega), hW, hO⟩

/-- Tight bound for `elimDynRed LiftF (liftStaticRed (dummyFig8SmRed ...))`. -/
theorem elimDynRed_liftStaticRed_dummyFig8SmRed_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (liftStaticRed (dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))
    let RS := fig8ToSessOps K decT R
    sessFsLSum(RS) ≤ 1000 ∧ sessOpWSum(RS) = 0 ∧ fig8SmallHmac(R) :=
  elimDynRed_fb_none (K := K) (decT := decT) (C₂ := fig8SmCodec ℓ Pt) rfl _ rfl

/-- Tight bound for `elimDynRed LiftF (liftStaticRed (dummyFig8SmDFRed ...))`. -/
theorem elimDynRed_liftStaticRed_dummyFig8SmDFRed_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))
    let RS := fig8ToSessOps K decT R
    sessFsLSum(RS) ≤ 1000 ∧ sessOpWSum(RS) = 0 ∧ fig8SmallHmac(R) :=
  elimDynRed_fb_none (K := K) (decT := decT) (C₂ := fig8SmCodecDF ℓ Pt) rfl _ rfl

end RouterAndTransfers

end Fig8Base

end Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros
