/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import compileFsMulti{,DF}AtomicExt / dummyFsStage2AtomicProgExt appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros  -- proof-setup: allow-public-import ckaQOp / ckaTOpL / ckaOpL / ckaOpW / ckaSampL / ckaVarC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core  -- proof-setup: allow-public-import qfCompLen / compSmallCtrlNodes / compLoopCtrlNodes appear in exported theorems
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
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
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceSharp
import Computational.Proofs.WordRAM.Session.TightAdviceWeight

/-!
# Tight Multi-FS Router Macro Bounds & Transfers (`TightAdviceRouterMacros`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Bounds `routerQueryMacroExt` (across all 6 `FSHdrTag`s using sharp `sessSymTagLenSharp` + `ptEncPk = 200`
tag lengths and split `compSmallCtrlNodes` / `compLoopCtrlNodes` `substQueryComp` transfer) and exports:
* `MultiFsSrcBounds` — bundled 7-tuple of source bounds on a multi-FS shallow reduction `R₀`;
* `elimDynRed_compileFsMultiAtomicExt_tight_le` (for `dynFig8RedFSAuth` → `M1`);
* `elimDynRed_compileFsMultiDFAtomicExt_tight_le` (for `dynBFs` → `M2`, `dynBFsU` → `L`);
* `elimDynRed_dummyFsStage2AtomicProgExt_tight_le` and
  `elimDynRed_liftStaticRed_dummyFig8Sm{,DF}Red_tight_le` (fallback branches).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag prngSMCodec prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicBaseUnif AtomicPureOp B BV256 Comp CostedReduction Expr FSAEADTag
  GameCodec IdKey Iface OTCCATag Ops PlainT PtT Sig Ty U32 U64 Var atomicFig8Ops atomicFsOps
  atomicSessionOps atomicSig bits coinOnlyBaseIface derivedMsgKeysT fig8PubAdT fsRecvStT fsRrT
  fsSendStT fig8SmCodec fig8SmCodecDF fsaeadHeaderIface lctT lpubT slotAdT
  slotOtccaTargetIface wireSaltCtT wireSignalHdrT)
open SessionPrim (sessPrimSpec)
open CryptoGames.PRG.Costed (prgOps)
open CryptoGames.OTCCA.Costed (otccaOps)

namespace Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros

open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy multiMacroBundle
  prgZeroMacroBundle slotSwMacroBundle swBaseTy)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp
  compilePureExpr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (chainGenExpr clampedProtoSignalCodec
  eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr
  eqWireSignalHdrExpr fitPlainExpr idKeyLitExpr lHeaderExpr lPubOfExpr
  optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp
  sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb)
open Computational.Proofs.ReductionDsl.OpQuerySess (fig8Tbl fsTbl sessTblL)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  callAdaptR compilePureAuxComp)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8AdaptQ fig8AdaptQDF fig8AdaptR
  fig8AdaptRDF)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp emptySaltSlotAtomExpr
  exprWk1 fsMultiPureAuxBundle fsMultiSampMacro fsaeadMultiAtomicIface hybSessStTy initRouterStExpr
  liftEnvMk3 liftFsExpr mapRrWithPubExpr realCrStep routerStTy saltSlotStAtomTy slotCrStep
  slotSessStTy substExpr substQueryComp substQueryRed toFsTag)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmDFRed dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdOf dynExtOps dynIdKeyE
  dynPartyIdKeyE elimDynComp elimDynExpr elimDynRed liftStaticC liftStaticE pureOpLiftFig8
  pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt ckaDFToFig8AdaptersExt ckaToFig8AdaptersExt
  compileFsMultiAtomicExt compileFsMultiDFAtomicExt compilePureAuxRedLift
  dummyFsStage2AtomicProgExt ensureSessInitExt fig8SplitInExt
  hybOpMacroExt initHybSessStExprExt initRealSessCompExt initSlotSessCompExt liftBaseSampExt
  liftFsCoinCompExt liftFsExprExt liftFsSlotCompExt liftNoQuerySlotCompExt liftSlotHybStepExt
  liftStaticRed multiMacroBundleExt prgZeroMacroBundleExt realChStepExt
  realCsStepExt realDlStepExt realIjStepExt realTrStepExt routerQueryMacroExt runLazyPubSessExt
  slotChStepExt slotCsStepExt slotDlStepExt slotIjStepExt slotOtccaImplExt slotSwMacroBundleExt
  slotTrStepExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps ptStbl withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmallHmacOpB)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (compOpW_elimDynComp_le compOpW_renameM
  dynOpLen dynOpW exprOpW_elimDynExpr_le exprOpW_mono exprOpW_renameM
  isCompMFTbl0Op liftCompLen liftExprLen liftExprLen_of_qFree pureOpLenTight pureOpWTight
  sessOpLenTight sessOpWTight tightExprLen tightExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (SmallEnvMap compCtrlNodes
  compOpW_substQueryComp_le compQWeight compSQWeight compVarCount compVarCount_compilePureAuxComp
  compVarCount_renameM dynOpQL dynOpQTbl dynTagQL exprVarCount exprVarCount_renameM
  liftCompLen_compilePureComp_le liftCompLen_elimDynComp_le liftCompLen_mono liftCompLen_renameM
  liftCompLen_substNoQueryComp_le liftExprLen_elimDynExpr_le liftExprLen_mono liftExprLen_renameM
  liftExprLen_substExpr_le macroCompLen macroCompLen_mono macroCompLen_renameM macroExprLen
  macroExprLen_renameM qFree_renameM qFree_substExpr smallEnvMap_envId1 smallEnvMap_liftEnv1
  smallEnvMap_liftEnvFold smallEnvMap_liftEnvFst smallEnvMap_liftEnvMk3 smallEnvMap_liftEnvPred2)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (sessBaseTagLenSharp
  sessGrpTagLenSharp sessSymTagLenSharp)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (liftExprLen_le_macroExprLen
  liftOpMacroL)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (compCtrlNodes_eq_small_add_loop
  compLoopCtrlNodes compLoopCtrlNodes_compilePureAuxComp compLoopCtrlNodes_renameM compOpW_inlOpsC
  compSmallCtrlNodes compSmallCtrlNodes_compilePureAuxComp compSmallCtrlNodes_renameM
  liftCompLen_compilePureAuxComp_le_qf qfCompLen)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (ckaOpL ckaOpMacro_liftLen
  ckaOpMacro_opW ckaOpMacro_qFree ckaOpMacro_tightLen ckaOpMacro_varCount ckaOpW ckaQOp ckaSampL
  ckaTOpL ckaVarC compOpW_compilePureAuxComp_le exprOps_ckaOpMacro_smallHmac f8OpL f8OpQL f8OpW
  f8Tbl f8WithChalLen liftCompLen_fig8ToSessOps)

/-! ## §1. Sharp FS/Fig8 Ext-Op Weights, Lifting Transfers & `SmallHmac` Predicates -/

section ExtHelpers

@[simp] private theorem macroExprLen_liftStaticE {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (opW : (dynExtOps O).Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      macroExprLen opW (liftStaticE e) = macroExprLen (fun o => opW (.inl o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => congrArg (· + opW (.inl o)) (macroExprLen_liftStaticE opW a)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [liftStaticE, macroExprLen]; rw [macroExprLen_liftStaticE opW a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, macroExprLen]
      rw [macroExprLen_liftStaticE opW a, macroExprLen_liftStaticE opW b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, macroExprLen]
      rw [macroExprLen_liftStaticE opW a, macroExprLen_liftStaticE opW b,
        macroExprLen_liftStaticE opW c]

@[simp] private theorem exprOpW_liftStaticE {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (opW : (dynExtOps O).Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      exprOpW opW (liftStaticE e) = exprOpW (fun o => opW (.inl o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => congrArg (opW (.inl o) + ·) (exprOpW_liftStaticE opW a)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [liftStaticE, exprOpW]; rw [exprOpW_liftStaticE opW a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, exprOpW]
      rw [exprOpW_liftStaticE opW a, exprOpW_liftStaticE opW b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, exprOpW]
      rw [exprOpW_liftStaticE opW a, exprOpW_liftStaticE opW b, exprOpW_liftStaticE opW c]

@[simp] private theorem exprVarCount_liftStaticE {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      exprVarCount (liftStaticE e) = exprVarCount e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprVarCount_liftStaticE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, exprVarCount]
      rw [exprVarCount_liftStaticE a, exprVarCount_liftStaticE b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, exprVarCount]
      rw [exprVarCount_liftStaticE a, exprVarCount_liftStaticE b, exprVarCount_liftStaticE c]

@[simp] private theorem compVarCount_liftStaticC {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compVarCount (liftStaticC c) = compVarCount c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprVarCount_liftStaticE e
  | _, _, .bind c k => by
      dsimp only [liftStaticC, compVarCount]
      rw [compVarCount_liftStaticC c, compVarCount_liftStaticC k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftStaticC, compVarCount]
      rw [exprVarCount_liftStaticE b, compVarCount_liftStaticC c, compVarCount_liftStaticC d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftStaticC, compVarCount]
      rw [exprVarCount_liftStaticE e, compVarCount_liftStaticC b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftStaticC, compVarCount]
      rw [exprVarCount_liftStaticE l, compVarCount_liftStaticC p, exprVarCount_liftStaticE mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftStaticC, compVarCount]
      rw [exprVarCount_liftStaticE l, exprVarCount_liftStaticE z, compVarCount_liftStaticC f]

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {lam : Pt}

/-- Sharp operator length for `atomicFsOps` (matches `f8OpL (.inl o)`). -/
private def fsOpLenS : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpLenTight p
  | .inr _ => 0

/-- Sharp macro op-length for `atomicFsOps`, using exact `sessSymTagLenSharp` and `ptEncPk = 200`. -/
private def fsOpWLenS : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpLenTight p + 12
  | .inr (.inl _) => 224
  | .inr (.inr o) => sessSymTagLenSharp o + 24

/-- Extended sharp macro op-length for `dynExtOps (atomicFsOps ...)`. -/
private def fsOpWLenSExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsOpWLenS o
  | .inr (.idKey _) => 33
  | .inr (.lIds66 _) => 348

omit [DecidableEq Pt] [Zero Pt] in
private theorem macroExprLen_liftStaticE_fs
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    macroExprLen (fsOpWLenSExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (liftStaticE e) =
      macroExprLen (fsOpWLenS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) e :=
  macroExprLen_liftStaticE _ e

/-- Sharp `exprOpW` weight for `atomicFsOps` (matches `f8OpW (.inl o)`). -/
private def fsOpWS (ℓ : ℕ) : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpWTight ℓ p
  | .inr _ => 0

private def fsOpWSExt (ℓ : ℕ) : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsOpWS ℓ o
  | .inr (.idKey _) => 0
  | .inr (.lIds66 _) => 332

omit [DecidableEq Pt] [Zero Pt] in
private theorem fsOpWSExt_eq_dynOpW :
    (fsOpWSExt (Pt := Pt) (C := C) (encT := encT) ℓ) =
      dynOpW (fsOpWS (Pt := Pt) (C := C) (encT := encT) ℓ) := by
  funext o; rcases o with o | (isB | odd) <;> rfl

/-- Exact query-op tag lengths for `fsTbl` (matches `f8OpQL` on `.inl`). -/
private def fsOpQLS {ι' : Type} {T' : OracleSpec ι'} {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (g : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) : ℕ :=
  match g.1 with
  | .inl _ => 1100
  | .inr (.inl _) => 200
  | .inr (.inr o) => sessSymTagLenSharp o

omit [DecidableEq Pt] [Zero Pt] in
private theorem liftExprLen_fsExt_le_macroS {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) e ≤
      macroExprLen fsOpWLenSExt e := by
  refine (liftExprLen_le_macroExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
    (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) e).trans ?_
  refine Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono (fun o => ?_) e
  rcases o with (p | (⟨⟩ | o)) | (isB | odd)
  · dsimp only [liftOpMacroL, dynOpQTbl, fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
      Option.map, Option.isSome, dynOpLen, fsOpLenS, fsOpWLenSExt, fsOpWLenS]
    simp only [Bool.false_eq_true, ↓reduceDIte]; omega
  · dsimp only [liftOpMacroL, dynOpQTbl, fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl,
      Option.map, Option.isSome, dynOpQL, fsOpQLS, fsOpWLenSExt, fsOpWLenS]
    simp only [↓reduceDIte]; omega
  · dsimp only [liftOpMacroL, dynOpQTbl, fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.symTbl,
      Option.map, Option.isSome, dynOpQL, fsOpQLS, fsOpWLenSExt, fsOpWLenS]
    simp only [↓reduceDIte]; omega
  · dsimp only [liftOpMacroL, dynOpQTbl, Option.isSome, dynOpLen, fsOpWLenSExt]
    simp only [Bool.false_eq_true, ↓reduceDIte]; omega
  · dsimp only [liftOpMacroL, dynOpQTbl, Option.isSome, dynOpLen, fsOpWLenSExt]
    simp only [Bool.false_eq_true, ↓reduceDIte]; omega

/-- Small-HMAC predicates on `atomicFsOps`, `dynExtOps (atomicFsOps)`, `dynExtOps (atomicFig8Ops)`. -/
private def fsSmallHmacOp : (atomicFsOps ℓ Pt C encT).Op → Prop
  | .inr (.inr (.hmacSha256Op w)) => w.1 < 2 ^ 32
  | _ => True

private def fsSmallHmacOpExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → Prop
  | .inl o => fsSmallHmacOp o
  | .inr _ => True

private def fig8SmallHmacOpExt : (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)).Op → Prop
  | .inl o => fig8SmallHmacOpB o = true
  | .inr _ => True

omit [DecidableEq Pt] [Zero Pt] in
private theorem exprOps_liftStaticE_fs {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} :
    ∀ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      ExprOps fsSmallHmacOp e → ExprOps fsSmallHmacOpExt (liftStaticE e)
  | .var _, _ | .unit, _ | .bool _, _ | .nat _, _ | .none, _ | .nil, _ => trivial
  | .op _ a, h => ⟨h.1, exprOps_liftStaticE_fs a h.2⟩
  | .mulK _ a, h | .divK _ a, h | .modK _ a, h | .not a, h | .fst a, h | .snd a, h
  | .inl a, h | .inr a, h | .some a, h | .len a, h | .tconst a, h => exprOps_liftStaticE_fs a h
  | .add a b, h | .sub a b, h | .lt a b, h | .eqN a b, h | .and a b, h | .pair a b, h
  | .cons a b, h | .take a b, h | .appendL _ a b, h | .findB _ a b, h | .anyB _ a b, h
  | .mapB _ a b, h | .tget a b, h | .letE a b, h =>
      ⟨exprOps_liftStaticE_fs a h.1, exprOps_liftStaticE_fs b h.2⟩
  | .ite a b c, h | .caseOpt a b c, h | .caseSum a b c, h | .foldrB _ a b c, h
  | .tset a b c, h =>
      ⟨exprOps_liftStaticE_fs a h.1, exprOps_liftStaticE_fs b h.2.1, exprOps_liftStaticE_fs c h.2.2⟩

private theorem exprOps_liftStaticE_fig8 {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} :
    ∀ (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      ExprOps (fun o => fig8SmallHmacOpB o = true) e →
        ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam)) (liftStaticE e)
  | .var _, _ | .unit, _ | .bool _, _ | .nat _, _ | .none, _ | .nil, _ => trivial
  | .op _ a, h => ⟨h.1, exprOps_liftStaticE_fig8 a h.2⟩
  | .mulK _ a, h | .divK _ a, h | .modK _ a, h | .not a, h | .fst a, h | .snd a, h
  | .inl a, h | .inr a, h | .some a, h | .len a, h | .tconst a, h => exprOps_liftStaticE_fig8 a h
  | .add a b, h | .sub a b, h | .lt a b, h | .eqN a b, h | .and a b, h | .pair a b, h
  | .cons a b, h | .take a b, h | .appendL _ a b, h | .findB _ a b, h | .anyB _ a b, h
  | .mapB _ a b, h | .tget a b, h | .letE a b, h =>
      ⟨exprOps_liftStaticE_fig8 a h.1, exprOps_liftStaticE_fig8 b h.2⟩
  | .ite a b c, h | .caseOpt a b c, h | .caseSum a b c, h | .foldrB _ a b c, h
  | .tset a b c, h =>
      ⟨exprOps_liftStaticE_fig8 a h.1, exprOps_liftStaticE_fig8 b h.2.1, exprOps_liftStaticE_fig8 c h.2.2⟩

private theorem compOps_liftStaticC_fig8 {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      CompOps (fun o => fig8SmallHmacOpB o = true) c →
        CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam)) (liftStaticC c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_liftStaticE_fig8 e h
  | _, _, .bind c k, h => ⟨compOps_liftStaticC_fig8 c h.1, compOps_liftStaticC_fig8 k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftStaticE_fig8 b h.1, compOps_liftStaticC_fig8 c h.2.1, compOps_liftStaticC_fig8 d h.2.2⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h =>
      ⟨exprOps_liftStaticE_fig8 e h.1, compOps_liftStaticC_fig8 b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftStaticE_fig8 l h.1, compOps_liftStaticC_fig8 p h.2.1, exprOps_liftStaticE_fig8 mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftStaticE_fig8 l h.1, exprOps_liftStaticE_fig8 z h.2.1, compOps_liftStaticC_fig8 f h.2.2⟩

private theorem exprOps_liftFsExprExt {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t)
    (h : ExprOps fsSmallHmacOpExt e) :
    ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam)) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o a ih =>
      rcases o with o | (_ | _)
      · refine ⟨?_, ih h.2⟩
        rcases o with p | (_ | o)
        · rfl
        · rfl
        · cases o with
          | hmacSha256Op w => exact decide_eq_true h.1
          | _ => rfl
      · exact ⟨trivial, ih h.2⟩
      · exact ⟨trivial, ih h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩

private theorem compOps_liftFsCoinCompExt [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      CompOps fsSmallHmacOpExt c →
        CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam)) (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c)
  | _, _, .ret e, h => exprOps_liftFsExprExt e h
  | _, _, .sample s e, h => by
      cases s with
      | bool | index _ => exact exprOps_liftFsExprExt e h
      | base b => cases b <;> exact exprOps_liftFsExprExt e h
  | _, _, .query g _, _ => nomatch g
  | _, _, .bind c k, h => ⟨compOps_liftFsCoinCompExt c h.1, compOps_liftFsCoinCompExt k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExprExt b h.1, compOps_liftFsCoinCompExt c h.2.1, compOps_liftFsCoinCompExt d h.2.2⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h =>
      ⟨exprOps_liftFsExprExt e h.1, compOps_liftFsCoinCompExt b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftFsExprExt l h.1, compOps_liftFsCoinCompExt p h.2.1, exprOps_liftFsExprExt mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftFsExprExt l h.1, exprOps_liftFsExprExt z h.2.1, compOps_liftFsCoinCompExt f h.2.2⟩

private theorem compOps_liftFsSlotCompExt [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      CompOps fsSmallHmacOpExt c →
        CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam)) (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_liftFsExprExt e h
  | _, _, .bind c k, h => ⟨compOps_liftFsSlotCompExt c h.1, compOps_liftFsSlotCompExt k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExprExt b h.1, compOps_liftFsSlotCompExt c h.2.1, compOps_liftFsSlotCompExt d h.2.2⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h =>
      ⟨exprOps_liftFsExprExt e h.1, compOps_liftFsSlotCompExt b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftFsExprExt l h.1, compOps_liftFsSlotCompExt p h.2.1, exprOps_liftFsExprExt mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftFsExprExt l h.1, exprOps_liftFsExprExt z h.2.1, compOps_liftFsSlotCompExt f h.2.2⟩

private theorem compOps_liftNoQuerySlotCompExt [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      CompOps fsSmallHmacOpExt c →
        CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam)) (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c)
  | _, _, .ret e, h => exprOps_liftFsExprExt e h
  | _, _, .sample s e, h => by
      cases s with
      | bool | index _ => exact exprOps_liftFsExprExt e h
      | base b => cases b <;> exact exprOps_liftFsExprExt e h
  | _, _, .query g _, _ => by cases g <;> trivial
  | _, _, .bind c k, h => ⟨compOps_liftNoQuerySlotCompExt c h.1, compOps_liftNoQuerySlotCompExt k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExprExt b h.1, compOps_liftNoQuerySlotCompExt c h.2.1, compOps_liftNoQuerySlotCompExt d h.2.2⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h =>
      ⟨exprOps_liftFsExprExt e h.1, compOps_liftNoQuerySlotCompExt b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftFsExprExt l h.1, compOps_liftNoQuerySlotCompExt p h.2.1, exprOps_liftFsExprExt mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftFsExprExt l h.1, exprOps_liftFsExprExt z h.2.1, compOps_liftNoQuerySlotCompExt f h.2.2⟩

private theorem exprOps_elimDynExpr_smallHmac
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t)
    (h : ExprOps fig8SmallHmacOpExt e) :
    ExprOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true)
      (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o a ih =>
      rcases o with o | (isB | odd)
      · exact ⟨h.1, ih h.2⟩
      · cases isB <;> exact ⟨ih h.2, trivial⟩
      · cases odd <;> exact ⟨ih h.2, ⟨rfl, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩

private theorem compOps_elimDynComp_smallHmac {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t),
      CompOps fig8SmallHmacOpExt c →
        CompOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) o = true)
          (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h =>
      exprOps_elimDynExpr_smallHmac e h
  | _, _, .bind c k, h =>
      ⟨compOps_elimDynComp_smallHmac c h.1, compOps_elimDynComp_smallHmac k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_elimDynExpr_smallHmac b h.1, compOps_elimDynComp_smallHmac c h.2.1,
       compOps_elimDynComp_smallHmac d h.2.2⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h =>
      ⟨exprOps_elimDynExpr_smallHmac e h.1, compOps_elimDynComp_smallHmac b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_elimDynExpr_smallHmac l h.1, compOps_elimDynComp_smallHmac p h.2.1,
       exprOps_elimDynExpr_smallHmac mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_elimDynExpr_smallHmac l h.1, exprOps_elimDynExpr_smallHmac z h.2.1,
       compOps_elimDynComp_smallHmac f h.2.2⟩

/-! ### Exact `liftExprLen` / `liftCompLen` / `compOpW` / `ctrlNodes` / `varCount` / `qWeight` through Ext Lifts -/

private theorem qFree_liftStaticE_f8 {ιW : Type} {W : OracleSpec ιW} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      qFree (dynOpQTbl (f8Tbl (W := W))) (liftStaticE e) = qFree (f8Tbl (W := W)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      dsimp only [liftStaticE, qFree, dynOpQTbl]
      rw [Option.isSome_map, qFree_liftStaticE_f8 a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => qFree_liftStaticE_f8 a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, qFree]; rw [qFree_liftStaticE_f8 a, qFree_liftStaticE_f8 b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, qFree]
      rw [qFree_liftStaticE_f8 a, qFree_liftStaticE_f8 b, qFree_liftStaticE_f8 c]

private theorem tightExprLen_liftStaticE_f8 :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      tightExprLen (dynOpLen f8OpL) (liftStaticE e) = tightExprLen f8OpL e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by dsimp only [liftStaticE, tightExprLen, dynOpLen]; rw [tightExprLen_liftStaticE_f8 a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [liftStaticE, tightExprLen]; rw [tightExprLen_liftStaticE_f8 a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, tightExprLen]
      rw [tightExprLen_liftStaticE_f8 a, tightExprLen_liftStaticE_f8 b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, tightExprLen]
      rw [tightExprLen_liftStaticE_f8 a, tightExprLen_liftStaticE_f8 b, tightExprLen_liftStaticE_f8 c]

private theorem liftExprLen_liftStaticE_f8 {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
        (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftStaticE e) =
      liftExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W)) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      simp only [liftStaticE, liftExprLen, qFree, dynOpQTbl, Option.isSome_map,
        qFree_liftStaticE_f8 a, tightExprLen, tightExprLen_liftStaticE_f8 a, ih,
        dynOpLen, dynOpQL]; rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      simp only [liftStaticE, liftExprLen, qFree, qFree_liftStaticE_f8 a, tightExprLen,
        tightExprLen_liftStaticE_f8 a, ih]; rfl
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2 | and a b ih1 ih2
  | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2 | appendL _ a b ih1 ih2
  | findB _ a b ih1 ih2 | anyB _ a b ih1 ih2 | mapB _ a b ih1 ih2 | tget a b ih1 ih2
  | letE a b ih1 ih2 =>
      simp only [liftStaticE, liftExprLen, qFree, qFree_liftStaticE_f8 a, qFree_liftStaticE_f8 b,
        tightExprLen, tightExprLen_liftStaticE_f8 a, tightExprLen_liftStaticE_f8 b, ih1, ih2]; rfl
  | ite a b c ih1 ih2 ih3 | caseOpt a b c ih1 ih2 ih3 | caseSum a b c ih1 ih2 ih3
  | foldrB _ a b c ih1 ih2 ih3 | tset a b c ih1 ih2 ih3 =>
      simp only [liftStaticE, liftExprLen, qFree, qFree_liftStaticE_f8 a, qFree_liftStaticE_f8 b,
        qFree_liftStaticE_f8 c, tightExprLen, tightExprLen_liftStaticE_f8 a,
        tightExprLen_liftStaticE_f8 b, tightExprLen_liftStaticE_f8 c, ih1, ih2, ih3]; rfl

private theorem liftCompLen_liftStaticC_f8 {ι ιW : Type} {T : OracleSpec ι} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (stbl : SampQTbl I (unifSpec + (sessPrimSpec ℓ Pt + W))) (sL : ℕ)
    (qL : (withOpQ I E (f8Tbl (W := W)) stbl).Tag → ℕ)
    (hqOp : ∀ g, qL (.inl g) = f8OpQL (W := W) g) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      liftCompLen I E (dynOpQTbl (f8Tbl (W := W))) stbl (dynOpLen f8OpL) sL
          (dynTagQL I E (f8Tbl (W := W)) stbl qL) (liftStaticC c) =
        liftCompLen I E (f8Tbl (W := W)) stbl f8OpL sL qL c
  | _, _, .ret e => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]; rw [h1, h2]; exact liftExprLen_liftStaticE_f8 e
  | _, _, .bind c k => by
      dsimp only [liftStaticC, liftCompLen]
      rw [liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp c,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 b, liftExprLen_liftStaticE_f8 b,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp c,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp d]
  | _, _, .sample s e => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 e, liftExprLen_liftStaticE_f8 e]
      by_cases hst : (stbl s).isSome = true
      · simp only [hst, ↓reduceDIte, dynTagQL]
      · have hf : (stbl s).isSome = false := Bool.eq_false_iff.mpr hst
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]
  | _, _, .query g e => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 e, liftExprLen_liftStaticE_f8 e]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 e, liftExprLen_liftStaticE_f8 e,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp b]
  | _, _, .consumeFirstM _ l p mk => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 l, liftExprLen_liftStaticE_f8 l,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp p,
        qFree_liftStaticE_f8 mk, liftExprLen_liftStaticE_f8 mk]
  | _, _, .foldM _ l z f => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 l, liftExprLen_liftStaticE_f8 l,
        qFree_liftStaticE_f8 z, liftExprLen_liftStaticE_f8 z,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp f]

private theorem compOpW_liftStaticC_f8 {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))) (liftStaticC c) = compOpW f8OpW c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [liftStaticC, compOpW]; exact exprOpW_liftStaticE _ e
  | _, _, .bind c k => by
      dsimp only [liftStaticC, compOpW]; rw [compOpW_liftStaticC_f8 c, compOpW_liftStaticC_f8 k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE, compOpW_liftStaticC_f8 c, compOpW_liftStaticC_f8 d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftStaticC, compOpW]; rw [exprOpW_liftStaticE, compOpW_liftStaticC_f8 b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE, compOpW_liftStaticC_f8 p, exprOpW_liftStaticE]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE, exprOpW_liftStaticE, compOpW_liftStaticC_f8 f]; rfl

private theorem qFree_liftFsExprExt {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      rcases o with o | (_ | _)
      · rcases o with p | (⟨⟩ | o)
        · change (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) =
            (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a)
          exact congrArg _ ih
        · change (!true && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) =
            (!true && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a)
          exact congrArg _ ih
        · change (!true && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) =
            (!true && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a)
          exact congrArg _ ih
      · change (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) =
          (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a)
        exact congrArg _ ih
      · change (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) =
          (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a)
        exact congrArg _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => dsimp only [liftFsExprExt, qFree]; rw [ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftFsExprExt, qFree]; rw [ih1, ih2, ih3]

private theorem tightExprLen_liftFsExprExt
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      tightExprLen (dynOpLen fsOpLenS) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      rcases o with o | (_ | _)
      · have ho : f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
            (lam := lam) (.inl o) = fsOpLenS o := by rcases o with _ | _ <;> rfl
        change tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) +
            f8OpL (.inl o) = tightExprLen (dynOpLen fsOpLenS) a + fsOpLenS o
        rw [ho]; exact congrArg (· + _) ih
      · change tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 21 =
          tightExprLen (dynOpLen fsOpLenS) a + 21
        exact congrArg (· + 21) ih
      · change tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 336 =
          tightExprLen (dynOpLen fsOpLenS) a + 336
        exact congrArg (· + 336) ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      dsimp only [liftFsExprExt, tightExprLen]; rw [ih]
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => dsimp only [liftFsExprExt, tightExprLen]; rw [ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftFsExprExt, tightExprLen]; rw [ih1, ih2, ih3]

private theorem liftExprLen_liftFsExprExt {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
        (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT))
        (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      have hq := qFree_liftFsExprExt (W := W) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) a
      have ht := tightExprLen_liftFsExprExt (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) a
      rcases o with o | (_ | _)
      · rcases o with p | (⟨⟩ | o)
        · change (if (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) = true then
              tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + pureOpLenTight p
            else liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
              (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + pureOpLenTight p + 12) =
            (if (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a) = true then
              tightExprLen (dynOpLen fsOpLenS) a + pureOpLenTight p
            else liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) (dynOpLen fsOpLenS)
              (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) a + pureOpLenTight p + 12)
          rw [hq, ht, ih]
        · change (if (!true && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) = true then
              tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 0
            else liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
              (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 200 + 24) =
            (if (!true && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a) = true then
              tightExprLen (dynOpLen fsOpLenS) a + 0
            else liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) (dynOpLen fsOpLenS)
              (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) a + 200 + 24)
          rw [hq, ht, ih]
        · change (if (!true && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) = true then
              tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 0
            else liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
              (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + sessSymTagLenSharp o + 24) =
            (if (!true && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a) = true then
              tightExprLen (dynOpLen fsOpLenS) a + 0
            else liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) (dynOpLen fsOpLenS)
              (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) a + sessSymTagLenSharp o + 24)
          rw [hq, ht, ih]
      · change (if (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) = true then
            tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 21
          else liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
            (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 21 + 12) =
          (if (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 21
          else liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) (dynOpLen fsOpLenS)
            (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) a + 21 + 12)
        rw [hq, ht, ih]
      · change (if (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) = true then
            tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 336
          else liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
            (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 336 + 12) =
          (if (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 336
          else liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) (dynOpLen fsOpLenS)
            (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) a + 336 + 12)
        rw [hq, ht, ih]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      simp only [liftFsExprExt, liftExprLen, qFree, qFree_liftFsExprExt a, tightExprLen,
        tightExprLen_liftFsExprExt a, ih]; rfl
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2 | and a b ih1 ih2
  | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2 | appendL _ a b ih1 ih2
  | findB _ a b ih1 ih2 | anyB _ a b ih1 ih2 | mapB _ a b ih1 ih2 | tget a b ih1 ih2
  | letE a b ih1 ih2 =>
      simp only [liftFsExprExt, liftExprLen, qFree, qFree_liftFsExprExt a, qFree_liftFsExprExt b,
        tightExprLen, tightExprLen_liftFsExprExt a, tightExprLen_liftFsExprExt b, ih1, ih2]; rfl
  | ite a b c ih1 ih2 ih3 | caseOpt a b c ih1 ih2 ih3 | caseSum a b c ih1 ih2 ih3
  | foldrB _ a b c ih1 ih2 ih3 | tset a b c ih1 ih2 ih3 =>
      simp only [liftFsExprExt, liftExprLen, qFree, qFree_liftFsExprExt a, qFree_liftFsExprExt b,
        qFree_liftFsExprExt c, tightExprLen, tightExprLen_liftFsExprExt a,
        tightExprLen_liftFsExprExt b, tightExprLen_liftFsExprExt c, ih1, ih2, ih3]; rfl

private theorem exprOpW_liftFsExprExt
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      exprOpW (dynOpW (fsOpWS ℓ)) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      rcases o with o | (_ | _)
      · have ho : f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
            (lam := lam) (.inl o) = fsOpWS ℓ o := by rcases o with _ | _ <;> rfl
        change f8OpW (.inl o) + exprOpW (dynOpW f8OpW) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) =
          fsOpWS ℓ o + exprOpW (dynOpW (fsOpWS ℓ)) a
        rw [ho]; exact congrArg (_ + ·) ih
      · change 0 + exprOpW (dynOpW f8OpW) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) =
          0 + exprOpW (dynOpW (fsOpWS ℓ)) a
        exact congrArg (0 + ·) ih
      · change 332 + exprOpW (dynOpW f8OpW) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) =
          332 + exprOpW (dynOpW (fsOpWS ℓ)) a
        exact congrArg (332 + ·) ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => dsimp only [liftFsExprExt, exprOpW]; rw [ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftFsExprExt, exprOpW]; rw [ih1, ih2, ih3]

private theorem exprVarCount_liftFsExprExt
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    exprVarCount (liftFsExprExt ℓ Pt C Dh encPt encT lam e) = exprVarCount e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih => rcases o with _ | (_ | _) <;> exact ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => dsimp only [liftFsExprExt, exprVarCount]; rw [ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftFsExprExt, exprVarCount]; rw [ih1, ih2, ih3]

private theorem dynTagQL_f8WithChalLen_inl [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ) :
    (fun g => dynTagQL (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (f8Tbl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (W := W))
      (ptStbl ℓ Pt W I) (f8WithChalLen I chalLen) (.inl g)) =
    dynOpQL (f8Tbl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (W := W))
      (f8OpQL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (W := W)) := rfl

private theorem liftCompLen_liftFsCoinCompExt [SampleableType Pt]
    (sL : ℕ) (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) sL
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) =
        liftCompLen (coinOnlyBaseIface ℓ Pt)
          (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
          (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
          (fun _ => none) (dynOpLen fsOpLenS) sL
          (fun g => match g with
            | .inl g₁ => dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS g₁
            | .inr (.inl s) => nomatch s.2
            | .inr (.inr g₀) => nomatch g₀) c
  | _, _, .ret e => by
      dsimp only [liftFsCoinCompExt, liftCompLen]; rw [dynTagQL_f8WithChalLen_inl]; exact liftExprLen_liftFsExprExt e
  | _, _, .sample s e => by
      have h1 := dynTagQL_f8WithChalLen_inl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) (W := FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) chalLen
      cases s with
      | bool | index _ =>
          dsimp only [liftFsCoinCompExt, liftBaseSampExt, liftCompLen]
          rw [h1]
          dsimp only [ptStbl, Option.isSome]
          simp only [Bool.false_eq_true, ↓reduceDIte]
          rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]
      | base b =>
          cases b <;>
            (dsimp only [liftFsCoinCompExt, liftBaseSampExt, liftCompLen]
             rw [h1]
             dsimp only [ptStbl, Option.isSome]
             simp only [Bool.false_eq_true, ↓reduceDIte]
             rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e])
  | _, _, .query g _ => nomatch g
  | _, _, .bind c k => by
      dsimp only [liftFsCoinCompExt, liftCompLen]
      rw [liftCompLen_liftFsCoinCompExt sL chalLen c, liftCompLen_liftFsCoinCompExt sL chalLen k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftFsCoinCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt b, liftExprLen_liftFsExprExt b,
        liftCompLen_liftFsCoinCompExt sL chalLen c, liftCompLen_liftFsCoinCompExt sL chalLen d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftFsCoinCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e,
        liftCompLen_liftFsCoinCompExt sL chalLen b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftFsCoinCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        liftCompLen_liftFsCoinCompExt sL chalLen p, qFree_liftFsExprExt mk, liftExprLen_liftFsExprExt mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftFsCoinCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt z, liftExprLen_liftFsExprExt z,
        liftCompLen_liftFsCoinCompExt sL chalLen f]

private theorem compOpW_liftFsCoinCompExt [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))) (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) =
        compOpW (dynOpW (fsOpWS ℓ)) c
  | _, _, .ret e => exprOpW_liftFsExprExt e
  | _, _, .sample s e => by cases s with | bool | index _ => exact exprOpW_liftFsExprExt e | base b => cases b <;> exact exprOpW_liftFsExprExt e
  | _, _, .query g _ => nomatch g
  | _, _, .bind c k => by
      dsimp only [liftFsCoinCompExt, compOpW]
      rw [compOpW_liftFsCoinCompExt c, compOpW_liftFsCoinCompExt k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftFsCoinCompExt, compOpW]
      rw [exprOpW_liftFsExprExt b, compOpW_liftFsCoinCompExt c, compOpW_liftFsCoinCompExt d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftFsCoinCompExt, compOpW]
      rw [exprOpW_liftFsExprExt e, compOpW_liftFsCoinCompExt b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftFsCoinCompExt, compOpW]
      rw [exprOpW_liftFsExprExt l, compOpW_liftFsCoinCompExt p, exprOpW_liftFsExprExt mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftFsCoinCompExt, compOpW]
      rw [exprOpW_liftFsExprExt l, exprOpW_liftFsExprExt z, compOpW_liftFsCoinCompExt f]

private def noQuerySlotQL
    (Eslot : TEmbed (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ))) :
    (withOpQ (slotOtccaTargetIface ℓ Pt) Eslot
      (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
      (fun _ => none)).Tag → ℕ
  | .inl g₁ => dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS g₁
  | .inr (.inl s) => nomatch s.2
  | .inr (.inr _) => 50

private theorem liftCompLen_liftNoQuerySlotCompExt_le [SampleableType Pt]
    (Eslot : TEmbed (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (sL : ℕ) (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) sL
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) ≤
        liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
          (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
          (fun _ => none) (dynOpLen fsOpLenS) sL
          (noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot) c
  | _, _, .ret e => by
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl]
      exact le_of_eq (liftExprLen_liftFsExprExt e)
  | _, _, .sample s e => by
      have h1 := dynTagQL_f8WithChalLen_inl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) (W := FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) chalLen
      cases s with
      | bool | index _ =>
          dsimp only [liftNoQuerySlotCompExt, liftBaseSampExt, liftCompLen]
          rw [h1]
          dsimp only [ptStbl, Option.isSome]
          simp only [Bool.false_eq_true, ↓reduceDIte]
          rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]; exact le_rfl
      | base b =>
          cases b <;>
            (dsimp only [liftNoQuerySlotCompExt, liftBaseSampExt, liftCompLen]
             rw [h1]
             dsimp only [ptStbl, Option.isSome]
             simp only [Bool.false_eq_true, ↓reduceDIte]
             rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]; exact le_rfl)
  | _, _, .query g e => by
      cases g <;>
        (dsimp only [liftNoQuerySlotCompExt, liftCompLen, noQuerySlotQL]
         rw [liftExprLen_renameM]
         simp only [liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega)
  | _, _, .bind c k => by
      have hc := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen c
      have hk := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen k
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]
      exact Nat.add_le_add_right (Nat.add_le_add hc hk) 6
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hc := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen c
      have hd := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen d
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt b, liftExprLen_liftFsExprExt b]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hc _) hd) _
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have hb := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen b
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]
      exact Nat.add_le_add_right (Nat.add_le_add_left hb _) _
  | _, _, .consumeFirstM _ l p mk => by
      have hp := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen p
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt mk, liftExprLen_liftFsExprExt mk]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hp _) _) _
  | _, _, .foldM _ l z f => by
      have hf := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen f
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt z, liftExprLen_liftFsExprExt z]
      exact Nat.add_le_add_right (Nat.add_le_add_left hf _) _

private theorem compOpW_liftNoQuerySlotCompExt_le [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)))
        (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) ≤
        compOpW (dynOpW (fsOpWS ℓ)) c
  | _, _, .ret e => le_of_eq (exprOpW_liftFsExprExt e)
  | _, _, .sample s e => by cases s with | bool | index _ => exact le_of_eq (exprOpW_liftFsExprExt e) | base b => cases b <;> exact le_of_eq (exprOpW_liftFsExprExt e)
  | _, _, .query g e => by cases g <;> (dsimp only [liftNoQuerySlotCompExt, compOpW, exprOpW]; exact Nat.zero_le _)
  | _, _, .bind c k => Nat.add_le_add (compOpW_liftNoQuerySlotCompExt_le c) (compOpW_liftNoQuerySlotCompExt_le k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hc := compOpW_liftNoQuerySlotCompExt_le c
      have hd := compOpW_liftNoQuerySlotCompExt_le d
      dsimp only [liftNoQuerySlotCompExt, compOpW]; rw [exprOpW_liftFsExprExt b]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have hb := compOpW_liftNoQuerySlotCompExt_le b
      dsimp only [liftNoQuerySlotCompExt, compOpW]; rw [exprOpW_liftFsExprExt e]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have hp := compOpW_liftNoQuerySlotCompExt_le p
      dsimp only [liftNoQuerySlotCompExt, compOpW]
      rw [exprOpW_liftFsExprExt l, exprOpW_liftFsExprExt mk]; omega
  | _, _, .foldM _ l z f => by
      have hf := compOpW_liftNoQuerySlotCompExt_le f
      dsimp only [liftNoQuerySlotCompExt, compOpW]
      rw [exprOpW_liftFsExprExt l, exprOpW_liftFsExprExt z]; omega

private theorem liftCompLen_liftFsSlotCompExt {ιW : Type} {W : OracleSpec ιW}
    (E : TEmbed (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (sL : ℕ) (qTag : OTCCATag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      liftCompLen (slotOtccaTargetIface ℓ Pt) E
          (dynOpQTbl (f8Tbl (W := W))) (fun _ => none) (dynOpLen f8OpL) sL
          (fun g => match g with
            | .inl g₁ => dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) g₁
            | .inr (.inl s) => nomatch s.2
            | .inr (.inr g₀) => qTag g₀)
          (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
        liftCompLen (slotOtccaTargetIface ℓ Pt) E
          (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT))
          (fun _ => none) (dynOpLen fsOpLenS) sL
          (fun g => match g with
            | .inl g₁ => dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS g₁
            | .inr (.inl s) => nomatch s.2
            | .inr (.inr g₀) => qTag g₀) c
  | _, _, .ret e => liftExprLen_liftFsExprExt e
  | _, _, .sample _ e => by
      dsimp only [liftFsSlotCompExt, liftCompLen, Option.isSome]
      simp only [Bool.false_eq_true, ↓reduceDIte]
      rw [qFree_liftFsExprExt e]
      exact congrArg (fun x => x + sL + if qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) e = true then 0 else 12) (liftExprLen_liftFsExprExt e)
  | _, _, .query _ e => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]
  | _, _, .bind c k => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [liftCompLen_liftFsSlotCompExt E sL qTag c, liftCompLen_liftFsSlotCompExt E sL qTag k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [qFree_liftFsExprExt b, liftExprLen_liftFsExprExt b,
        liftCompLen_liftFsSlotCompExt E sL qTag c, liftCompLen_liftFsSlotCompExt E sL qTag d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e,
        liftCompLen_liftFsSlotCompExt E sL qTag b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        liftCompLen_liftFsSlotCompExt E sL qTag p, qFree_liftFsExprExt mk, liftExprLen_liftFsExprExt mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt z, liftExprLen_liftFsExprExt z,
        liftCompLen_liftFsSlotCompExt E sL qTag f]

private theorem compOpW_liftFsSlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))) (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
        compOpW (dynOpW (fsOpWS ℓ)) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpW_liftFsExprExt e
  | _, _, .bind c k => by
      dsimp only [liftFsSlotCompExt, compOpW]
      rw [compOpW_liftFsSlotCompExt c, compOpW_liftFsSlotCompExt k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftFsSlotCompExt, compOpW]
      rw [exprOpW_liftFsExprExt b, compOpW_liftFsSlotCompExt c, compOpW_liftFsSlotCompExt d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftFsSlotCompExt, compOpW]
      rw [exprOpW_liftFsExprExt e, compOpW_liftFsSlotCompExt b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftFsSlotCompExt, compOpW]
      rw [exprOpW_liftFsExprExt l, compOpW_liftFsSlotCompExt p, exprOpW_liftFsExprExt mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftFsSlotCompExt, compOpW]
      rw [exprOpW_liftFsExprExt l, exprOpW_liftFsExprExt z, compOpW_liftFsSlotCompExt f]

private theorem compSmallCtrlNodes_liftFsSlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compSmallCtrlNodes (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compSmallCtrlNodes c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftFsSlotCompExt, compSmallCtrlNodes]
      rw [compSmallCtrlNodes_liftFsSlotCompExt c, compSmallCtrlNodes_liftFsSlotCompExt k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftFsSlotCompExt, compSmallCtrlNodes]
      rw [compSmallCtrlNodes_liftFsSlotCompExt b]

private theorem compLoopCtrlNodes_liftFsSlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compLoopCtrlNodes (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compLoopCtrlNodes c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftFsSlotCompExt, compLoopCtrlNodes]
      rw [compLoopCtrlNodes_liftFsSlotCompExt c, compLoopCtrlNodes_liftFsSlotCompExt k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftFsSlotCompExt, compLoopCtrlNodes]
      rw [compLoopCtrlNodes_liftFsSlotCompExt b]

private theorem compVarCount_liftFsSlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compVarCount (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compVarCount c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprVarCount_liftFsExprExt e
  | _, _, .bind c k => by
      dsimp only [liftFsSlotCompExt, compVarCount]
      rw [compVarCount_liftFsSlotCompExt c, compVarCount_liftFsSlotCompExt k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftFsSlotCompExt, compVarCount]
      rw [exprVarCount_liftFsExprExt b, compVarCount_liftFsSlotCompExt c, compVarCount_liftFsSlotCompExt d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftFsSlotCompExt, compVarCount]
      rw [exprVarCount_liftFsExprExt e, compVarCount_liftFsSlotCompExt b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftFsSlotCompExt, compVarCount]
      rw [exprVarCount_liftFsExprExt l, compVarCount_liftFsSlotCompExt p, exprVarCount_liftFsExprExt mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftFsSlotCompExt, compVarCount]
      rw [exprVarCount_liftFsExprExt l, exprVarCount_liftFsExprExt z, compVarCount_liftFsSlotCompExt f]

private theorem compQWeight_liftFsSlotCompExt (w : OTCCATag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compQWeight w (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compQWeight w c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftFsSlotCompExt, compQWeight]
      rw [compQWeight_liftFsSlotCompExt w c, compQWeight_liftFsSlotCompExt w k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftFsSlotCompExt, compQWeight]; rw [compQWeight_liftFsSlotCompExt w b]

private theorem compSmallCtrlNodes_liftStaticC {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      compSmallCtrlNodes (liftStaticC c) = compSmallCtrlNodes c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftStaticC, compSmallCtrlNodes]
      rw [compSmallCtrlNodes_liftStaticC c, compSmallCtrlNodes_liftStaticC k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftStaticC, compSmallCtrlNodes]; rw [compSmallCtrlNodes_liftStaticC b]

private theorem compLoopCtrlNodes_liftStaticC {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      compLoopCtrlNodes (liftStaticC c) = compLoopCtrlNodes c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftStaticC, compLoopCtrlNodes]
      rw [compLoopCtrlNodes_liftStaticC c, compLoopCtrlNodes_liftStaticC k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftStaticC, compLoopCtrlNodes]; rw [compLoopCtrlNodes_liftStaticC b]



private theorem compQWeight_liftStaticC {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (w : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      compQWeight w (liftStaticC c) = compQWeight w c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftStaticC, compQWeight]
      rw [compQWeight_liftStaticC w c, compQWeight_liftStaticC w k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftStaticC, compQWeight]; rw [compQWeight_liftStaticC w b]

private theorem compQWeight_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compQWeight w (c.renameM ρ) = compQWeight w c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ρ, .bind c k | _, _, _, ρ, .ite _ c k | _, _, _, ρ, .caseOpt _ c k
  | _, _, _, ρ, .caseSum _ c k => by
      dsimp only [Comp.renameM, compQWeight]
      rw [compQWeight_renameM w _ c, compQWeight_renameM w _ k]
  | _, _, _, ρ, .iter _ _ b | _, _, _, ρ, .findM _ _ b | _, _, _, ρ, .anyM _ _ b
  | _, _, _, ρ, .mapM _ _ b | _, _, _, ρ, .consumeFirstM _ _ b _ | _, _, _, ρ, .foldM _ _ _ b => by
      dsimp only [Comp.renameM, compQWeight]; rw [compQWeight_renameM w _ b]

private theorem compQWeight_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (w : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compQWeight w (compilePureComp M c) =
        compSQWeight (fun s => compQWeight w (M.sampMacro s))
          (fun g => compQWeight w (M.queryMacro g)) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureComp, compQWeight, compSQWeight, compWkTop1]
      rw [compQWeight_renameM, Nat.zero_add]
  | _, _, .query g _ => by
      dsimp only [compilePureComp, compQWeight, compSQWeight, compWkTop1]
      rw [compQWeight_renameM, Nat.zero_add]
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compilePureComp, compQWeight, compSQWeight]
      rw [compQWeight_compilePureComp M w c, compQWeight_compilePureComp M w k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureComp, compQWeight, compSQWeight]
      rw [compQWeight_compilePureComp M w b]

private theorem compSmallCtrlNodes_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compSmallCtrlNodes (compilePureComp M c) =
        compSmallCtrlNodes c +
          compSQWeight (fun s => compSmallCtrlNodes (M.sampMacro s) + 1)
            (fun g => compSmallCtrlNodes (M.queryMacro g) + 1) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureComp, compSmallCtrlNodes, compSQWeight, compWkTop1]
      rw [compSmallCtrlNodes_renameM]; omega
  | _, _, .query g _ => by
      dsimp only [compilePureComp, compSmallCtrlNodes, compSQWeight, compWkTop1]
      rw [compSmallCtrlNodes_renameM]; omega
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compilePureComp, compSmallCtrlNodes, compSQWeight]
      rw [compSmallCtrlNodes_compilePureComp M c, compSmallCtrlNodes_compilePureComp M k]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureComp, compSmallCtrlNodes, compSQWeight]
      rw [compSmallCtrlNodes_compilePureComp M b]

private theorem compLoopCtrlNodes_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compLoopCtrlNodes (compilePureComp M c) =
        compLoopCtrlNodes c +
          compSQWeight (fun s => compLoopCtrlNodes (M.sampMacro s))
            (fun g => compLoopCtrlNodes (M.queryMacro g)) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureComp, compLoopCtrlNodes, compSQWeight, compWkTop1]
      rw [compLoopCtrlNodes_renameM]
  | _, _, .query g _ => by
      dsimp only [compilePureComp, compLoopCtrlNodes, compSQWeight, compWkTop1]
      rw [compLoopCtrlNodes_renameM]
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compilePureComp, compLoopCtrlNodes, compSQWeight]
      rw [compLoopCtrlNodes_compilePureComp M c, compLoopCtrlNodes_compilePureComp M k]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureComp, compLoopCtrlNodes, compSQWeight]
      rw [compLoopCtrlNodes_compilePureComp M b]; omega

private theorem exprVarCount_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprVarCount (compilePureExpr M e) =
        exprVarCount e + exprOpW (fun o => exprVarCount (M.opMacro o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      dsimp only [compilePureExpr, exprVarCount, exprOpW,
        Computational.Proofs.ReductionDsl.FsAtomicOps.exprWkTop1]
      rw [exprVarCount_renameM, exprVarCount_compilePureExpr M a]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprVarCount_compilePureExpr M a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [compilePureExpr, exprVarCount, exprOpW]
      rw [exprVarCount_compilePureExpr M a, exprVarCount_compilePureExpr M b]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [compilePureExpr, exprVarCount, exprOpW]
      rw [exprVarCount_compilePureExpr M a, exprVarCount_compilePureExpr M b,
        exprVarCount_compilePureExpr M c]; omega

private theorem compVarCount_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compVarCount (compilePureComp M c) =
        compVarCount c + compOpW (fun o => exprVarCount (M.opMacro o)) c +
          compSQWeight (fun s => compVarCount (M.sampMacro s))
            (fun g => compVarCount (M.queryMacro g)) c
  | _, _, .ret e => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureExpr]; omega
  | _, _, .sample s e => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight, compWkTop1]
      rw [compVarCount_renameM, exprVarCount_compilePureExpr]
  | _, _, .query g e => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight, compWkTop1]
      rw [compVarCount_renameM, exprVarCount_compilePureExpr]
  | _, _, .bind c k => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [compVarCount_compilePureComp M c, compVarCount_compilePureComp M k]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureExpr, compVarCount_compilePureComp M c,
        compVarCount_compilePureComp M d]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureExpr, compVarCount_compilePureComp M b]; omega
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureExpr, compVarCount_compilePureComp M p,
        exprVarCount_compilePureExpr]; omega
  | _, _, .foldM _ l z f => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureExpr, exprVarCount_compilePureExpr,
        compVarCount_compilePureComp M f]; omega

private theorem compQWeight_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (w : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compQWeight w (compilePureAuxComp M c) =
        compSQWeight (fun s => compQWeight w (M.sampMacro s))
          (fun g => compQWeight w (M.queryMacro g)) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight,
        Computational.Proofs.ReductionDsl.MacroLift.callMacroAux]
      rw [compQWeight_renameM, Nat.zero_add]
  | _, _, .query g _ => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight,
        Computational.Proofs.ReductionDsl.MacroLift.callMacroAux]
      rw [compQWeight_renameM, Nat.zero_add]
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight]
      rw [compQWeight_compilePureAuxComp M w c, compQWeight_compilePureAuxComp M w k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight]
      rw [compQWeight_compilePureAuxComp M w b]

private theorem compQWeight_compilePureAuxComp_fsMulti [SampleableType Pt]
    (idOf : Party → IdentityKey) (qep qR B0 : ℕ) (w : FSHdrTag → ℕ) :
    ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ t),
      compQWeight w (compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) c) =
        compQWeight w c := by
  intro Γ t c
  refine (compQWeight_compilePureAuxComp
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) w c).trans ?_
  have hS : ∀ s, compQWeight w ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0
      ($ᵗ (BitVec 256))).sampMacro s) = 0 := fun s => by cases s <;> rfl
  have hQ : ∀ g, compQWeight w ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0
      ($ᵗ (BitVec 256))).queryMacro g) = w g := fun g => by cases g <;> rfl
  have hEq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ' t'),
      compSQWeight (fun s => compQWeight w ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam
          qep qR B0 ($ᵗ (BitVec 256))).sampMacro s))
        (fun g => compQWeight w ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam
          qep qR B0 ($ᵗ (BitVec 256))).queryMacro g)) c' = compQWeight w c' := by
    intro Γ' t' c'
    induction c' with
    | ret _ => rfl
    | sample s _ => exact hS s
    | query g _ => exact hQ g
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [compSQWeight, compQWeight]; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
        dsimp only [compSQWeight, compQWeight]; exact ih
  exact hEq c

private theorem compOpW_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW₂ : O₂.Op → ℕ)
    (opW₁ : O₁.Op → ℕ) (sW : I₁.smp.Samp → ℕ) (qW : I₁.Tag → ℕ)
    (hOp : ∀ o, exprOpW opW₂ (M.opMacro o) ≤ opW₁ o)
    (hS : ∀ s, compOpW opW₂ (M.sampMacro s) ≤ sW s)
    (hQ : ∀ g, compOpW opW₂ (M.queryMacro g) ≤ qW g) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compOpW opW₂ (compilePureComp M c) ≤ compOpW opW₁ c + compSQWeight sW qW c := by
  have hE : ∀ {Γ t} (e : Expr O₁ Γ t), exprOpW opW₂ (compilePureExpr M e) ≤ exprOpW opW₁ e := by
    intro Γ t e
    induction e with
    | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
    | op o a ih =>
        dsimp only [compilePureExpr, exprOpW,
          Computational.Proofs.ReductionDsl.FsAtomicOps.exprWkTop1]
        rw [exprOpW_renameM]; have := hOp o; omega
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
    | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
    | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
    | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
    | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
    | letE _ _ ih1 ih2 => dsimp only [compilePureExpr, exprOpW]; omega
    | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
    | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
        dsimp only [compilePureExpr, exprOpW]; omega
  intro Γ t c
  induction c with
  | ret e => exact (hE e).trans (Nat.le_add_right _ _)
  | sample s e =>
      dsimp only [compilePureComp, compOpW, compSQWeight, compWkTop1]
      rw [compOpW_renameM]; have := hE e; have := hS s; omega
  | query g e =>
      dsimp only [compilePureComp, compOpW, compSQWeight, compWkTop1]
      rw [compOpW_renameM]; have := hE e; have := hQ g; omega
  | bind _ _ ih1 ih2 => dsimp only [compilePureComp, compOpW, compSQWeight]; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      have := hE b; dsimp only [compilePureComp, compOpW, compSQWeight]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have := hE e; dsimp only [compilePureComp, compOpW, compSQWeight]; omega
  | consumeFirstM _ l _ mk ih =>
      have := hE l; have := hE mk; dsimp only [compilePureComp, compOpW, compSQWeight]; omega
  | foldM _ l z _ ih =>
      have := hE l; have := hE z; dsimp only [compilePureComp, compOpW, compSQWeight]; omega

private theorem compOps_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (P : O₂.Op → Prop)
    (hOp : ∀ o, ExprOps P (M.opMacro o))
    (hS : ∀ s, CompOps P (M.sampMacro s))
    (hQ : ∀ g, CompOps P (M.queryMacro g)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t), CompOps P (compilePureComp M c) := by
  have hE : ∀ {Γ t} (e : Expr O₁ Γ t), ExprOps P (compilePureExpr M e) := by
    intro Γ t e
    induction e with
    | var _ | unit | bool _ | nat _ | none | nil => trivial
    | op o a ih =>
        exact ⟨ih, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM
          (M.opMacro o) _).2 (hOp o)⟩
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
    | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
    | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
    | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
    | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
    | letE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
    | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
    | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  intro Γ t c
  induction c with
  | ret e => exact hE e
  | sample s e =>
      exact ⟨hE e, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM
        (M.sampMacro s) _).2 (hS s)⟩
  | query g e =>
      exact ⟨hE e, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM
        (M.queryMacro g) _).2 (hQ g)⟩
  | bind _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 => exact ⟨hE b, ih1, ih2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih => exact ⟨hE e, ih⟩
  | consumeFirstM _ l _ mk ih => exact ⟨hE l, ih, hE mk⟩
  | foldM _ l z _ ih => exact ⟨hE l, hE z, ih⟩

end ExtHelpers

/-! ## §2. Sharp Macro Caps for `hybOpMacroExt`, `swOpMacroExt`, and `sampleIdeal`/`sampleMsgKey` -/

section SharpFsMacros

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

private def fsSmallHmacBad : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inr (.inr (.hmacSha256Op w)) => if w.1 < 2 ^ 32 then 0 else 1
  | _ => 0

private def fsSmallHmacBadExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsSmallHmacBad o
  | .inr _ => 0

private theorem compOps_fsSmallHmac_of_zero {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t)
    (h : Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec I
          (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) c ≤ 0) :
    CompOps fsSmallHmacOp c :=
  TightAdviceAstBridge.compOps_of_opW_zero (I := I)
    (fun o ho => by
      rcases o with _ | (⟨⟩ | s)
      · trivial
      · trivial
      · cases s with
        | hmacSha256Op w_tag =>
            dsimp only [fsSmallHmacBad] at ho
            split_ifs at ho with hlt
            exact hlt
        | _ => trivial) h

private theorem exprOps_fsSmallHmacExt_of_zero {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t)
    (h : Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e ≤ 0) :
    ExprOps fsSmallHmacOpExt e :=
  TightAdviceAstBridge.exprOps_of_opW_zero (I := coinOnlyBaseIface ℓ Pt)
    (fun o ho => by
      rcases o with (p | (⟨⟩ | s)) | _
      · trivial
      · trivial
      · cases s with
        | hmacSha256Op w_tag =>
            dsimp only [fsSmallHmacBadExt, fsSmallHmacBad] at ho
            split_ifs at ho with hlt
            exact hlt
        | _ => trivial
      · trivial) h

private theorem astExprM_liftStaticE_fsW
    ⦃Γ : List (Ty (atomicSig ℓ Pt))⦄ ⦃t : Ty (atomicSig ℓ Pt)⦄
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsOpWSExt ℓ (Pt := Pt) (C := C) (encT := encT)))
        (liftStaticE e) =
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsOpWS ℓ (Pt := Pt) (C := C) (encT := encT))) e := by
  rw [← TightAdviceAstBridge.exprOpW_eq_ast, ← TightAdviceAstBridge.exprOpW_eq_ast]
  exact exprOpW_liftStaticE (fsOpWSExt ℓ) e

private theorem astExprM_liftStaticE_fsV
    ⦃Γ : List (Ty (atomicSig ℓ Pt))⦄ ⦃t : Ty (atomicSig ℓ Pt)⦄
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec
          (atomicSig ℓ Pt) (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt))
        (liftStaticE e) =
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec
          (atomicSig ℓ Pt) (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)) e := by
  rw [← TightAdviceAstBridge.exprVarCount_eq_ast, ← TightAdviceAstBridge.exprVarCount_eq_ast]
  exact exprVarCount_liftStaticE e

private theorem astExprM_liftStaticE_fsBad
    ⦃Γ : List (Ty (atomicSig ℓ Pt))⦄ ⦃t : Ty (atomicSig ℓ Pt)⦄
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
        (liftStaticE e) =
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e := by
  rw [← TightAdviceAstBridge.exprOpW_eq_ast, ← TightAdviceAstBridge.exprOpW_eq_ast]
  exact exprOpW_liftStaticE fsSmallHmacBadExt e

private theorem rMacro_lPubOf {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) (hH : ExprOps fsSmallHmacOp cV) :
    macroExprLen fsOpWLenS (lPubOfExpr ℓ Pt C encT cV) ≤ macroExprLen fsOpWLenS cV + 1800 ∧
    exprOpW (fsOpWS ℓ) (lPubOfExpr ℓ Pt C encT cV) ≤ exprOpW (fsOpWS ℓ) cV + 7200 ∧
    ExprOps fsSmallHmacOp (lPubOfExpr ℓ Pt C encT cV) := by
  refine ⟨?_, ?_, ⟨hH, ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩⟩
  · simp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, macroExprLen,
      fsOpWLenS, pureOpLenTight, isCompMFTbl0Op, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, exprOpW,
      fsOpWS, pureOpWTight]; omega

private theorem rMacro_sampleIdeal (hℓ : ℓ < 10 ^ 6)
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsL : ∀ {Γ} (b : AtomicBaseUnif),
      macroCompLen fsOpWLenS (fun _ => 212) (fun _ => 212) (sampU (Γ := Γ) b) ≤ 225)
    (hsW : ∀ {Γ} (b : AtomicBaseUnif), compOpW (fsOpWS ℓ) (sampU (Γ := Γ) b) = 0)
    (hsH : ∀ {Γ} (b : AtomicBaseUnif), CompOps fsSmallHmacOp (sampU (Γ := Γ) b)) :
    macroCompLen fsOpWLenS (fun _ => 212) (fun _ => 212) (sampleIdealComp ℓ Pt C encT sampU) ≤ 5800 ∧
    compOpW (fsOpWS ℓ) (sampleIdealComp ℓ Pt C encT sampU) ≤ 34000 ∧
    CompOps fsSmallHmacOp (sampleIdealComp ℓ Pt C encT sampU) := by
  have hnb : CryptoGames.CBC.nBlocks ℓ < 2 ^ 20 := by unfold CryptoGames.CBC.nBlocks; omega
  have hbnb : bits (CryptoGames.CBC.nBlocks ℓ) ≤ 20 := bits_le_of_lt_two_pow (by decide) hnb
  have hsL1 :
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec I fsOpWLenS
          (fun _ => 212) (fun _ => 212)) (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 225 := by
    rw [← TightAdviceAstBridge.macroCompLen_eq_ast]; exact hsL .bv128
  have hsW1 :
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec I (fsOpWS ℓ))
        (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← TightAdviceAstBridge.compOpW_eq_ast]; exact (hsW .bv128).le
  have hBadOf :
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec I
          (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
        (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← TightAdviceAstBridge.compOpW_eq_ast]
    have hE : ∀ {Δ u} (e : Expr (atomicFsOps ℓ Pt C encT) Δ u),
        ExprOps fsSmallHmacOp e → exprOpW fsSmallHmacBad e = 0 := by
      intro Δ u e; induction e with
      | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
      | op o _ ih =>
          intro ⟨ho, ha⟩; dsimp only [exprOpW]; rw [ih ha, Nat.add_zero]
          rcases o with _ | (⟨⟩ | s)
          · rfl
          · rfl
          · cases s with
            | hmacSha256Op w_tag =>
                dsimp only [fsSmallHmacBad, fsSmallHmacOp] at ho ⊢
                simp only [ho, ↓reduceIte]
            | _ => rfl
      | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih
      | mulK _ _ ih | divK _ _ ih | modK _ _ ih => intro h; exact ih h
      | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
      | pair _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2
      | appendL _ _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2 | mapB _ _ _ i1 i2 =>
          intro ⟨h1, h2⟩; dsimp only [exprOpW]; rw [i1 h1, i2 h2]
      | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
      | tset _ _ _ i1 i2 i3 | foldrB _ _ _ _ i1 i2 i3 =>
          intro ⟨h1, h2, h3⟩; dsimp only [exprOpW]; rw [i1 h1, i2 h2, i3 h3]
    have hC : ∀ {Δ u} (c : Comp (atomicFsOps ℓ Pt C encT) I Δ u),
        CompOps fsSmallHmacOp c → compOpW fsSmallHmacBad c = 0 := by
      intro Δ u c; induction c with
      | ret e | sample _ e | query _ e => intro h; exact hE e h
      | bind _ _ i1 i2 => intro ⟨h1, h2⟩; dsimp only [compOpW]; rw [i1 h1, i2 h2]
      | ite e _ _ i1 i2 | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
          intro ⟨he, h1, h2⟩; dsimp only [compOpW]; rw [hE e he, i1 h1, i2 h2]
      | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 =>
          intro ⟨he, h1⟩; dsimp only [compOpW]; rw [hE e he, i1 h1]
      | consumeFirstM _ l _ mk i1 =>
          intro ⟨hl, h1, hm⟩; dsimp only [compOpW]; rw [hE l hl, i1 h1, hE mk hm]
      | foldM _ l z _ i1 =>
          intro ⟨hl, hz, h1⟩; dsimp only [compOpW]; rw [hE l hl, hE z hz, i1 h1]
    exact (hC (sampU .bv128) (hsH .bv128)).le
  refine ⟨?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.macroCompLen_eq_ast]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast]; auto_ast
  · exact compOps_fsSmallHmac_of_zero _ (by auto_ast)

private theorem rMacro_sampleMsgKey
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (sampU : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Δ (.base b.sort))
    (hsL : ∀ {Δ} (b : AtomicBaseUnif),
      macroCompLen fsOpWLenS (fun _ => 212) (fun _ => 212) (sampU (Δ := Δ) b) ≤ 225)
    (hsW : ∀ {Δ} (b : AtomicBaseUnif), compOpW (fsOpWS ℓ) (sampU (Δ := Δ) b) = 0)
    (hsH : ∀ {Δ} (b : AtomicBaseUnif), CompOps fsSmallHmacOp (sampU (Δ := Δ) b)) :
    macroCompLen fsOpWLenS (fun _ => 212) (fun _ => 212)
      (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) ≤ 820 ∧
    compOpW (fsOpWS ℓ) (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) = 0 ∧
    CompOps fsSmallHmacOp (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) := by
  have h1 := hsL (Δ := Γ) .bv256
  have h2 := hsL (Δ := .base AtomicBaseUnif.bv256.sort :: Γ) .bv128
  have h3 := hsL (Δ := .base AtomicBaseUnif.bv128.sort :: .base AtomicBaseUnif.bv256.sort :: Γ) .bv256
  refine ⟨?_, ?_, ⟨hsH _, hsH _, hsH _, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩
  · dsimp only [sampleMsgKeyComp, macroCompLen, macroExprLen]; omega
  · dsimp only [sampleMsgKeyComp, compOpW, exprOpW]; rw [hsW, hsW, hsW]

/-- Sharp `hybOpL` for `hybOpMacroExt` (direct `liftExprLen` using `sessSymTagLenSharp` + `ptEncPk = 200`). -/
private def hybOpLS :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 1400
  | .inr .enc => 4700
  | .inr .dec => 6350
  | .inr .saltOf => 50
  | .inr .eqAD => 1800
  | .inr .eqM => 200
  | .inr .eqC => 500
  | .inr .eqSalt => 50

private def hybOpWS :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 14000
  | .inr .enc => 12500
  | .inr .dec => 20000
  | .inr .saltOf => 0
  | .inr .eqAD => 500
  | .inr .eqM => 100
  | .inr .eqC => 300
  | .inr .eqSalt => 0

private def hybOpVarS :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 5
  | .inr .enc => 40
  | .inr .dec => 90
  | .inr .saltOf => 0
  | .inr .eqAD => 30
  | .inr .eqM => 5
  | .inr .eqC => 10
  | .inr .eqSalt => 0

/-- Sharp `swOpL` for `swOpMacroExt` (direct `liftExprLen` using `sessSymTagLenSharp` + `ptEncPk = 200`). -/
private def swOpLS :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inl .enc => 3800
  | .inl .dec => 5250
  | .inl .saltOf => 200
  | .inl .eqAD => 1950
  | .inl .eqM => 200
  | .inl .eqC => 500
  | .inl .eqSalt => 200
  | .inr (.inl .enc) => 4700
  | .inr (.inl .dec) => 6350
  | .inr (.inl .saltOf) => 200
  | .inr (.inl .eqAD) => 1950
  | .inr (.inl .eqM) => 200
  | .inr (.inl .eqC) => 500
  | .inr (.inl .eqSalt) => 200
  | .inr (.inr .idsOf) => 950
  | .inr (.inr .hdrOf) => 1000
  | .inr (.inr .eqHdr) => 1150
  | .inr (.inr .fitPlainOp) => 200

private def swOpWS :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inl .enc => 10500
  | .inl .dec => 18000
  | .inl .saltOf => 0
  | .inl .eqAD => 500
  | .inl .eqM => 100
  | .inl .eqC => 300
  | .inl .eqSalt => 100
  | .inr (.inl .enc) => 12500
  | .inr (.inl .dec) => 20000
  | .inr (.inl .saltOf) => 0
  | .inr (.inl .eqAD) => 500
  | .inr (.inl .eqM) => 100
  | .inr (.inl .eqC) => 300
  | .inr (.inl .eqSalt) => 100
  | .inr (.inr .idsOf) => 700
  | .inr (.inr .hdrOf) => 9000
  | .inr (.inr .eqHdr) => 600
  | .inr (.inr .fitPlainOp) => 65000

private theorem fsExt_tight_compLe_lift {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec
        (coinOnlyBaseIface ℓ Pt) (dynOpLen (fsOpLenS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
        (fun _ => 0) Empty.elim).CompLe
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec
        (coinOnlyBaseIface ℓ Pt)
        (TightAdviceAstBridge.liftOpCost (dynOpQTbl (fsTbl ℓ Pt pe C encT))
          (dynOpLen fsOpLenS) (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS))
        (fun _ => 0) Empty.elim) :=
  Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec_compLe_macroLenSpec (fun o => by
    rcases o with (p | (⟨⟩ | s)) | (isB | odd) <;>
      (dsimp only [TightAdviceAstBridge.liftOpCost, dynOpQTbl, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
        Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.symTbl,
        Option.map, Option.isSome, dynOpLen, fsOpLenS, dynOpQL, fsOpQLS]
       simp only [Bool.false_eq_true, ↓reduceDIte]; omega))

private theorem hybOpMacroExt_capsS [DecidableEq Pt] {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ (o : Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp),
      let e := hybOpMacroExt ℓ (Pt := Pt) C encT o
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
          (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) e + 6 ≤ hybOpLS o ∧
      exprOpW (dynOpW (fsOpWS ℓ)) e ≤ hybOpWS o ∧
      exprVarCount e ≤ hybOpVarS o ∧
      ExprOps fsSmallHmacOpExt e := by
  intro o
  have hTM := fsExt_tight_compLe_lift (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe
  have hW := astExprM_liftStaticE_fsW (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hV := astExprM_liftStaticE_fsV (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hBad := astExprM_liftStaticE_fsBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  refine ⟨?_, ?_, ?_, exprOps_fsSmallHmacExt_of_zero _ ?_⟩
  · rcases o with ⟨⟩ | o
    · dsimp only [hybOpLS]
      rw [TightAdviceAstBridge.liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0) Empty.elim Empty.elim]
      auto_ast
    · cases o <;>
        (dsimp only [hybOpLS]
         rw [TightAdviceAstBridge.liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0) Empty.elim Empty.elim]
         auto_ast)
  · rcases o with ⟨⟩ | o
    · dsimp only [hybOpWS]
      rw [← fsOpWSExt_eq_dynOpW, TightAdviceAstBridge.exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]
      auto_ast
    · cases o <;>
        (dsimp only [hybOpWS]
         rw [← fsOpWSExt_eq_dynOpW, TightAdviceAstBridge.exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]
         auto_ast)
  · rcases o with ⟨⟩ | o
    · dsimp only [hybOpVarS]
      rw [TightAdviceAstBridge.exprVarCount_eq_ast (coinOnlyBaseIface ℓ Pt)]
      auto_ast
    · cases o <;>
        (dsimp only [hybOpVarS]
         rw [TightAdviceAstBridge.exprVarCount_eq_ast (coinOnlyBaseIface ℓ Pt)]
         auto_ast)
  · rcases o with ⟨⟩ | o
    · auto_ast
    · cases o <;> auto_ast

private theorem swOpMacroExt_capsS [DecidableEq Pt] (hℓ : ℓ < 10 ^ 6) {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ (o : Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
          Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)),
      let e := swOpMacroExt ℓ (Pt := Pt) C encT o
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
          (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) e + 6 ≤ swOpLS o ∧
      exprOpW (dynOpW (fsOpWS ℓ)) e ≤ swOpWS o ∧
      ExprOps fsSmallHmacOpExt e := by
  intro o
  have hTM := fsExt_tight_compLe_lift (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe
  have hW := astExprM_liftStaticE_fsW (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hBad := astExprM_liftStaticE_fsBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  refine ⟨?_, ?_, exprOps_fsSmallHmacExt_of_zero _ ?_⟩
  · rcases o with o | o | o <;> cases o <;>
      (dsimp only [swOpLS]
       rw [TightAdviceAstBridge.liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0) Empty.elim Empty.elim]
       auto_ast)
  · rcases o with o | o | o <;> cases o <;>
      (dsimp only [swOpWS]
       rw [← fsOpWSExt_eq_dynOpW, TightAdviceAstBridge.exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]
       auto_ast)
  · rcases o with o | o | o <;> cases o <;> auto_ast

end SharpFsMacros

/-! ## §3. Sharp Source Bounds on `slotSaltEncC`, `slotSaltDecC`, and `HybridCosted` Step Bodies -/

section SourceBodies

variable {CK MK AD M C : Type}
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  [SampleableType MK] [SampleableType CK]
  (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C)
  (G : ℕ → PRGScheme CK (CK × MK))

private abbrev HOps :=
  ReductionDsl.Ops.sum
    (prgOps (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)
      (Ty.prod Ty.nat (Ty.base CryptoGames.FSAEAD.Costed.FSort.ss))
      (Ty.prod (Ty.base CryptoGames.FSAEAD.Costed.FSort.ss)
        (Ty.base CryptoGames.FSAEAD.Costed.FSort.rs))
      (fun pw => PRGScheme.gen (G (Prod.fst pw)) (Prod.snd pw)) 1)
    (otccaOps (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)
      (Ty.base CryptoGames.FSAEAD.Costed.FSort.rs)
      (Ty.prod Ty.nat (Ty.base CryptoGames.FSAEAD.Costed.FSort.ad))
      (Ty.base CryptoGames.FSAEAD.Costed.FSort.ad)
      (Ty.base CryptoGames.FSAEAD.Costed.FSort.msg)
      (Ty.base CryptoGames.FSAEAD.Costed.FSort.ct) ae 1 Ty.unit (fun _ => ()))
private abbrev HT (CK MK AD M C : Type) :=
  Ty (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)

private theorem rHyb_genUpTo_caps
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW : I₀.Tag → ℕ}
    (hs230 : ∀ b, sL (.inr (.base b)) ≤ 230) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    {Γ : List (HT CK MK AD M C)} (maxSkip jPos : ℕ) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos
    macroCompLen hybOpLS sL qL c ≤ 7800 ∧
    compOpW hybOpWS c + compSQWeight sW qW c ≤ 30000 ∧
    (∀ qW1, compQWeight qW1 c = 0) ∧
    compSmallCtrlNodes c + compSQWeight (fun _ => 1) (fun _ => 1) c ≤ 30 ∧
    compLoopCtrlNodes c ≤ 2 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 60 := by
  have h1 := hs230 false; have h2 := hs230 true
  have hw1 := hsW0 false; have hw2 := hsW0 true
  refine ⟨?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) hybOpLS sL qL]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sW qW]; auto_ast
  · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]; auto_ast

omit [SampleableType MK] [SampleableType CK] in
private theorem rHyb_decIdx_caps
    {ι : Type} {T : OracleSpec ι} {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : I.smp.Samp → ℕ} {qL qW qSC qW1 : I.Tag → ℕ} {qStep : ℕ} {Γ : List (HT CK MK AD M C)}
    (mSlot : ℕ)
    (specialDec : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps ae G) I Δ (.opt (.base .msg))))
    (hSpec : ∀ sDec, specialDec = some sDec →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        macroCompLen hybOpLS sL qL (sDec e) ≤ macroExprLen hybOpLS e + 250 ∧
        compOpW hybOpWS (sDec e) + compSQWeight sW qW (sDec e) ≤ exprOpW hybOpWS e ∧
        compQWeight qW1 (sDec e) ≤ qStep ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSC qSC (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I) (Γ := Γ) ae G 1 1 mSlot specialDec
    macroCompLen hybOpLS sL qL c ≤ 9000 ∧
    compOpW hybOpWS c + compSQWeight sW qW c ≤ 21000 ∧
    compQWeight qW1 c ≤ qStep ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 15 ∧
    compLoopCtrlNodes c = 0 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 160 := by
  cases hsp : specialDec with
  | none =>
      refine ⟨?_, ?_, Nat.zero_le qStep, ?_, rfl, ?_⟩
      · rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) hybOpLS sL qL]; auto_ast
      · rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sW qW]; auto_ast
      · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC]; auto_ast
      · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]; auto_ast
  | some sDec =>
      let dTy : HT CK MK AD M C :=
        .prod (.prod (.opt (.base .msg)) (.prod .nat (.prod (.base .ad) (.base .ct))))
          CryptoGames.FSAEAD.Thm5.Costed.hsTy
      obtain ⟨hls, hws, hqs, hscs, hlcs, hvs⟩ := hSpec sDec hsp (Δ := dTy :: Γ)
        (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
          (.snd (.snd (.snd (.fst .v0)))))
      have hls : macroCompLen hybOpLS sL qL
          (sDec (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
            (.snd (.snd (.snd (.fst .v0)))))) ≤ 583 := hls.trans (by dsimp only [Expr.v0, macroExprLen]; omega)
      have hws : compOpW hybOpWS
          (sDec (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
            (.snd (.snd (.snd (.fst .v0)))))) +
          compSQWeight sW qW
          (sDec (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
            (.snd (.snd (.snd (.fst .v0)))))) ≤ 0 := hws.trans (by dsimp only [Expr.v0, exprOpW]; omega)
      have hvs : compVarCount
          (sDec (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
            (.snd (.snd (.snd (.fst .v0)))))) +
          compOpW hybOpVarS
          (sDec (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
            (.snd (.snd (.snd (.fst .v0)))))) ≤ 8 := hvs.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
      rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) hybOpLS sL qL] at hls
      rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sW qW,
        TightAdviceAstBridge.astCompM_addSpec] at hws
      rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) qW1] at hqs
      rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
        TightAdviceAstBridge.astCompM_addSpec] at hscs
      rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)] at hlcs
      rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
        TightAdviceAstBridge.astCompM_addSpec] at hvs
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) hybOpLS sL qL]; auto_ast
      · rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sW qW,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
      · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) qW1]; auto_ast
      · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
      · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
      · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast

omit [SampleableType MK] [SampleableType CK] in
private theorem rHyb_encIdx_caps
    {ι : Type} {T : OracleSpec ι} {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : I.smp.Samp → ℕ} {qL qW qSC : I.Tag → ℕ} {Γ : List (HT CK MK AD M C)}
    (mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) I Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
      macroCompLen hybOpLS sL qL (sampleIdeal e) ≤ macroExprLen hybOpLS e + 6000 ∧
      compOpW hybOpWS (sampleIdeal e) + compSQWeight sW qW (sampleIdeal e) ≤ exprOpW hybOpWS e + 34000 ∧
      compQWeight (fun _ => 1) (sampleIdeal e) = 0 ∧
      compSmallCtrlNodes (sampleIdeal e) + compSQWeight sSC qSC (sampleIdeal e) ≤ 11 ∧
      compLoopCtrlNodes (sampleIdeal e) = 0 ∧
      compVarCount (sampleIdeal e) + compOpW hybOpVarS (sampleIdeal e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20)
    (specialEnc : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
        Comp (HOps ae G) I Δ (.base .ct)))
    (hSpec : ∀ sEnc, specialEnc = some sEnc →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        macroCompLen hybOpLS sL qL (sEnc e) ≤ 2 * macroExprLen hybOpLS e + 6400 ∧
        compOpW hybOpWS (sEnc e) + compSQWeight sW qW (sEnc e) ≤ 2 * exprOpW hybOpWS e + 34000 ∧
        compQWeight (fun _ => 1) (sEnc e) ≤ 1 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight sSC qSC (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Γ) ae G 1 1 mSlot sampleIdeal specialEnc
    macroCompLen hybOpLS sL qL c ≤ 26000 ∧
    compOpW hybOpWS c + compSQWeight sW qW c ≤ 120000 ∧
    compQWeight (fun _ => 1) c ≤ 1 ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 45 ∧
    compLoopCtrlNodes c = 0 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 180 := by
  let eTy : HT CK MK AD M C := .prod (.prod .nat (.prod (.base .ad) (.base .msg))) CryptoGames.FSAEAD.Thm5.Costed.hsTy
  obtain ⟨hli1, hwi1, hqi1, hsci1, hlci1, hvi1⟩ := hId (Δ := eTy :: Γ)
    (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
  have hli1 : macroCompLen hybOpLS sL qL
      (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) ≤ 6212 :=
    hli1.trans (by dsimp only [Expr.v0, macroExprLen]; omega)
  have hwi1 : compOpW hybOpWS (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) +
      compSQWeight sW qW (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) ≤ 34000 :=
    hwi1.trans (by dsimp only [Expr.v0, exprOpW]; omega)
  have hvi1 : compVarCount (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) +
      compOpW hybOpVarS (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) ≤ 22 :=
    hvi1.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
  rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) hybOpLS sL qL] at hli1
  rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sW qW,
    TightAdviceAstBridge.astCompM_addSpec] at hwi1
  rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G)] at hqi1
  rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
    TightAdviceAstBridge.astCompM_addSpec] at hsci1
  rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)] at hlci1
  rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
    TightAdviceAstBridge.astCompM_addSpec] at hvi1
  cases hsp : specialEnc with
  | none =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) hybOpLS sL qL]; auto_ast
      · rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sW qW,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
      · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G)]; auto_ast
      · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
      · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
      · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  | some sEnc =>
      obtain ⟨hls, hws, hqs, hscs, hlcs, hvs⟩ := hSpec sEnc hsp (Δ := eTy :: Γ)
        (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))
      have hls : macroCompLen hybOpLS sL qL
          (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) ≤ 7066 :=
        hls.trans (by dsimp only [Expr.v0, macroExprLen]; omega)
      have hws : compOpW hybOpWS
          (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) +
          compSQWeight sW qW
          (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) ≤ 34000 :=
        hws.trans (by dsimp only [Expr.v0, exprOpW]; omega)
      have hvs : compVarCount
          (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) +
          compOpW hybOpVarS
          (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) ≤ 36 :=
        hvs.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
      rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) hybOpLS sL qL] at hls
      rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sW qW,
        TightAdviceAstBridge.astCompM_addSpec] at hws
      rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G)] at hqs
      rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
        TightAdviceAstBridge.astCompM_addSpec] at hscs
      rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)] at hlcs
      rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
        TightAdviceAstBridge.astCompM_addSpec] at hvs
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) hybOpLS sL qL]; auto_ast
      · rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sW qW,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
      · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G)]; auto_ast
      · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
      · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
      · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast

private theorem hyb_genUpTo_ast
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC : I₀.Tag → ℕ} (qW1 : I₀.Tag → ℕ)
    (hs230 : ∀ b, sL (.inr (.base b)) ≤ 230) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2) (maxSkip jPos : ℕ) :
    let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec (O := HOps ae G) I' hybOpLS sL qL)
        (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) ≤ 7800) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I' hybOpWS)
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I' sW qW))
        (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) ≤ 30000) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.qWeightSpec (O := HOps ae G) I' qW1)
        (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) = 0) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.smallCtrlSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I' sSC qSC))
        (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) ≤ 30) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.loopCtrlSpec _ (HOps ae G) I')
        (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) ≤ 2) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I' hybOpVarS))
        (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) ≤ 60) := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have h1 := hsSC1 false; have h2 := hsSC1 true
  refine ⟨fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_⟩
  · rw [← TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) (I := I') hybOpLS sL qL]
    exact (rHyb_genUpTo_caps ae G (sL := sL) (sW := sW) (qL := qL) (qW := qW) hs230 hsW0 (Γ := Δ) maxSkip jPos).1
  · rw [← TightAdviceAstBridge.astCompM_addSpec,
      ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS,
      ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW]
    exact (rHyb_genUpTo_caps ae G (sL := sL) (sW := sW) (qL := qL) (qW := qW) hs230 hsW0 (Γ := Δ) maxSkip jPos).2.1
  · rw [← TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW1]
    exact (rHyb_genUpTo_caps ae G (sL := sL) (sW := sW) (qL := qL) (qW := qW) hs230 hsW0 (Γ := Δ) maxSkip jPos).2.2.1 qW1
  · rw [← TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [← TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]
    exact (rHyb_genUpTo_caps ae G (sL := sL) (sW := sW) (qL := qL) (qW := qW) hs230 hsW0 (Γ := Δ) maxSkip jPos).2.2.2.2.1
  · rw [← TightAdviceAstBridge.astCompM_addSpec,
      ← TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]
    exact (rHyb_genUpTo_caps ae G (sL := sL) (sW := sW) (qL := qL) (qW := qW) hs230 hsW0 (Γ := Δ) maxSkip jPos).2.2.2.2.2

private theorem rHyb_receive_caps
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC qW1 : I₀.Tag → ℕ} {qStep : ℕ}
    (hs230 : ∀ b, sL (.inr (.base b)) ≤ 230) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2)
    {Γ : List (HT CK MK AD M C)} (maxSkip jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : ∀ sDec, specialDec = some sDec →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        macroCompLen hybOpLS sL qL (sDec e) ≤ macroExprLen hybOpLS e + 250 ∧
        compOpW hybOpWS (sDec e) + compSQWeight sW qW (sDec e) ≤ exprOpW hybOpWS e ∧
        compQWeight (I := I₀.withSamp _) qW1 (sDec e) ≤ qStep ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSC qSC (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot la specialDec
    (bits maxSkip ≤ 200 → bits (maxSkip + 1) ≤ 200 → bits jPos ≤ 200 → bits mSlot ≤ 200 →
      macroCompLen hybOpLS sL qL c ≤ 32500) ∧
    compOpW hybOpWS c + compSQWeight sW qW c ≤ 85000 ∧
    compQWeight (I := I₀.withSamp _) qW1 c ≤ 2 * qStep ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 90 ∧
    compLoopCtrlNodes c ≤ 4 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 500 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  obtain ⟨hlg, hwg, hqg, hscg, hlcg, hvg⟩ := hyb_genUpTo_ast ae G (I₀ := I₀)
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) qW1 hs230 hsW0 hsSC1 maxSkip jPos
  have hD : ∀ {Δ : List (HT CK MK AD M C)}, _ := fun {Δ} =>
    rHyb_decIdx_caps ae G (I := I') (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW)
      (qSC := qSC) (qW1 := qW1) (qStep := qStep) (Γ := Δ) mSlot specialDec hSpecD
  have hld : ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec (O := HOps ae G) I' hybOpLS sL qL)
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I') (Γ := Δ) ae G 1 1 mSlot specialDec) ≤ 9000 := fun ⦃Δ⦄ => by
    rw [← TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) (I := I') hybOpLS sL qL]; exact (hD (Δ := Δ)).1
  have hwd : ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I' hybOpWS)
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I' sW qW))
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I') (Γ := Δ) ae G 1 1 mSlot specialDec) ≤ 21000 := fun ⦃Δ⦄ => by
    rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS,
      ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW]; exact (hD (Δ := Δ)).2.1
  have hqd : ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.qWeightSpec (O := HOps ae G) I' qW1)
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I') (Γ := Δ) ae G 1 1 mSlot specialDec) ≤ qStep := fun ⦃Δ⦄ => by
    rw [← TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW1]; exact (hD (Δ := Δ)).2.2.1
  have hscd : ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.smallCtrlSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I' sSC qSC))
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I') (Γ := Δ) ae G 1 1 mSlot specialDec) ≤ 15 := fun ⦃Δ⦄ => by
    rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC]; exact (hD (Δ := Δ)).2.2.2.1
  have hlcd : ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.loopCtrlSpec _ (HOps ae G) I')
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I') (Γ := Δ) ae G 1 1 mSlot specialDec) = 0 := fun ⦃Δ⦄ => by
    rw [← TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; exact (hD (Δ := Δ)).2.2.2.2.1
  have hvd : ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I' hybOpVarS))
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I') (Γ := Δ) ae G 1 1 mSlot specialDec) ≤ 160 := fun ⦃Δ⦄ => by
    rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]; exact (hD (Δ := Δ)).2.2.2.2.2
  refine ⟨fun hbM hbM1 hbJ hbSl => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases la <;> (rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) (I := I') hybOpLS sL qL]; auto_ast)
  · cases la <;> (rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS,
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast)
  · cases la <;> (rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW1]; auto_ast)
  · cases la <;> (rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast)
  · cases la <;> (rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast)
  · cases la <;> (rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast)

omit [SampleableType MK] [SampleableType CK] in
private theorem hyb_encIdx_ast
    {ι : Type} {T : OracleSpec ι} {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : I.smp.Samp → ℕ} {qL qW qSC : I.Tag → ℕ} (mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) I Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
      macroCompLen hybOpLS sL qL (sampleIdeal e) ≤ macroExprLen hybOpLS e + 6000 ∧
      compOpW hybOpWS (sampleIdeal e) + compSQWeight sW qW (sampleIdeal e) ≤ exprOpW hybOpWS e + 34000 ∧
      compQWeight (fun _ => 1) (sampleIdeal e) = 0 ∧
      compSmallCtrlNodes (sampleIdeal e) + compSQWeight sSC qSC (sampleIdeal e) ≤ 11 ∧
      compLoopCtrlNodes (sampleIdeal e) = 0 ∧
      compVarCount (sampleIdeal e) + compOpW hybOpVarS (sampleIdeal e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20)
    (specialEnc : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
        Comp (HOps ae G) I Δ (.base .ct)))
    (hSpecE : ∀ sEnc, specialEnc = some sEnc →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        macroCompLen hybOpLS sL qL (sEnc e) ≤ 2 * macroExprLen hybOpLS e + 6400 ∧
        compOpW hybOpWS (sEnc e) + compSQWeight sW qW (sEnc e) ≤ 2 * exprOpW hybOpWS e + 34000 ∧
        compQWeight (fun _ => 1) (sEnc e) ≤ 1 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight sSC qSC (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30) :
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec (O := HOps ae G) I hybOpLS sL qL)
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) ≤ 26000) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I hybOpWS)
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I sW qW))
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) ≤ 120000) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.qWeightSpec (O := HOps ae G) I (fun _ => 1))
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) ≤ 1) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.smallCtrlSpec _ (HOps ae G) I)
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I sSC qSC))
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) ≤ 45) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.loopCtrlSpec _ (HOps ae G) I)
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) = 0) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec _ (HOps ae G) I)
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I hybOpVarS))
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) ≤ 180) := by
  have hE : ∀ {Δ : List (HT CK MK AD M C)}, _ := fun {Δ} =>
    rHyb_encIdx_caps ae G (I := I) (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW)
      (qSC := qSC) (Γ := Δ) mSlot sampleIdeal hId specialEnc hSpecE
  refine ⟨fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_⟩
  · rw [← TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) (I := I) hybOpLS sL qL]; exact (hE (Δ := Δ)).1
  · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS,
      ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I) sW qW]; exact (hE (Δ := Δ)).2.1
  · rw [← TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I) (fun _ => 1)]; exact (hE (Δ := Δ)).2.2.1
  · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I) sSC qSC]; exact (hE (Δ := Δ)).2.2.2.1
  · rw [← TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; exact (hE (Δ := Δ)).2.2.2.2.1
  · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]; exact (hE (Δ := Δ)).2.2.2.2.2

private theorem rHyb_transmit_caps
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC : I₀.Tag → ℕ}
    (hs230 : ∀ b, sL (.inr (.base b)) ≤ 230) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2)
    {Γ : List (HT CK MK AD M C)} (maxSkip jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
      macroCompLen hybOpLS sL qL (sampleIdeal e) ≤ macroExprLen hybOpLS e + 6000 ∧
      compOpW hybOpWS (sampleIdeal e) + compSQWeight sW qW (sampleIdeal e) ≤ exprOpW hybOpWS e + 34000 ∧
      compQWeight (fun _ => 1) (sampleIdeal e) = 0 ∧
      compSmallCtrlNodes (sampleIdeal e) + compSQWeight sSC qSC (sampleIdeal e) ≤ 11 ∧
      compLoopCtrlNodes (sampleIdeal e) = 0 ∧
      compVarCount (sampleIdeal e) + compOpW hybOpVarS (sampleIdeal e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20)
    (specialEnc : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct)))
    (hSpecE : ∀ sEnc, specialEnc = some sEnc →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        macroCompLen hybOpLS sL qL (sEnc e) ≤ 2 * macroExprLen hybOpLS e + 6400 ∧
        compOpW hybOpWS (sEnc e) + compSQWeight sW qW (sEnc e) ≤ 2 * exprOpW hybOpWS e + 34000 ∧
        compQWeight (fun _ => 1) (sEnc e) ≤ 1 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight sSC qSC (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.transmitBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc
    (bits (maxSkip + 1) ≤ 200 → bits jPos ≤ 200 → bits mSlot ≤ 200 →
      macroCompLen hybOpLS sL qL c ≤ 38000) ∧
    compOpW hybOpWS c + compSQWeight sW qW c ≤ 155000 ∧
    compQWeight (fun _ => 1) c ≤ 1 ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 85 ∧
    compLoopCtrlNodes c ≤ 2 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 320 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  obtain ⟨hlg, hwg, hqg, hscg, hlcg, hvg⟩ := hyb_genUpTo_ast ae G (I₀ := I₀)
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) (fun _ => 1) hs230 hsW0 hsSC1 maxSkip jPos
  obtain ⟨hle, hwe, hqe, hsce, hlce, hve⟩ := hyb_encIdx_ast ae G (I := I')
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) mSlot sampleIdeal hId specialEnc hSpecE
  refine ⟨fun hbM1 hbJ hbSl => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) (I := I') hybOpLS sL qL]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS,
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') (fun _ => 1)]; auto_ast
  · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast

private theorem rHyb_challenge_caps
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC : I₀.Tag → ℕ}
    (hs230 : ∀ b, sL (.inr (.base b)) ≤ 230) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2)
    {Γ : List (HT CK MK AD M C)} (maxSkip jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
      macroCompLen hybOpLS sL qL (sampleIdeal e) ≤ macroExprLen hybOpLS e + 6000 ∧
      compOpW hybOpWS (sampleIdeal e) + compSQWeight sW qW (sampleIdeal e) ≤ exprOpW hybOpWS e + 34000 ∧
      compQWeight (fun _ => 1) (sampleIdeal e) = 0 ∧
      compSmallCtrlNodes (sampleIdeal e) + compSQWeight sSC qSC (sampleIdeal e) ≤ 11 ∧
      compLoopCtrlNodes (sampleIdeal e) = 0 ∧
      compVarCount (sampleIdeal e) + compOpW hybOpVarS (sampleIdeal e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20)
    (specialEnc : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct)))
    (hSpecE : ∀ sEnc, specialEnc = some sEnc →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        macroCompLen hybOpLS sL qL (sEnc e) ≤ 2 * macroExprLen hybOpLS e + 6400 ∧
        compOpW hybOpWS (sEnc e) + compSQWeight sW qW (sEnc e) ≤ 2 * exprOpW hybOpWS e + 34000 ∧
        compQWeight (fun _ => 1) (sEnc e) ≤ 1 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight sSC qSC (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.challengeBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc
    (bits (maxSkip + 1) ≤ 200 → bits jPos ≤ 200 → bits mSlot ≤ 200 →
      macroCompLen hybOpLS sL qL c ≤ 39000) ∧
    compOpW hybOpWS c + compSQWeight sW qW c ≤ 150000 ∧
    compQWeight (fun _ => 1) c ≤ 1 ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 90 ∧
    compLoopCtrlNodes c ≤ 2 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 320 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  obtain ⟨hlg, hwg, hqg, hscg, hlcg, hvg⟩ := hyb_genUpTo_ast ae G (I₀ := I₀)
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) (fun _ => 1) hs230 hsW0 hsSC1 maxSkip jPos
  obtain ⟨hle, hwe, hqe, hsce, hlce, hve⟩ := hyb_encIdx_ast ae G (I := I')
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) mSlot sampleIdeal hId specialEnc hSpecE
  refine ⟨fun hbM1 hbJ hbSl => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) (I := I') hybOpLS sL qL]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS,
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') (fun _ => 1)]; auto_ast
  · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast

private theorem rHyb_corruptSender_caps
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW : I₀.Tag → ℕ}
    (hs230 : ∀ b, sL (.inr (.base b)) ≤ 230) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    {Γ : List (HT CK MK AD M C)} (qR : ℕ) (la : Bool) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (I₀ := I₀) (Γ := Γ) ae G 1 1 qR la
    (bits qR ≤ 200 → macroCompLen hybOpLS sL qL c ≤ 9800) ∧
    compOpW hybOpWS c + compSQWeight sW qW c ≤ 20000 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have h1 := hs230 false; have h2 := hs230 true
  have hw1 := hsW0 false; have hw2 := hsW0 true
  refine ⟨fun hbq => ?_, ?_⟩
  · cases la <;> (rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) (I := I') hybOpLS sL qL]; auto_ast)
  · cases la <;> (rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS,
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW]; auto_ast)

private theorem hyb_receive_ast
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC qW1 : I₀.Tag → ℕ} {qStep : ℕ}
    (hs230 : ∀ b, sL (.inr (.base b)) ≤ 230) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2) (maxSkip jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : ∀ sDec, specialDec = some sDec →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        macroCompLen hybOpLS sL qL (sDec e) ≤ macroExprLen hybOpLS e + 250 ∧
        compOpW hybOpWS (sDec e) + compSQWeight sW qW (sDec e) ≤ exprOpW hybOpWS e ∧
        compQWeight (I := I₀.withSamp _) qW1 (sDec e) ≤ qStep ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSC qSC (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5) :
    let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
    (bits maxSkip ≤ 200 → bits (maxSkip + 1) ≤ 200 → bits jPos ≤ 200 → bits mSlot ≤ 200 →
      ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
        Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec (O := HOps ae G) I' hybOpLS sL qL)
          (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) ≤ 32500) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I' hybOpWS)
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I' sW qW))
        (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) ≤ 85000) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.qWeightSpec (O := HOps ae G) I' qW1)
        (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) ≤ 2 * qStep) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.smallCtrlSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I' sSC qSC))
        (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) ≤ 90) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.loopCtrlSpec _ (HOps ae G) I')
        (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) ≤ 4) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I' hybOpVarS))
        (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) ≤ 500) := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hR : ∀ {Δ : List (HT CK MK AD M C)}, _ := fun {Δ} =>
    rHyb_receive_caps ae G (I₀ := I₀) (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW)
      (qSC := qSC) (qW1 := qW1) (qStep := qStep) hs230 hsW0 hsSC1 (Γ := Δ) maxSkip jPos mSlot la specialDec hSpecD
  refine ⟨fun h1 h2 h3 h4 ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_⟩
  · rw [← TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) (I := I') hybOpLS sL qL]
    exact (hR (Δ := Δ)).1 h1 h2 h3 h4
  · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS,
      ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW]; exact (hR (Δ := Δ)).2.1
  · rw [← TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW1]; exact (hR (Δ := Δ)).2.2.1
  · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC]; exact (hR (Δ := Δ)).2.2.2.1
  · rw [← TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; exact (hR (Δ := Δ)).2.2.2.2.1
  · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]; exact (hR (Δ := Δ)).2.2.2.2.2

private theorem rHyb_deliver_caps
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC qW1 : I₀.Tag → ℕ} {qStep : ℕ}
    (hs230 : ∀ b, sL (.inr (.base b)) ≤ 230) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2)
    {Γ : List (HT CK MK AD M C)} (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : ∀ sDec, specialDec = some sDec →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        macroCompLen hybOpLS sL qL (sDec e) ≤ macroExprLen hybOpLS e + 250 ∧
        compOpW hybOpWS (sDec e) + compSQWeight sW qW (sDec e) ≤ exprOpW hybOpWS e ∧
        compQWeight (I := I₀.withSamp _) qW1 (sDec e) ≤ qStep ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSC qSC (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la specialDec
    (bits maxSkip ≤ 200 → bits (maxSkip + 1) ≤ 200 → bits jPos ≤ 200 → bits mSlot ≤ 200 →
      macroCompLen hybOpLS sL qL c ≤ 46800) ∧
    compOpW hybOpWS c + compSQWeight sW qW c ≤ 90000 ∧
    compQWeight (I := I₀.withSamp _) qW1 c ≤ 2 * qStep ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 105 ∧
    compLoopCtrlNodes c ≤ 4 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 660 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  obtain ⟨hlr0, hwr, hqr, hscr, hlcr, hvr⟩ := hyb_receive_ast ae G (I₀ := I₀)
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) (qW1 := qW1) (qStep := qStep)
    hs230 hsW0 hsSC1 maxSkip jPos mSlot la specialDec hSpecD
  refine ⟨fun hbM hbM1 hbJ hbSl => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlr := hlr0 hbM hbM1 hbJ hbSl
    rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) (I := I') hybOpLS sL qL]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS,
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW1]; auto_ast
  · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast

private theorem rHyb_inject_caps
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC qW1 : I₀.Tag → ℕ} {qStep : ℕ}
    (hs230 : ∀ b, sL (.inr (.base b)) ≤ 230) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2)
    {Γ : List (HT CK MK AD M C)} (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : ∀ sDec, specialDec = some sDec →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        macroCompLen hybOpLS sL qL (sDec e) ≤ macroExprLen hybOpLS e + 250 ∧
        compOpW hybOpWS (sDec e) + compSQWeight sW qW (sDec e) ≤ exprOpW hybOpWS e ∧
        compQWeight (I := I₀.withSamp _) qW1 (sDec e) ≤ qStep ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSC qSC (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la specialDec
    (bits maxSkip ≤ 200 → bits (maxSkip + 1) ≤ 200 → bits jPos ≤ 200 → bits mSlot ≤ 200 →
      macroCompLen hybOpLS sL qL c ≤ 43800) ∧
    compOpW hybOpWS c + compSQWeight sW qW c ≤ 90000 ∧
    compQWeight (I := I₀.withSamp _) qW1 c ≤ 2 * qStep ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 105 ∧
    compLoopCtrlNodes c ≤ 4 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 650 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  obtain ⟨hlr0, hwr, hqr, hscr, hlcr, hvr⟩ := hyb_receive_ast ae G (I₀ := I₀)
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) (qW1 := qW1) (qStep := qStep)
    hs230 hsW0 hsSC1 maxSkip jPos mSlot la specialDec hSpecD
  refine ⟨fun hbM hbM1 hbJ hbSl => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlr := hlr0 hbM hbM1 hbJ hbSl
    rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := HOps ae G) (I := I') hybOpLS sL qL]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS,
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW1]; auto_ast
  · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast

end SourceBodies

section SlotSaltBodies

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  (C : Crypto) (encT : Pt → PublicKey)

private def slotSwSampLS :
    (CryptoGames.AEAD.Costed.slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 6000
  | .inr (.base false) => 860
  | .inr _ => 300

private def slotSwSampWS :
    (CryptoGames.AEAD.Costed.slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 34000
  | .inr _ => 0

omit [Zero Pt] in
private theorem slotSaltEncC_capsS (qSim : ℕ) :
    let c := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
      (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim
    macroCompLen swOpLS (slotSwSampLS C encT) (fun _ => 250) c ≤ 17000 ∧
    compOpW swOpWS c + compSQWeight (slotSwSampWS C encT) (fun _ => 0) c ≤ 100000 := by
  refine ⟨?_, ?_⟩
  · rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) swOpLS (slotSwSampLS C encT) _]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) swOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) (slotSwSampWS C encT) _]; auto_ast

omit [Zero Pt] in
private theorem slotSaltDecC_capsS (nf : Bool) (qSim : ℕ) :
    let c := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
      (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim
    macroCompLen swOpLS (slotSwSampLS C encT) (fun _ => 250) c ≤ 12000 ∧
    compOpW swOpWS c + compSQWeight (slotSwSampWS C encT) (fun _ => 0) c ≤ 100000 := by
  cases nf <;> refine ⟨?_, ?_⟩ <;>
    first
    | (rw [TightAdviceAstBridge.macroCompLen_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) swOpLS (slotSwSampLS C encT) _]; auto_ast)
    | (rw [TightAdviceAstBridge.compOpW_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) swOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) (slotSwSampWS C encT) _]; auto_ast)

end SlotSaltBodies

/-! ## §3b. Leaf-Weighted `substQueryComp` Transfer (`compLeafNodes`, `liftCompLen_substQueryComp_ultra`) -/

section UltraSubst

/-- Counts only leaf nodes (`.ret`, `.sample`, `.query`) inside a `Comp` AST (0 on binary control
constructors `.bind`/`.ite`/`.caseOpt`/`.caseSum`, which add zero overhead in `substQueryComp`). -/
private def compLeafNodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => 1
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compLeafNodes c + compLeafNodes k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compLeafNodes b

private theorem two_mul_compLeafNodes_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      2 * compLeafNodes c ≤ compSmallCtrlNodes c + compLoopCtrlNodes c + 1
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => by
      dsimp only [compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]; omega
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      have ih1 := two_mul_compLeafNodes_le c
      have ih2 := two_mul_compLeafNodes_le k
      dsimp only [compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      have ih := two_mul_compLeafNodes_le b
      dsimp only [compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]; omega

private theorem compLeafNodes_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compLeafNodes (c.renameM ρ) = compLeafNodes c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ρ, .bind c k | _, _, _, ρ, .ite _ c k | _, _, _, ρ, .caseOpt _ c k
  | _, _, _, ρ, .caseSum _ c k => by
      dsimp only [Comp.renameM, compLeafNodes]
      rw [compLeafNodes_renameM _ c, compLeafNodes_renameM _ k]
  | _, _, _, _, .iter _ _ b | _, _, _, _, .findM _ _ b | _, _, _, _, .anyM _ _ b
  | _, _, _, _, .mapM _ _ b | _, _, _, _, .consumeFirstM _ _ b _ | _, _, _, _, .foldM _ _ _ b =>
      compLeafNodes_renameM _ b

private theorem compLeafNodes_liftStaticC {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compLeafNodes (liftStaticC c) = compLeafNodes c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftStaticC, compLeafNodes]
      rw [compLeafNodes_liftStaticC c, compLeafNodes_liftStaticC k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compLeafNodes_liftStaticC b

private theorem compLeafNodes_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxTy : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxTy) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compLeafNodes (compilePureAuxComp M c) =
        compLeafNodes c +
          compSQWeight (fun s => compLeafNodes (M.sampMacro s))
            (fun g => compLeafNodes (M.queryMacro g)) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureAuxComp, compLeafNodes, compSQWeight, callMacroAux]
      rw [compLeafNodes_renameM]
  | _, _, .query g _ => by
      dsimp only [compilePureAuxComp, compLeafNodes, compSQWeight, callMacroAux]
      rw [compLeafNodes_renameM]
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compilePureAuxComp, compLeafNodes, compSQWeight]
      rw [compLeafNodes_compilePureAuxComp M c, compLeafNodes_compilePureAuxComp M k]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureAuxComp, compLeafNodes, compSQWeight]
      rw [compLeafNodes_compilePureAuxComp M b]

private theorem liftExprLen_pair_le' {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (a : Expr O Γ t₁) (b : Expr O Γ t₂) :
    liftExprLen tbl opL qL_op (.pair a b) ≤
      liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 42 := by
  cases h : qFree tbl (.pair a b) with
  | true =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      rw [liftExprLen_of_qFree _ _ _ _ h, liftExprLen_of_qFree _ _ _ _ ha,
        liftExprLen_of_qFree _ _ _ _ hb]
      dsimp only [tightExprLen]; omega
  | false =>
      conv_lhs => unfold liftExprLen
      simp only [h, Bool.false_eq_true, ↓reduceIte]; omega

/-- Leaf-weighted `substQueryComp` lifted-length bound: only leaves pay `78 + rCap`, while internal
binary control nodes pay `12` (needed solely for `liftCompLen_substNoQueryComp_le` in loop bodies). -/
private theorem liftCompLen_substQueryComp_ultra {S : Sig} {O : Ops S} {ι₁ ι₂ ι' : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
    (E₁ : TEmbed T₁ T') (E₂ : TEmbed T₂ T') (tbl : OpQTbl O T')
    (stbl₁ : SampQTbl I₁ T') (stbl₂ : SampQTbl I₂ T')
    (hSt1 : ∀ s, (stbl₁ s).isSome = false)
    (opL opW : O.Op → ℕ) (sL : ℕ)
    (qL₁ : (withOpQ I₁ E₁ tbl stbl₁).Tag → ℕ) (qL₂ : (withOpQ I₂ E₂ tbl stbl₂).Tag → ℕ)
    (hqOp : ∀ g, qL₂ (.inl g) = qL₁ (.inl g))
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hMapSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (mapSamp s e) ≤
        liftExprLen tbl opL (fun g => qL₂ (.inl g)) e + sL + (if qFree tbl e then 0 else 12))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (qCap : I₁.Tag → ℕ)
    (hqImpl : ∀ g, liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (qImpl g) ≤ qCap g)
    (rCap : ℕ) (hr15 : 15 ≤ rCap) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
      {rExpr : Expr O Δ rStTy},
      SmallEnvMap tbl opL opW envMap →
      liftExprLen tbl opL (fun g => qL₂ (.inl g)) rExpr ≤ rCap →
      (c : Comp O I₁ Γ t) →
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (substQueryComp mapSamp qImpl envMap rExpr c) ≤
        liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c + compQWeight qCap c +
          9 * compVarCount c + (78 + rCap) * compLeafNodes c + 12 * compSmallCtrlNodes c +
          (900 + rCap) * compLoopCtrlNodes c := by
  have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
  intro Γ Δ t envMap rExpr hEnv hrL c
  induction c generalizing Δ with
  | ret e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
      compSmallCtrlNodes, compLoopCtrlNodes]
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    rw [hfn] at hp hrL ⊢; omega
  | bind c k ihc ihk =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
      compSmallCtrlNodes, compLoopCtrlNodes]
    have h1 := ihc hEnv hrL
    have h2 := ihk (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    have hLf : (78 + rCap) * (compLeafNodes c + compLeafNodes k) =
        (78 + rCap) * compLeafNodes c + (78 + rCap) * compLeafNodes k := by ring
    have hL : (900 + rCap) * (compLoopCtrlNodes c + compLoopCtrlNodes k) =
        (900 + rCap) * compLoopCtrlNodes c + (900 + rCap) * compLoopCtrlNodes k := by ring
    omega
  | ite b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
      compSmallCtrlNodes, compLoopCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have h1 := ihc hEnv hrL; have h2 := ihd hEnv hrL
    have hLf : (78 + rCap) * (compLeafNodes c + compLeafNodes d) =
        (78 + rCap) * compLeafNodes c + (78 + rCap) * compLeafNodes d := by ring
    have hL : (900 + rCap) * (compLoopCtrlNodes c + compLoopCtrlNodes d) =
        (900 + rCap) * compLoopCtrlNodes c + (900 + rCap) * compLoopCtrlNodes d := by ring
    rw [hfn, qFree_substExpr tbl hEnv b]; omega
  | caseOpt b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
      compSmallCtrlNodes, compLoopCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have h1 := ihc hEnv hrL
    have h2 := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have hLf : (78 + rCap) * (compLeafNodes c + compLeafNodes d) =
        (78 + rCap) * compLeafNodes c + (78 + rCap) * compLeafNodes d := by ring
    have hL : (900 + rCap) * (compLoopCtrlNodes c + compLoopCtrlNodes d) =
        (900 + rCap) * compLoopCtrlNodes c + (900 + rCap) * compLoopCtrlNodes d := by ring
    rw [hfn, qFree_substExpr tbl hEnv b]; omega
  | caseSum b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
      compSmallCtrlNodes, compLoopCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have h1 := ihc (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have h2 := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have hLf : (78 + rCap) * (compLeafNodes c + compLeafNodes d) =
        (78 + rCap) * compLeafNodes c + (78 + rCap) * compLeafNodes d := by ring
    have hL : (900 + rCap) * (compLoopCtrlNodes c + compLoopCtrlNodes d) =
        (900 + rCap) * compLoopCtrlNodes c + (900 + rCap) * compLoopCtrlNodes d := by ring
    rw [hfn, qFree_substExpr tbl hEnv b]; omega
  | sample s e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
      compSmallCtrlNodes, compLoopCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    have hms := hMapSamp s (substExpr envMap e)
    have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := I₁.smp.sTy s) rExpr) ≤ rCap := by
      dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := I₁.smp.sTy s) rExpr)
    have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (I₁.smp.sTy s :: Δ) _) = 6 := by
      rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    simp only [hSt1 s, Bool.false_eq_true, ↓reduceDIte, hfn, qFree_substExpr tbl hEnv e] at *
    omega
  | query g e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
      compSmallCtrlNodes, compLoopCtrlNodes, callBinaryComp]
    rw [liftCompLen_renameM]
    have hp := liftExprLen_pair_le' tbl opL (fun g' => qL₂ (.inl g')) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g' => qL₁ (.inl g')) hEnv e
    have hq := hqImpl g
    have h1 : liftExprLen tbl opL (fun g' => qL₂ (.inl g')) (.snd (.var .zero) : Expr O (.prod (I₁.dom g) rStTy :: Δ) _) = 15 := by
      rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    have h2 : liftExprLen tbl opL (fun g' => qL₂ (.inl g')) (.fst (.var (.succ .zero)) : Expr O (rStTy :: .prod (I₁.dom g) rStTy :: Δ) _) = 15 := by
      rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    rw [hfn] at hp hrL h1 h2 ⊢; omega
  | iter n e body ih =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
      compSmallCtrlNodes, compLoopCtrlNodes]
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    have h1 := ih (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    have hL : (900 + rCap) * (compLoopCtrlNodes body + 1) =
        (900 + rCap) * compLoopCtrlNodes body + (900 + rCap) := by ring
    rw [hfn] at hp hrL ⊢; split_ifs <;> omega
  | foldM K l z f ih =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
      compSmallCtrlNodes, compLoopCtrlNodes]
    have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
    have hz := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv z
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap z) rExpr
    have h1 := ih (smallEnvMap_liftEnvFold hEnv) (rExpr := .snd (.var (.succ .zero)))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    have hL : (900 + rCap) * (compLoopCtrlNodes f + 1) =
        (900 + rCap) * compLoopCtrlNodes f + (900 + rCap) := by ring
    rw [hfn] at hp hrL ⊢; split_ifs <;> omega
  | @findM Γ' tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
        compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) rExpr
      have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) = 4 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
          (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.findM (K + 1) l p) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := .opt tElem) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := .opt tElem) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (.opt tElem :: Δ) (.opt tElem)) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hEqCtrl := compCtrlNodes_eq_small_add_loop p
        have h12 : 12 * compCtrlNodes p ≤ 12 * compSmallCtrlNodes p + (900 + rCap) * compLoopCtrlNodes p := by
          rw [hEqCtrl, Nat.mul_add]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) rExpr
        let accTy := Ty.prod (.opt tElem) rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) = 4 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hq0 : qFree tbl (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) (.opt tElem)) = true := rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) (.opt tElem)) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var (.succ (.succ .zero)) : Expr O (tElem :: tElem :: accTy :: Δ) accTy) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc3 : liftExprLen tbl opL (fun g => qL₂ (.inl g))
            (.pair (.ite (.fst (.var .zero)) (.some (.var (.succ .zero))) .none) (.snd (.var .zero)) :
              Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) accTy) = 80 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        rw [hfn] at hp hrL hn; rw [hq0, hc1, hc2, hc3, hfn]; split_ifs <;> omega
  | @anyM Γ' tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
        compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
      have hb : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) = 4 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
          (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.anyM (K + 1) l p) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := .bool) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := .bool) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (.bool :: Δ) .bool) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hEqCtrl := compCtrlNodes_eq_small_add_loop p
        have h12 : 12 * compCtrlNodes p ≤ 12 * compSmallCtrlNodes p + (900 + rCap) * compLoopCtrlNodes p := by
          rw [hEqCtrl, Nat.mul_add]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
        let accTy := Ty.prod .bool rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have hb : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) = 4 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hq0 : qFree tbl (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) .bool) = true := rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) .bool) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var (.succ .zero) : Expr O (tElem :: accTy :: Δ) accTy) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        rw [hfn] at hp hrL hb; rw [hq0, hc1, hc2, hfn]; split_ifs <;> omega
  | @mapM Γ' tElem uElem K l f ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
        compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
      have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) = 11 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have hL : (900 + rCap) * (compLoopCtrlNodes f + 1) =
          (900 + rCap) * compLoopCtrlNodes f + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.mapM (K + 1) l f) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := uElem.list) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := uElem.list) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (uElem.list :: Δ) uElem.list) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hEqCtrl := compCtrlNodes_eq_small_add_loop f
        have h12 : 12 * compCtrlNodes f ≤ 12 * compSmallCtrlNodes f + (900 + rCap) * compLoopCtrlNodes f := by
          rw [hEqCtrl, Nat.mul_add]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        have hL : (900 + rCap) * (compLoopCtrlNodes f + 1) =
            (900 + rCap) * compLoopCtrlNodes f + (900 + rCap) := by ring
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
        let accTy := Ty.prod uElem.list rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) = 11 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hn2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O (accTy :: Δ) uElem.list) = 11 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g))
            (.pair (.cons (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)) :
              Expr O (.prod uElem rStTy :: tElem :: accTy :: Δ) accTy) = 91 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var .zero) : Expr O (accTy :: Δ) uElem.list) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc3 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.cons (.var .zero) (.var (.succ .zero)) : Expr O (uElem :: uElem.list :: accTy :: Δ) uElem.list) = 40 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc4 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.var .zero) (.snd (.var (.succ .zero))) : Expr O (uElem.list :: accTy :: Δ) accTy) = 39 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hqf2 : (qFree tbl (.fst (.var .zero) : Expr O (accTy :: Δ) uElem.list) && qFree tbl (.nil : Expr O (accTy :: Δ) uElem.list)) = true := rfl
        have hL : (900 + rCap) * (compLoopCtrlNodes f + 1) =
            (900 + rCap) * compLoopCtrlNodes f + (900 + rCap) := by ring
        rw [hfn] at hp hrL hn; rw [hc1, hc2, hc3, hc4, hn2, hqf2, hfn]; split_ifs <;> omega
  | @consumeFirstM Γ' tElem K l p mk ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes,
        compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ (.prod .bool tElem.list)) rExpr
      have h0 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ (.prod .bool tElem.list)) = 33 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
          (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.consumeFirstM (K + 1) l p mk) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := .prod .bool tElem.list) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := .prod .bool tElem.list) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (.prod .bool tElem.list :: Δ) (.prod .bool tElem.list)) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hEqCtrl := compCtrlNodes_eq_small_add_loop p
        have h12 : 12 * compCtrlNodes p ≤ 12 * compSmallCtrlNodes p + (900 + rCap) * compLoopCtrlNodes p := by
          rw [hEqCtrl, Nat.mul_add]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        let innerTy := Ty.prod .bool tElem.list
        let accTy := Ty.prod innerTy rStTy
        have hmk := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g))
          (smallEnvMap_liftEnvMk3 (y := .prod .bool rStTy) (x := accTy) hEnv) mk
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ innerTy) rExpr
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have h0 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ innerTy) = 33 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hq0 : qFree tbl (.fst (.fst (.var (.succ .zero))) : Expr O (tElem :: accTy :: Δ) .bool) = true := rfl
        have hq1 : qFree tbl (.fst (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool) = true := rfl
        have hqf2 : (qFree tbl (.snd (.fst (.var .zero)) : Expr O (accTy :: Δ) tElem.list) && qFree tbl (.nil : Expr O (accTy :: Δ) tElem.list)) = true := rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.fst (.var (.succ .zero))) : Expr O (tElem :: accTy :: Δ) .bool) = 24 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.pair (.bool true) (.cons (.var .zero) (.snd (.fst (.var (.succ .zero)))))) (.snd (.var (.succ .zero))) : Expr O (tElem :: accTy :: Δ) accTy) = 113 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc3 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc4 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.pair (.bool false) (.cons (.var (.succ .zero)) (.snd (.fst (.var (.succ (.succ .zero))))))) (.snd (.var .zero)) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) accTy) = 113 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc5 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.snd (.fst (.var .zero)) : Expr O (accTy :: Δ) tElem.list) = 24 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc6 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O (accTy :: Δ) tElem.list) = 11 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc7 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.cons (.var .zero) (.var (.succ .zero)) : Expr O (tElem :: tElem.list :: accTy :: Δ) tElem.list) = 40 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc8 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero)) (.snd (.var (.succ .zero))) : Expr O (tElem.list :: accTy :: Δ) accTy) = 81 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hmkP : liftExprLen tbl opL (fun g => qL₂ (.inl g))
            (.pair (.pair (.bool true) (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
              (.snd (.fst (.var (.succ (.succ .zero))))))) (.snd (.var .zero)) :
              Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) accTy) ≤
            liftExprLen tbl opL (fun g => qL₂ (.inl g)) (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk) + 185 := by
          have ha := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g))
            (.pair (.bool true) (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
              (.snd (.fst (.var (.succ (.succ .zero)))))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) innerTy)
            (.snd (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) rStTy)
          have hb := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool true : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool)
            (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
              (.snd (.fst (.var (.succ (.succ .zero))))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list)
          have hc : liftExprLen tbl opL (fun g => qL₂ (.inl g))
              (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
                (.snd (.fst (.var (.succ (.succ .zero))))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list) ≤
              liftExprLen tbl opL (fun g => qL₂ (.inl g)) (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk) + 76 := by
            cases hqc : qFree tbl (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
                (.snd (.fst (.var (.succ (.succ .zero))))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list) with
            | true =>
                obtain ⟨hqa, _⟩ := Bool.and_eq_true_iff.mp hqc
                rw [liftExprLen_of_qFree _ _ _ _ hqc, liftExprLen_of_qFree _ _ _ _ hqa]
                dsimp only [tightExprLen]; omega
            | false =>
                conv_lhs => unfold liftExprLen
                simp only [hqc, Bool.false_eq_true, ↓reduceIte]
                have htail : liftExprLen tbl opL (fun g => qL₂ (.inl g))
                    (.snd (.fst (.var (.succ (.succ .zero)))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list) = 24 := by
                  rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
                omega
          have hd1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.bool true : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool) = 4 := by
            rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
          have hd2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.snd (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) rStTy) = 15 := by
            rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
          omega
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        rw [hfn] at hp hrL h0 hmkP
        rw [hq0, hq1, hqf2, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hfn]
        split_ifs <;> omega

end UltraSubst

/-! ## §4. `routerQueryMacroExt` Sharp Bounds (`routerQLenCap`, `routerQOpWCap`) & `SmallHmac` -/

section RouterMacroBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {lam : Pt}

/-- Sharp per-tag lifted-length cap for `routerQueryMacroExt` (at `sL = 200`, `chalLen = 1100`). -/
@[expose] def routerQLenCap : FSHdrTag → ℕ
  | .tr => 116000
  | .ch => 119000
  | .cs => 24000
  | .cr => 7000
  | .dl => 152000
  | .ij => 146000

/-- Per-tag lifted-length cap for `slotOtccaImplExt`. -/
private def slotOtccaLenCap : OTCCATag → ℕ
  | .enc => 18000
  | .dec => 13000

/-- Matching per-tag cap on `CryptoGames.OTCCA.Costed.OtccaTag`. -/
private def otccaTagLenCap : CryptoGames.OTCCA.Costed.OtccaTag → ℕ
  | .enc => 18000
  | .dec => 13000

/-- Sharp per-tag `compOpW` cap for `routerQueryMacroExt`. -/
@[expose] def routerQOpWCap : FSHdrTag → ℕ
  | .tr => 450000
  | .ch => 450000
  | .cs => 60000
  | .cr => 5000
  | .dl => 420000
  | .ij => 420000

/-- Phantom `TEmbed` from `unifSpec + OTCCA.spec` to `unifSpec + (sessPrimSpec + FsG)` (for
`liftCompLen_substQueryComp_sharp` typing only; `liftCompLen` is independent of `TEmbed`). -/
private def slotPhantomTEmbed :
    TEmbed (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)) where
  emb
    | .inl t => .inl t
    | .inr _ => .inl 0
  cast
    | .inl _, a => a
    | .inr (Sum.inl _), _ => none
    | .inr (Sum.inr _), _ => none

/-- Phantom `TEmbed` from `unifSpec + sigma FsG` to `unifSpec + (sessPrimSpec + FsG)`. -/
private def multiFsPhantomTEmbed :
    TEmbed (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ))
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)) where
  emb
    | .inl t => .inl t
    | .inr ⟨_, q⟩ => .inr (.inr q)
  cast
    | .inl _, a => a
    | .inr ⟨_, _⟩, a => a

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem liftCompLen_fsExt_le_macro200 {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I : Iface (atomicSig ℓ Pt) T)
    (E : TEmbed T (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (qL : (withOpQ I E
      (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
      (fun _ => none)).Tag → ℕ)
    (hqOp : ∀ g, qL (.inl g) = dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS g)
    (hqTag : ∀ g, qL (.inr (.inr g)) ≤ 200)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t) :
    liftCompLen I E
        (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
        (fun _ => none) (dynOpLen fsOpLenS) 200 qL c ≤
      macroCompLen fsOpWLenSExt (fun _ => 212) (fun _ => 212) c := by
  have hfn : (fun g => qL (.inl g)) =
      dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS :=
    funext hqOp
  induction c with
  | ret e =>
      dsimp only [liftCompLen, macroCompLen]; rw [hfn]
      exact liftExprLen_fsExt_le_macroS _ e
  | bind _ _ ih1 ih2 => dsimp only [liftCompLen, macroCompLen]; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      have hb := liftExprLen_fsExt_le_macroS (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) b
      dsimp only [liftCompLen, macroCompLen]; rw [hfn]; split_ifs <;> omega
  | sample s e =>
      have he := liftExprLen_fsExt_le_macroS (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) e
      dsimp only [liftCompLen, macroCompLen]; rw [hfn]
      dsimp only [Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]; split_ifs <;> omega
  | query g e =>
      have he := liftExprLen_fsExt_le_macroS (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) e
      have hqg := hqTag g
      dsimp only [liftCompLen, macroCompLen]; rw [hfn]; split_ifs <;> omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have he := liftExprLen_fsExt_le_macroS (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) e
      dsimp only [liftCompLen, macroCompLen]; rw [hfn]; split_ifs <;> omega
  | consumeFirstM _ l _ mk ih =>
      have hl := liftExprLen_fsExt_le_macroS (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) l
      have hmk := liftExprLen_fsExt_le_macroS (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) mk
      dsimp only [liftCompLen, macroCompLen]; rw [hfn]; split_ifs <;> omega
  | foldM _ l z _ ih =>
      have hl := liftExprLen_fsExt_le_macroS (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) l
      have hz := liftExprLen_fsExt_le_macroS (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) z
      dsimp only [liftCompLen, macroCompLen]; rw [hfn]; split_ifs <;> omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem macroCompLen_liftStaticC_fs {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T} {sL : I.smp.Samp → ℕ} {qL : I.Tag → ℕ} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t),
      macroCompLen fsOpWLenSExt sL qL (liftStaticC c) = macroCompLen fsOpWLenS sL qL c
  | _, _, .ret e => macroExprLen_liftStaticE fsOpWLenSExt e
  | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [liftStaticC, macroCompLen]; rw [macroExprLen_liftStaticE]; rfl
  | _, _, .bind c k => by
      dsimp only [liftStaticC, macroCompLen]
      rw [macroCompLen_liftStaticC_fs c, macroCompLen_liftStaticC_fs k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftStaticC, macroCompLen]
      rw [macroExprLen_liftStaticE, macroCompLen_liftStaticC_fs c, macroCompLen_liftStaticC_fs d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftStaticC, macroCompLen]
      rw [macroExprLen_liftStaticE, macroCompLen_liftStaticC_fs b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftStaticC, macroCompLen]
      rw [macroExprLen_liftStaticE, macroCompLen_liftStaticC_fs p, macroExprLen_liftStaticE]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [liftStaticC, macroCompLen]
      rw [macroExprLen_liftStaticE, macroExprLen_liftStaticE, macroCompLen_liftStaticC_fs f]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem compOpW_liftStaticC_fs {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t),
      compOpW (dynOpW (fsOpWS ℓ)) (liftStaticC c) = compOpW (fsOpWS ℓ) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpW_liftStaticE (dynOpW (fsOpWS ℓ)) e
  | _, _, .bind c k => by
      dsimp only [liftStaticC, compOpW]; rw [compOpW_liftStaticC_fs c, compOpW_liftStaticC_fs k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE, compOpW_liftStaticC_fs c, compOpW_liftStaticC_fs d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftStaticC, compOpW]; rw [exprOpW_liftStaticE, compOpW_liftStaticC_fs b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE, compOpW_liftStaticC_fs p, exprOpW_liftStaticE]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE, exprOpW_liftStaticE, compOpW_liftStaticC_fs f]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem compOps_liftStaticC_fs {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t),
      CompOps fsSmallHmacOp c → CompOps fsSmallHmacOpExt (liftStaticC c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_liftStaticE_fs e h
  | _, _, .bind c k, h => ⟨compOps_liftStaticC_fs c h.1, compOps_liftStaticC_fs k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftStaticE_fs b h.1, compOps_liftStaticC_fs c h.2.1, compOps_liftStaticC_fs d h.2.2⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h =>
      ⟨exprOps_liftStaticE_fs e h.1, compOps_liftStaticC_fs b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftStaticE_fs l h.1, compOps_liftStaticC_fs p h.2.1, exprOps_liftStaticE_fs mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftStaticE_fs l h.1, exprOps_liftStaticE_fs z h.2.1, compOps_liftStaticC_fs f h.2.2⟩

private theorem slotOtccaImplExt_caps (hℓ : ℓ < 10 ^ 6) (nf : Bool) (qSim : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    ∀ (g : OTCCATag),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim g) ≤
        slotOtccaLenCap g ∧
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)))
        (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim g) ≤ 105000 ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim g) := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  let Eslot := slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
  have hId := rMacro_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
    (I := slotOtccaTargetIface ℓ Pt)
    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit)
    (fun b => by cases b <;> (dsimp only [macroCompLen, macroExprLen]; omega))
    (fun b => by cases b <;> rfl)
    (fun b => by cases b <;> trivial)
  have hMK := rMacro_sampleMsgKey (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
    (I := slotOtccaTargetIface ℓ Pt) (Γ := [.unit])
    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit)
    (fun b => by cases b <;> (dsimp only [macroCompLen, macroExprLen]; omega))
    (fun b => by cases b <;> rfl)
    (fun b => by cases b <;> trivial)
  have hq50 : ∀ g : (slotOtccaTargetIface ℓ Pt).Tag, noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot (.inr (.inr g)) ≤ 200 :=
    fun _ => by dsimp only [noQuerySlotQL]; omega
  have hSmp : ∀ s,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200
        (noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot)
        ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) + 6 ≤
        slotSwSampLS (Pt := Pt) C encT s ∧
      compOpW (dynOpW (fsOpWS ℓ)) ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤
        slotSwSampWS (Pt := Pt) C encT s ∧
      CompOps fsSmallHmacOpExt ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) := by
    intro s
    rcases s with u | s
    · cases u
      refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hq50 _) 6).trans ?_, ?_, ?_⟩
      · exact (Nat.add_le_add_right ((le_of_eq (macroCompLen_liftStaticC_fs (ℓ := ℓ) (Pt := Pt)
          (C := C) (encT := encT) (sL := fun _ => 212) (qL := fun _ => 212) _)).trans hId.1) 6).trans
          (by dsimp only [slotSwSampLS]; omega)
      · have h1 := compOpW_liftStaticC_fs (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
          (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit))
        exact (le_of_eq h1).trans hId.2.1
      · exact compOps_liftStaticC_fs _ hId.2.2
    · cases s with
      | bool | index _ =>
          refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hq50 _) 6).trans (by
              dsimp only [slotSwMacroBundleExt, slotSwMacroBundle, slotSwSampLS, macroCompLen,
                macroExprLen, liftStaticC, liftStaticE]; omega),
            by dsimp only [slotSwMacroBundleExt, slotSwMacroBundle, slotSwSampWS, liftStaticC, liftStaticE, compOpW, exprOpW]; rfl,
            compOps_liftStaticC_fs _ trivial⟩
      | base b =>
          cases b
          · refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hq50 _) 6).trans ?_, ?_, ?_⟩
            · exact (Nat.add_le_add_right ((le_of_eq (macroCompLen_liftStaticC_fs (ℓ := ℓ) (Pt := Pt)
                (C := C) (encT := encT) (sL := fun _ => 212) (qL := fun _ => 212) _)).trans hMK.1) 6).trans
                (by dsimp only [slotSwSampLS]; omega)
            · have h1 := compOpW_liftStaticC_fs (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
                (sampleMsgKeyComp ℓ Pt C encT (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit) (Γ := [.unit]))
              exact (le_of_eq h1).trans (le_of_eq hMK.2.1)
            · exact compOps_liftStaticC_fs _ hMK.2.2
          · refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hq50 _) 6).trans (by
                dsimp only [slotSwMacroBundleExt, slotSwMacroBundle, slotSwSampLS, macroCompLen,
                  macroExprLen, liftStaticC, liftStaticE]; omega),
              by dsimp only [slotSwMacroBundleExt, slotSwMacroBundle, slotSwSampWS, liftStaticC, liftStaticE, compOpW, exprOpW]; rfl,
              compOps_liftStaticC_fs _ trivial⟩
  have hQry : ∀ g,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200
        (noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot)
        ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) + 6 ≤ 250 ∧
      compOpW (dynOpW (fsOpWS ℓ)) ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = 0 ∧
      CompOps fsSmallHmacOpExt ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) := by
    intro g; cases g <;>
      refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hq50 _) 6).trans (by
        dsimp only [slotSwMacroBundleExt, slotSwMacroBundle, liftStaticC, liftStaticE, macroCompLen, macroExprLen]; omega),
        by dsimp only [slotSwMacroBundleExt, slotSwMacroBundle, liftStaticC, liftStaticE, compOpW, exprOpW],
        compOps_liftStaticC_fs _ trivial⟩
  have hOpLSlot : ∀ o,
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
        (dynOpLen fsOpLenS) (fun g => noQuerySlotQL Eslot (.inl g))
        ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).opMacro o) + 6 ≤ swOpLS o := fun o =>
    (swOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ pe o).1
  intro g
  cases g with
  | enc =>
      obtain ⟨hEL, hEW⟩ := slotSaltEncC_capsS (ℓ := ℓ) (Pt := Pt) C encT qSim
      have hL1 := (liftCompLen_liftNoQuerySlotCompExt_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) Eslot 200 chalLen _).trans
        ((liftCompLen_compilePureComp_le (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) _ _ _ _ _ _ _).trans
          ((macroCompLen_mono hOpLSlot (fun s => (hSmp s).1)
            (fun g' => (hQry g').1) _).trans hEL))
      have hW1 := (compOpW_liftNoQuerySlotCompExt_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) _).trans
        ((compOpW_compilePureComp_le (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) (dynOpW (fsOpWS ℓ))
          swOpWS (slotSwSampWS C encT) (fun _ => 0)
          (fun o => (swOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ pe o).2.1) (fun s => (hSmp s).2.1)
          (fun g' => le_of_eq (hQry g').2.1) _).trans hEW)
      have hH1 : CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam))
          (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
            (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
              (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
                (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim))) :=
        compOps_liftNoQuerySlotCompExt _
          (compOps_compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) fsSmallHmacOpExt
            (fun o => (swOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ pe o).2.2) (fun s => (hSmp s).2.2)
            (fun g' => (hQry g').2.2)
            (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
              (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim))
      let encStep := liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
          (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
            (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim))
      refine ⟨?_, ?_, ?_⟩
      · have hL1' := (le_of_eq (liftCompLen_renameM (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (dynOpLen f8OpL) 200
            (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
            (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.renId2
              (Γ := [(saltSlotStAtomTy ℓ Pt).tbl])) encStep)).trans hL1
        dsimp only [slotOtccaImplExt, slotOtccaLenCap, liftCompLen]
        refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hL1' _) _) _) _).trans ?_
        simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
        omega
      · have hW1' := (le_of_eq (compOpW_renameM (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam)))
            (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.renId2
              (Γ := [(saltSlotStAtomTy ℓ Pt).tbl])) encStep)).trans hW1
        dsimp only [slotOtccaImplExt, compOpW, exprOpW]
        refine (Nat.add_le_add_left (Nat.add_le_add_right hW1' _) _).trans ?_
        omega
      · exact ⟨by dsimp only [CompOps, ExprOps]; repeat' constructor,
          (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 hH1,
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
  | dec =>
      obtain ⟨hDL, hDW⟩ := slotSaltDecC_capsS (ℓ := ℓ) (Pt := Pt) C encT nf qSim
      have hL1 := (liftCompLen_liftNoQuerySlotCompExt_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) Eslot 200 chalLen _).trans
        ((liftCompLen_compilePureComp_le (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) _ _ _ _ _ _ _).trans
          ((macroCompLen_mono hOpLSlot (fun s => (hSmp s).1)
            (fun g' => (hQry g').1) _).trans hDL))
      have hW1 := (compOpW_liftNoQuerySlotCompExt_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) _).trans
        ((compOpW_compilePureComp_le (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) (dynOpW (fsOpWS ℓ))
          swOpWS (slotSwSampWS C encT) (fun _ => 0)
          (fun o => (swOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ pe o).2.1) (fun s => (hSmp s).2.1)
          (fun g' => le_of_eq (hQry g').2.1) _).trans hDW)
      have hH1 : CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam))
          (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
            (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
              (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
                (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim))) :=
        compOps_liftNoQuerySlotCompExt _
          (compOps_compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) fsSmallHmacOpExt
            (fun o => (swOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ pe o).2.2) (fun s => (hSmp s).2.2)
            (fun g' => (hQry g').2.2)
            (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
              (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim))
      let decStep := liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
          (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
            (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim))
      refine ⟨?_, ?_, ?_⟩
      · have hL1' := (le_of_eq (liftCompLen_renameM (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (dynOpLen f8OpL) 200
            (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
            (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.renId2
              (Γ := [(saltSlotStAtomTy ℓ Pt).tbl])) decStep)).trans hL1
        dsimp only [slotOtccaImplExt, slotOtccaLenCap, liftCompLen]
        refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hL1' _) _) _) _).trans ?_
        simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
        omega
      · have hW1' := (le_of_eq (compOpW_renameM (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam)))
            (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.renId2
              (Γ := [(saltSlotStAtomTy ℓ Pt).tbl])) decStep)).trans hW1
        dsimp only [slotOtccaImplExt, compOpW, exprOpW]
        refine (Nat.add_le_add_left (Nat.add_le_add_right hW1' _) _).trans ?_
        omega
      · exact ⟨by dsimp only [CompOps, ExprOps]; repeat' constructor,
          (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 hH1,
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem routerQueryMacroExt_caps (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (j qR : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (hCh : ∀ g, chalLen g ≤ 1100) :
    ∀ (g : FSHdrTag),
      (bits (2 * qR + 4) ≤ 200 → bits (authHopCutoff maxForwardJumps qR la) ≤ 200 →
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (dynOpLen f8OpL) 200
            (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
            (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤
          routerQLenCap g) ∧
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)))
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤
        routerQOpWCap g ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  let N := authHopCutoff maxForwardJumps qR la
  let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0
  let mSlotR := if stage then N else 0
  have hbM : bits maxForwardJumps ≤ 200 := by dsimp only [maxForwardJumps]; decide
  have hbM1 : bits (maxForwardJumps + 1) ≤ 200 := by dsimp only [maxForwardJumps]; decide
  have hb0 : bits 0 ≤ 200 := by decide
  have hbJR : bits N ≤ 200 → bits jPosR ≤ 200 := fun hbN => by dsimp only [jPosR]; split_ifs <;> assumption
  have hbSR : bits N ≤ 200 → bits mSlotR ≤ 200 := fun hbN => by dsimp only [mSlotR]; split_ifs <;> assumption
  have hIdC := rMacro_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
    (I := coinOnlyBaseIface ℓ Pt)
    (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (.base b) .unit)
    (fun b => by cases b <;> (dsimp only [macroCompLen, macroExprLen]; omega))
    (fun b => by cases b <;> rfl)
    (fun b => by cases b <;> trivial)
  let Iprg := (CryptoGames.PRG.Costed.prgIface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)).withSamp
      (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  let Imul := CryptoGames.OTCCA.Costed.otccaIface
      (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  let sLP : (Iprg.withSamp
      (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl (.inl e) => nomatch e
    | .inl (.inr ()) => 6000
    | .inr _ => 230
  let sWP : (Iprg.withSamp
      (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl (.inl e) => nomatch e
    | .inl (.inr ()) => 34000
    | .inr _ => 0
  let qLCoin : (withOpQ (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none)).Tag → ℕ :=
    fun g => match g with
      | .inl g₁ => dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g₁
      | .inr (.inl s) => nomatch s.2
      | .inr (.inr g₀) => nomatch g₀
  have hPrgSmp : ∀ s,
      liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLCoin
        ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) + 6 ≤ sLP s ∧
      compOpW (dynOpW (fsOpWS ℓ)) ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ sWP s ∧
      CompOps fsSmallHmacOpExt ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) := by
    intro s
    have hqCoin : ∀ (g : (coinOnlyBaseIface ℓ Pt).Tag), qLCoin (.inr (.inr g)) ≤ 200 := fun g => nomatch g
    rcases s with (e | u) | s
    · exact nomatch e
    · cases u
      refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hqCoin _) 6).trans ?_, ?_, ?_⟩
      · exact (Nat.add_le_add_right ((le_of_eq (macroCompLen_liftStaticC_fs (ℓ := ℓ) (Pt := Pt)
          (C := C) (encT := encT) (sL := fun _ => 212) (qL := fun _ => 212) _)).trans hIdC.1) 6).trans
          (by dsimp only [sLP]; omega)
      · have h1 := compOpW_liftStaticC_fs (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
          (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (.base b) .unit))
        exact (le_of_eq h1).trans hIdC.2.1
      · exact compOps_liftStaticC_fs _ hIdC.2.2
    · cases s with
      | bool | index _ =>
          refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hqCoin _) 6).trans (by
              dsimp only [prgZeroMacroBundleExt, prgZeroMacroBundle, sLP, liftStaticC, liftStaticE, macroCompLen, macroExprLen]; omega),
            by dsimp only [prgZeroMacroBundleExt, prgZeroMacroBundle, sWP, liftStaticC, liftStaticE, compOpW, exprOpW]; rfl,
            compOps_liftStaticC_fs _ trivial⟩
      | base b =>
          cases b <;>
            refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hqCoin _) 6).trans (by
                dsimp only [prgZeroMacroBundleExt, prgZeroMacroBundle, sLP, liftStaticC, liftStaticE, macroCompLen, macroExprLen]; omega),
              by dsimp only [prgZeroMacroBundleExt, prgZeroMacroBundle, sWP, liftStaticC, liftStaticE, compOpW, exprOpW]; rfl,
              compOps_liftStaticC_fs _ trivial⟩
  have hIdS := rMacro_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
    (I := slotOtccaTargetIface ℓ Pt)
    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit)
    (fun b => by cases b <;> (dsimp only [macroCompLen, macroExprLen]; omega))
    (fun b => by cases b <;> rfl)
    (fun b => by cases b <;> trivial)
  let sLM : (Imul.withSamp
      (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 6000
    | .inr _ => 230
  let sWM : (Imul.withSamp
      (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 34000
    | .inr _ => 0
  let sSCM : (Imul.withSamp
      (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 10
    | .inr _ => 2
  let Eslot := slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
  let qL100 : (withOpQ (slotOtccaTargetIface ℓ Pt) Eslot (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none)).Tag → ℕ :=
    fun g => match g with
      | .inl g₁ => dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g₁
      | .inr (.inl s) => nomatch s.2
      | .inr (.inr _) => 100
  have hq100 : ∀ g : (slotOtccaTargetIface ℓ Pt).Tag, qL100 (.inr (.inr g)) ≤ 200 :=
    fun _ => by dsimp only [qL100]; omega
  have hMultiSmp : ∀ s,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL100
        ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) + 6 ≤ sLM s ∧
      compOpW (dynOpW (fsOpWS ℓ)) ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ sWM s ∧
      (∀ w, compQWeight w ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = 0) ∧
      compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) + 1 ≤ sSCM s ∧
      34000 * compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ sWM s ∧
      compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ 2 * sSCM s ∧
      CompOps fsSmallHmacOpExt ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) := by
    intro s
    rcases s with u | s
    · cases u
      refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hq100 _) 6).trans ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (Nat.add_le_add_right ((le_of_eq (macroCompLen_liftStaticC_fs (ℓ := ℓ) (Pt := Pt)
          (C := C) (encT := encT) (sL := fun _ => 212) (qL := fun _ => 212) _)).trans hIdS.1) 6).trans
          (by dsimp only [sLM]; omega)
      · have h1 := compOpW_liftStaticC_fs (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
          (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit))
        exact (le_of_eq h1).trans hIdS.2.1
      · intro _; dsimp only [multiMacroBundleExt, multiMacroBundle, sampleIdealComp, sampleU64Comp, liftStaticC, compQWeight]
      · dsimp only [multiMacroBundleExt, multiMacroBundle, sampleIdealComp, sampleU64Comp, liftStaticC, compSmallCtrlNodes, sSCM]; omega
      · dsimp only [multiMacroBundleExt, multiMacroBundle, sampleIdealComp, sampleU64Comp, liftStaticC, compLoopCtrlNodes, sWM]; omega
      · change compVarCount (liftStaticC (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit))) ≤ 2 * 10
        rw [compVarCount_liftStaticC]
        dsimp only [sampleIdealComp, sampleU64Comp,
          saltOfSlotAdExpr, lHeaderExpr, pkLitExpr, signalEncodeSerOnlyExpr, idKeyLitExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.exprWkTop1,
          Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
          Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
          Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk]
        simp only [compVarCount, exprVarCount, exprVarCount_renameM]; omega
      · exact compOps_liftStaticC_fs _ hIdS.2.2
    · cases s with
      | bool | index _ =>
          refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hq100 _) 6).trans (by
              dsimp only [multiMacroBundleExt, multiMacroBundle, sLM, liftStaticC, liftStaticE, macroCompLen, macroExprLen]; omega),
            by dsimp only [multiMacroBundleExt, multiMacroBundle, sWM, liftStaticC, liftStaticE, compOpW, exprOpW]; rfl,
            fun _ => rfl, by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, compSmallCtrlNodes, sSCM]; omega,
            by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, compLoopCtrlNodes, sWM]; omega,
            by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE, compVarCount, exprVarCount, sSCM]; omega,
            compOps_liftStaticC_fs _ trivial⟩
      | base b =>
          cases b <;>
            refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hq100 _) 6).trans (by
                dsimp only [multiMacroBundleExt, multiMacroBundle, sLM, liftStaticC, liftStaticE, macroCompLen, macroExprLen]; omega),
              by dsimp only [multiMacroBundleExt, multiMacroBundle, sWM, liftStaticC, liftStaticE, compOpW, exprOpW]; rfl,
              fun _ => rfl, by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, compSmallCtrlNodes, sSCM]; omega,
              by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, compLoopCtrlNodes, sWM]; omega,
              by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE, compVarCount, exprVarCount, sSCM]; omega,
              compOps_liftStaticC_fs _ trivial⟩
  have hMultiQry : ∀ g,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL100
        ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) + 6 ≤ 250 ∧
      compOpW (dynOpW (fsOpWS ℓ)) ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = 0 ∧
      compQWeight (fun _ => 1) ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = 1 ∧
      compQWeight slotOtccaLenCap ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = otccaTagLenCap g ∧
      compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) + 1 = 2 ∧
      compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = 0 ∧
      compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = 1 ∧
      CompOps fsSmallHmacOpExt ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) := by
    intro g; cases g <;>
      refine ⟨(Nat.add_le_add_right (liftCompLen_fsExt_le_macro200 _ _ _ (fun _ => rfl) hq100 _) 6).trans (by
          dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE, macroCompLen, macroExprLen]; omega),
        by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE, compOpW, exprOpW],
        rfl,
        rfl,
        by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, compSmallCtrlNodes],
        rfl,
        by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE, compVarCount, exprVarCount],
        compOps_liftStaticC_fs _ trivial⟩
  have hSlotLift : ∀ {qTy rTy : HT (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) CryptoVerification.LibsignalSession.LCt}
      {L0 W0 Q0 QLen0 SC0 LC0 V0 : ℕ}
      (src : Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        [qTy, CryptoGames.FSAEAD.Thm5.Costed.stTy] (.prod rTy CryptoGames.FSAEAD.Thm5.Costed.stTy))
      (hW0 : compOpW hybOpWS src + compSQWeight sWM (fun _ => 0) src ≤ W0)
      (hQ0 : compQWeight (fun _ => 1) src ≤ Q0)
      (hQL0 : compQWeight otccaTagLenCap src ≤ QLen0)
      (hSC0 : compSmallCtrlNodes src + compSQWeight sSCM (fun _ => 2) src ≤ SC0)
      (hLC0 : compLoopCtrlNodes src ≤ LC0)
      (hV0 : compVarCount src + compOpW hybOpVarS src +
        compSQWeight (fun s => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
          (fun g => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) src ≤ V0),
      (macroCompLen hybOpLS sLM (fun _ => 250) src ≤ L0 →
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim
            (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤
        L0 + QLen0 + 9 * V0 + 60 * SC0 + 970 * (LC0 + W0 / 34000) + 350) ∧
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)))
        (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim
          (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤
        W0 + 105000 * Q0 ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim
          (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)) := by
    intro qTy rTy L0 W0 Q0 QLen0 SC0 LC0 V0 src hW0 hQ0 hQL0 hSC0 hLC0 hV0
    let cMid := liftFsSlotCompExt ℓ Pt C Dh encPt encT lam
      (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)
    have hEnv : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envSwapFst2
          (S := atomicSig ℓ Pt) (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
          (a := ReductionDsl.MacroLift.mapTy hybBaseTy qTy) (b := hybSessStTy ℓ Pt)
          (r := .tbl (saltSlotStAtomTy ℓ Pt))) := by
      intro u v
      cases v with
      | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var .zero) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
      | succ w =>
          cases w with
          | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var (.succ .zero))) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
          | succ w' => exact nomatch w'
    have hSubL := liftCompLen_substQueryComp_ultra
      (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      Eslot (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
      (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (fun _ => rfl)
      (dynOpLen f8OpL)
      (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
      200
      (fun g => match g with
        | .inl g₁ => dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ)) g₁
        | .inr (.inl s) => nomatch s.2
        | .inr (.inr _) => 100)
      (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
      (fun _ => rfl)
      (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
      (fun s _ e => by
        cases s with
        | bool | index _ =>
            dsimp only [liftBaseSampExt, liftCompLen, ptStbl, Option.isSome]
            simp only [Bool.false_eq_true, ↓reduceDIte]; omega
        | base b =>
            cases b <;>
              (dsimp only [liftBaseSampExt, liftCompLen, ptStbl, Option.isSome]
               simp only [Bool.false_eq_true, ↓reduceDIte]; omega))
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim)
      slotOtccaLenCap
      (fun g => (slotOtccaImplExt_caps hℓ stage qSim chalLen g).1)
      15 le_rfl hEnv
      (by
        rw [liftExprLen_of_qFree _ _ _
          (Expr.snd (Expr.var (Γ := [ReductionDsl.MacroLift.mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero))) rfl]
        dsimp only [tightExprLen]; omega) cMid
    have hMidL : macroCompLen hybOpLS sLM (fun _ => 250) src ≤ L0 →
        liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200
        (fun g => match g with
          | .inl g₁ => dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ)) g₁
          | .inr (.inl s) => nomatch s.2
          | .inr (.inr _) => 100) cMid ≤ L0 := by
      intro hL0
      dsimp only [cMid]
      refine (le_of_eq (congrArg (fun qL => liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200 qL _)
        (by funext g; rcases g with g₁ | (s | g₀) <;> first | rfl | exact nomatch s.2))).trans
        ((le_of_eq (liftCompLen_liftFsSlotCompExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) (W := FsG Pt ℓ) Eslot 200 (fun _ => 100)
          (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src))).trans ?_)
      refine (le_of_eq (show _ = liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL100
        (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src) from
        congrArg (fun qL => liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
          (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL _)
          (by funext g; rcases g with g₁ | (s | g₀) <;> first | rfl | exact nomatch s.2))).trans ?_
      have hOpLSlotM : ∀ o,
          liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
            (fun g => qL100 (.inl g))
            ((multiMacroBundleExt (Pt := Pt) ℓ C encT).opMacro o) + 6 ≤ hybOpLS o := fun o =>
        (hybOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe o).1
      refine (liftCompLen_compilePureComp_le (multiMacroBundleExt (Pt := Pt) ℓ C encT) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL100 src).trans ?_
      exact (macroCompLen_mono hOpLSlotM (fun s => (hMultiSmp s).1) (fun g => (hMultiQry g).1) src).trans hL0
    have hMidQL : compQWeight slotOtccaLenCap cMid ≤ QLen0 := by
      dsimp only [cMid]; rw [compQWeight_liftFsSlotCompExt, compQWeight_compilePureComp]
      have h1 : ∀ {O' : Ops _} {Γ t} (c : Comp O' _ Γ t),
          compSQWeight
            (fun s => compQWeight slotOtccaLenCap ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
            (fun g => compQWeight slotOtccaLenCap ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c =
          compQWeight otccaTagLenCap c := by
        intro O' Γ t c; induction c with
        | ret _ => rfl
        | sample s _ => exact (hMultiSmp s).2.2.1 slotOtccaLenCap
        | query g _ => exact (hMultiQry g).2.2.2.1
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            dsimp only [compSQWeight, compQWeight]; rw [ih1, ih2]
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      rw [h1]; exact hQL0
    have hMidQ1 : compQWeight (fun _ => 1) cMid ≤ Q0 := by
      dsimp only [cMid]; rw [compQWeight_liftFsSlotCompExt, compQWeight_compilePureComp]
      have h1 : ∀ {O' : Ops _} {Γ t} (c : Comp O' _ Γ t),
          compSQWeight
            (fun s => compQWeight (fun _ => 1) ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
            (fun g => compQWeight (fun _ => 1) ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c =
          compQWeight (fun _ => 1) c := by
        intro O' Γ t c; induction c with
        | ret _ => rfl
        | sample s _ => exact (hMultiSmp s).2.2.1 (fun _ => 1)
        | query g _ => exact (hMultiQry g).2.2.1
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            dsimp only [compSQWeight, compQWeight]; rw [ih1, ih2]
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      rw [h1]; exact hQ0
    have hMidSC : compSmallCtrlNodes cMid ≤ SC0 := by
      dsimp only [cMid]; rw [compSmallCtrlNodes_liftFsSlotCompExt, compSmallCtrlNodes_compilePureComp]
      have hsq : ∀ {O' : Ops _} {Γ t} (c : Comp O' _ Γ t),
          compSQWeight
            (fun s => compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) + 1)
            (fun g => compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) + 1) c ≤
          compSQWeight sSCM (fun _ => 2) c := by
        intro O' Γ t c; induction c with
        | ret _ => exact le_rfl
        | sample s _ => exact (hMultiSmp s).2.2.2.1
        | query g _ => exact le_of_eq (hMultiQry g).2.2.2.2.1
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            dsimp only [compSQWeight]; omega
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      have := hsq src; omega
    have hMidLC : compLoopCtrlNodes cMid ≤ LC0 + W0 / 34000 := by
      dsimp only [cMid]; rw [compLoopCtrlNodes_liftFsSlotCompExt, compLoopCtrlNodes_compilePureComp]
      have hsq : ∀ {O' : Ops _} {Γ t} (c : Comp O' _ Γ t),
          34000 * compSQWeight
            (fun s => compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
            (fun g => compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c ≤
          compSQWeight sWM (fun _ => 0) c := by
        intro O' Γ t c; induction c with
        | ret _ => exact Nat.zero_le _
        | sample s _ => exact (hMultiSmp s).2.2.2.2.1
        | query g _ =>
            have h1 := (hMultiQry g).2.2.2.2.2.1
            dsimp only [compSQWeight]; omega
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            dsimp only [compSQWeight]; omega
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      have := hsq src; omega
    have hMidV : compVarCount cMid ≤ V0 := by
      dsimp only [cMid]; rw [compVarCount_liftFsSlotCompExt, compVarCount_compilePureComp]
      have hop : compOpW (fun o => exprVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).opMacro o)) src ≤
          compOpW hybOpVarS src :=
        Computational.Proofs.WordRAM.Session.TightAdviceCore.compOpW_mono
          (w₁ := fun o => exprVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).opMacro o))
          (w₂ := hybOpVarS)
          (fun o => (hybOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe o).2.2.1) src
      omega
    have hSubW := compOpW_substQueryComp_le
      (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := fsaeadHeaderIface ℓ Pt)
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
      (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
      (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
      (fun s _ e => by cases s with | bool | index _ => exact le_rfl | base b => cases b <;> exact le_rfl)
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim)
      0 hEnv (rExpr := Expr.snd (Expr.var (Γ := [ReductionDsl.MacroLift.mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero)))
      (by dsimp only [exprOpW]; exact le_rfl) cMid
    have hMidW : compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))) cMid ≤ W0 := by
      dsimp only [cMid]; rw [compOpW_liftFsSlotCompExt]
      exact (compOpW_compilePureComp_le (multiMacroBundleExt (Pt := Pt) ℓ C encT) (dynOpW (fsOpWS ℓ))
        hybOpWS sWM (fun _ => 0) (fun o => (hybOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe o).2.1)
        (fun s => (hMultiSmp s).2.1) (fun g => le_of_eq (hMultiQry g).2.1) _).trans hW0
    have hQW : compQWeight (fun g => compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)))
        (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g)) cMid ≤ 105000 * Q0 := by
      have h1' : ∀ {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (slotOtccaTargetIface ℓ Pt) Γ t),
          compQWeight (fun g => compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam)))
            (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g)) c ≤
          compQWeight (fun _ => 105000) c := by
        intro Γ t c; induction c with
        | ret _ | sample _ _ => exact le_rfl
        | query g _ => exact (slotOtccaImplExt_caps hℓ stage qSim chalLen g).2.1
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            exact Nat.add_le_add ih1 ih2
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      have h1 := h1' cMid
      have hMul : ∀ (k : ℕ) {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (slotOtccaTargetIface ℓ Pt) Γ t),
          compQWeight (fun _ => k) c = k * compQWeight (fun _ => 1) c := by
        intro k Γ t c; induction c with
        | ret _ | sample _ _ => simp [compQWeight]
        | query _ _ => simp [compQWeight]
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            dsimp only [compQWeight]; rw [ih1, ih2]; ring
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      rw [hMul 105000] at h1
      exact h1.trans (Nat.mul_le_mul_left 105000 hMidQ1)
    have hMidLf := two_mul_compLeafNodes_le cMid
    have hSubLBound : macroCompLen hybOpLS sLM (fun _ => 250) src ≤ L0 →
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (substQueryComp (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
            (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim)
            Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envSwapFst2
            (Expr.snd (Expr.var (Γ := [ReductionDsl.MacroLift.mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero)))
            cMid) ≤
        L0 + QLen0 + 9 * V0 + 60 * SC0 + 970 * (LC0 + W0 / 34000) + 50 := by
      intro hL0
      have hMidL := hMidL hL0
      have hSubL' : liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
            (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200
            (fun g => match g with
              | .inl g₁ => dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ)) g₁
              | .inr (.inl s) => nomatch s.2
              | .inr (.inr _) => 100) cMid +
          compQWeight slotOtccaLenCap cMid + 9 * compVarCount cMid +
          93 * compLeafNodes cMid + 12 * compSmallCtrlNodes cMid +
          915 * compLoopCtrlNodes cMid ≤
        L0 + QLen0 + 9 * V0 + 60 * SC0 + 970 * (LC0 + W0 / 34000) + 50 := by
        omega
      exact hSubL.trans hSubL'
    have hSubWBound : compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam)))
          (substQueryComp (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := fsaeadHeaderIface ℓ Pt)
            (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
            (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim)
            Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envSwapFst2
            (Expr.snd (Expr.var (Γ := [ReductionDsl.MacroLift.mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero)))
            cMid) ≤
        W0 + 105000 * Q0 :=
      hSubW.trans (by have := Nat.add_le_add hMidW hQW; omega)
    dsimp only [cMid] at hSubLBound hSubWBound
    refine ⟨?_, ?_, ?_⟩
    · intro hL0
      dsimp only [liftSlotHybStepExt, liftCompLen]
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
      refine (Nat.add_le_add_right (Nat.add_le_add_right (hSubLBound hL0) _) _).trans ?_
      omega
    · dsimp only [liftSlotHybStepExt, compOpW, exprOpW]
      refine (Nat.add_le_add_right hSubWBound _).trans ?_
      omega
    · refine ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp
        (fun s _ _ he => by cases s with | bool | index _ => exact he | base b => cases b <;> exact he)
        (fun g => (slotOtccaImplExt_caps hℓ stage qSim chalLen g).2.2)
        (Expr.snd (Expr.var (Γ := [ReductionDsl.MacroLift.mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero)))
        (fun _ v => by cases v with | zero => trivial | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
        (by dsimp only [ExprOps]) cMid
        (compOps_liftFsSlotCompExt _
          (compOps_compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) fsSmallHmacOpExt
            (fun o => (hybOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe o).2.2.2) (fun s => (hMultiSmp s).2.2.2.2.2.2)
            (fun g => (hMultiQry g).2.2.2.2.2.2.2) _)),
        by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
  have hRealLift : ∀ {Γ t} {L0 W0 : ℕ}
      (src : Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Iprg.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Γ t)
      (hW0 : compOpW hybOpWS src + compSQWeight sWP (fun _ => 0) src ≤ W0),
      (macroCompLen hybOpLS sLP (fun _ => 0) src ≤ L0 →
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
            (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤ L0) ∧
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)))
        (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
          (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤ W0 ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
          (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) := by
    intro Γ t L0 W0 src hW0
    refine ⟨fun hL0 => ?_, ?_, ?_⟩
    · rw [liftCompLen_liftFsCoinCompExt]
      refine (le_of_eq (show _ = liftCompLen (coinOnlyBaseIface ℓ Pt)
        (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLCoin
        (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src) from
        congrArg (fun qL => liftCompLen (coinOnlyBaseIface ℓ Pt)
          (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
          (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL _)
          (by funext g; rcases g with g₁ | (s | g₀) <;> rfl))).trans ?_
      have hOpLCoin : ∀ o,
          liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
            (fun g => qLCoin (.inl g))
            ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).opMacro o) + 6 ≤ hybOpLS o := fun o =>
        (hybOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe o).1
      have hQryCoin : ∀ g : (Iprg.withSamp
          (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).Tag,
          liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
            (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLCoin
            ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) + 6 ≤ 0 := fun g => nomatch g
      exact (liftCompLen_compilePureComp_le (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
        (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLCoin src).trans
        ((macroCompLen_mono hOpLCoin (fun s => (hPrgSmp s).1) hQryCoin src).trans hL0)
    · rw [compOpW_liftFsCoinCompExt]
      exact (compOpW_compilePureComp_le (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) (dynOpW (fsOpWS ℓ))
        hybOpWS sWP (fun _ => 0) (fun o => (hybOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe o).2.1)
        (fun s => (hPrgSmp s).2.1) (fun g => nomatch g) _).trans hW0
    · exact compOps_liftFsCoinCompExt _
        (compOps_compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) fsSmallHmacOpExt
          (fun o => (hybOpMacroExt_capsS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe o).2.2.2) (fun s => (hPrgSmp s).2.2)
          (fun g => nomatch g) _)
  have hInitR :
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (initRealSessCompExt ℓ Pt C Dh encPt encT lam) ≤ 700 ∧
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)))
        (initRealSessCompExt ℓ Pt C Dh encPt encT lam) = 0 ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (initRealSessCompExt ℓ Pt C Dh encPt encT lam) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [initRealSessCompExt, initHybSessStExprExt, CryptoGames.FSAEAD.Thm5.Costed.initHSE,
        compilePureExpr, liftFsExprExt, liftCompLen, ptStbl, Option.isSome]
      simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen,
        Bool.and_true, ↓reduceIte]
      omega
    · dsimp only [initRealSessCompExt, initHybSessStExprExt, CryptoGames.FSAEAD.Thm5.Costed.initHSE,
        compilePureExpr, liftFsExprExt, compOpW, exprOpW]
    · dsimp only [initRealSessCompExt, initHybSessStExprExt, CompOps]
      exact ⟨trivial, exprOps_liftFsExprExt _ (by
        dsimp only [CryptoGames.FSAEAD.Thm5.Costed.initHSE, compilePureExpr, ExprOps]; trivial)⟩
  have hInitS :
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) ≤ 700 ∧
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)))
        (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) = 0 ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [initSlotSessCompExt, initHybSessStExprExt, emptySaltSlotAtomExpr, liftStaticE,
        CryptoGames.FSAEAD.Thm5.Costed.initHSE, compilePureExpr, liftFsExprExt, liftCompLen,
        ptStbl, Option.isSome]
      simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen,
        Bool.and_true, ↓reduceIte]
      omega
    · dsimp only [initSlotSessCompExt, initHybSessStExprExt, emptySaltSlotAtomExpr, liftStaticE,
        CryptoGames.FSAEAD.Thm5.Costed.initHSE, compilePureExpr, liftFsExprExt, compOpW, exprOpW]
    · dsimp only [initSlotSessCompExt, initHybSessStExprExt, emptySaltSlotAtomExpr, liftStaticE,
        CryptoGames.FSAEAD.Thm5.Costed.initHSE, compilePureExpr, liftFsExprExt, CompOps, ExprOps]
      trivial
  have hSqV : ∀ {O' : Ops _} {Γ t} (c : Comp O' _ Γ t),
      compSQWeight (fun s => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
        (fun g' => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g')) c ≤
      2 * compSQWeight sSCM (fun _ => 2) c := by
    intro O' Γ t c; induction c with
    | ret _ => exact Nat.zero_le _
    | sample s _ =>
        have h1 := (hMultiSmp s).2.2.2.2.2.1
        simp only [compSQWeight]; omega
    | query g' _ =>
        have h1 := (hMultiQry g').2.2.2.2.2.2.1
        simp only [compSQWeight]; omega
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [compSQWeight]; omega
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  let sIdealP : ∀ {Δ}, Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod .nat (.base .ad)) →
      Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Iprg.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.base .ct) := fun a =>
    Comp.sample (O := HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
      (I := Iprg.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
        CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      (Sum.inl (Sum.inr ())) a
  let sIdealM : ∀ {Δ}, Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod .nat (.base .ad)) →
      Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.base .ct) := fun a =>
    Comp.sample (O := HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
      (I := Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
        CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      (Sum.inl ()) a
  let sEncM : ∀ {Δ},
      Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ
        (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.base .ct) := fun iam =>
    .bind (Comp.query (O := HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (I := Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
      (.caseOpt (.var .zero) (sIdealM (.fst (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1 iam)))
        (.ret (.var .zero)))
  let sDecM : ∀ {Δ},
      Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ
        (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (.base .msg)) := fun iae =>
    Comp.query (O := HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
      (I := Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
        CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      CryptoGames.OTCCA.Costed.OtccaTag.dec iae
  have hWrapL : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (opL : O'.Op → ℕ) (sL : I'.smp.Samp → ℕ) (qL : I'.Tag → ℕ)
      (c : Comp O' I' [.prod a b, a, b] t),
      macroCompLen opL sL qL (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) ≤
        macroCompLen opL sL qL c + 60 := by
    intro _ _ _ _ _ _ _ _ opL sL qL c; dsimp only [macroCompLen, macroExprLen]; omega
  have hWrapW : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (opW : O'.Op → ℕ) (c : Comp O' I' [.prod a b, a, b] t),
      compOpW opW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compOpW opW c := by
    intro _ _ _ _ _ _ _ _ opW c; dsimp only [compOpW, exprOpW]; omega
  have hWrapSW : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ) (c : Comp O' I' [.prod a b, a, b] t),
      compSQWeight sW qW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compSQWeight sW qW c := by
    intro _ _ _ _ _ _ _ _ sW qW c; dsimp only [compSQWeight]; omega
  have hWrapQ : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (qW : I'.Tag → ℕ) (c : Comp O' I' [.prod a b, a, b] t),
      compQWeight qW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compQWeight qW c := by
    intro _ _ _ _ _ _ _ _ qW c; dsimp only [compQWeight]; omega
  have hWrapSC : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (c : Comp O' I' [.prod a b, a, b] t),
      compSmallCtrlNodes (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) =
        compSmallCtrlNodes c + 2 := by
    intro _ _ _ _ _ _ _ _ c; dsimp only [compSmallCtrlNodes]; omega
  have hWrapLC : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (c : Comp O' I' [.prod a b, a, b] t),
      compLoopCtrlNodes (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) =
        compLoopCtrlNodes c := by
    intro _ _ _ _ _ _ _ _ c; dsimp only [compLoopCtrlNodes]; omega
  have hWrapV : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (c : Comp O' I' [.prod a b, a, b] t),
      compVarCount (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) =
        compVarCount c + 2 := by
    intro _ _ _ _ _ _ _ _ c; dsimp only [compVarCount, exprVarCount]; omega
  have hWrap1L : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (opL : O'.Op → ℕ) (sL : I'.smp.Samp → ℕ) (qL : I'.Tag → ℕ)
      (c : Comp O' I' [b, a, b] t),
      macroCompLen opL sL qL (.bind (.ret (.var (.succ .zero))) c) ≤
        macroCompLen opL sL qL c + 20 := by
    intro _ _ _ _ _ _ _ _ opL sL qL c; dsimp only [macroCompLen, macroExprLen]; omega
  have hWrap1W : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (opW : O'.Op → ℕ) (c : Comp O' I' [b, a, b] t),
      compOpW opW (.bind (.ret (.var (.succ .zero))) c) = compOpW opW c := by
    intro _ _ _ _ _ _ _ _ opW c; dsimp only [compOpW, exprOpW]; omega
  have hWrap1SW : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ) (c : Comp O' I' [b, a, b] t),
      compSQWeight sW qW (.bind (.ret (.var (.succ .zero))) c) = compSQWeight sW qW c := by
    intro _ _ _ _ _ _ _ _ sW qW c; dsimp only [compSQWeight]; omega
  have hIdP : ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod .nat (.base .ad))),
      macroCompLen hybOpLS sLP (fun _ => 0) (sIdealP e) ≤ macroExprLen hybOpLS e + 6000 ∧
      compOpW hybOpWS (sIdealP e) + compSQWeight sWP (fun _ => 0) (sIdealP e) ≤ exprOpW hybOpWS e + 34000 ∧
      compQWeight (fun _ => 1) (sIdealP e) = 0 ∧
      compSmallCtrlNodes (sIdealP e) + compSQWeight (fun _ => 1) (fun _ => 1) (sIdealP e) ≤ 11 ∧
      compLoopCtrlNodes (sIdealP e) = 0 ∧
      compVarCount (sIdealP e) + compOpW hybOpVarS (sIdealP e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20 :=
    fun _ => ⟨le_rfl, le_rfl, rfl, by show 1 + 1 ≤ 11; decide, rfl, Nat.le_add_right _ _⟩
  have hSpecP : ∀ sEnc, some (fun {Δ} x => sIdealP (Δ := Δ) (.fst x)) = some sEnc →
      ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        macroCompLen hybOpLS sLP (fun _ => 0) (sEnc e) ≤ 2 * macroExprLen hybOpLS e + 6400 ∧
        compOpW hybOpWS (sEnc e) + compSQWeight sWP (fun _ => 0) (sEnc e) ≤ 2 * exprOpW hybOpWS e + 34000 ∧
        compQWeight (fun _ => 1) (sEnc e) ≤ 1 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight (fun _ => 1) (fun _ => 1) (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30 := by
    intro _ h _ e; cases h
    exact ⟨by show macroExprLen hybOpLS e + 21 + 6000 ≤ 2 * macroExprLen hybOpLS e + 6400; omega,
      by show exprOpW hybOpWS e + 34000 ≤ 2 * exprOpW hybOpWS e + 34000; omega,
      Nat.zero_le _, by show 1 + 1 ≤ 17; decide, rfl,
      by show exprVarCount e + exprOpW hybOpVarS e ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30; omega⟩
  have hIdM : ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod .nat (.base .ad))),
      macroCompLen hybOpLS sLM (fun _ => 250) (sIdealM e) ≤ macroExprLen hybOpLS e + 6000 ∧
      compOpW hybOpWS (sIdealM e) + compSQWeight sWM (fun _ => 0) (sIdealM e) ≤ exprOpW hybOpWS e + 34000 ∧
      compQWeight (fun _ => 1) (sIdealM e) = 0 ∧
      compSmallCtrlNodes (sIdealM e) + compSQWeight sSCM (fun _ => 2) (sIdealM e) ≤ 11 ∧
      compLoopCtrlNodes (sIdealM e) = 0 ∧
      compVarCount (sIdealM e) + compOpW hybOpVarS (sIdealM e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20 :=
    fun _ => ⟨le_rfl, le_rfl, rfl, by show 1 + 10 ≤ 11; decide, rfl, Nat.le_add_right _ _⟩
  have hSpecM : ∀ sEnc, some (fun {Δ} x => sEncM (Δ := Δ) x) = some sEnc →
      ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        macroCompLen hybOpLS sLM (fun _ => 250) (sEnc e) ≤ 2 * macroExprLen hybOpLS e + 6400 ∧
        compOpW hybOpWS (sEnc e) + compSQWeight sWM (fun _ => 0) (sEnc e) ≤ 2 * exprOpW hybOpWS e + 34000 ∧
        compQWeight (fun _ => 1) (sEnc e) ≤ 1 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight sSCM (fun _ => 2) (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30 := by
    intro _ h Δ e; cases h
    refine ⟨?_, ?_, le_rfl, by show 5 + 12 ≤ 17; decide, rfl, ?_⟩
    · have hR := macroExprLen_renameM hybOpLS
        (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun {_} v => Var.succ v) e
      change (macroExprLen hybOpLS e + 250) + (6 + (macroExprLen hybOpLS (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun {_} v => Var.succ v) e) + 21 + 6000) + 6 + 33) + 6 ≤ _
      rw [hR]; omega
    · have hR := exprOpW_renameM hybOpWS
        (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun {_} v => Var.succ v) e
      change (exprOpW hybOpWS e + (0 + (exprOpW hybOpWS (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun {_} v => Var.succ v) e) + 0))) + (0 + (34000 + 0)) ≤ _
      rw [hR]; omega
    · have hRV := exprVarCount_renameM
        (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun {_} v => Var.succ v) e
      have hRO := exprOpW_renameM hybOpVarS
        (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun {_} v => Var.succ v) e
      change (exprVarCount e + (1 + exprVarCount (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun {_} v => Var.succ v) e) + 1)) +
        (exprOpW hybOpVarS e + (0 + (exprOpW hybOpVarS (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun {_} v => Var.succ v) e) + 0))) ≤ _
      rw [hRV, hRO]; omega
  have hDecP : ∀ sDec, some (fun {Δ} (_ : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))) =>
        Comp.ret (O := HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (I := Iprg.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) (Γ := Δ)
        (Expr.none (t := .base CryptoGames.FSAEAD.Costed.FSort.msg))) = some sDec →
      ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        macroCompLen hybOpLS sLP (fun _ => 0) (sDec e) ≤ macroExprLen hybOpLS e + 250 ∧
        compOpW hybOpWS (sDec e) + compSQWeight sWP (fun _ => 0) (sDec e) ≤ exprOpW hybOpWS e ∧
        compQWeight (fun _ => 1) (sDec e) ≤ 1 ∧
        compSmallCtrlNodes (sDec e) + compSQWeight (fun _ => 1) (fun _ => 1) (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5 := by
    intro _ h _ _; cases h
    exact ⟨by show 4 ≤ _ + 250; omega, Nat.zero_le _, Nat.zero_le _, by show 1 + 0 ≤ 5; decide, rfl, Nat.zero_le _⟩
  have hDecM : ∀ sDec, some (fun {Δ} x => sDecM (Δ := Δ) x) = some sDec →
      ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        macroCompLen hybOpLS sLM (fun _ => 250) (sDec e) ≤ macroExprLen hybOpLS e + 250 ∧
        compOpW hybOpWS (sDec e) + compSQWeight sWM (fun _ => 0) (sDec e) ≤ exprOpW hybOpWS e ∧
        compQWeight otccaTagLenCap (sDec e) ≤ 13000 ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSCM (fun _ => 2) (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5 := by
    intro _ h _ e; cases h
    exact ⟨by change macroExprLen hybOpLS e + 250 ≤ macroExprLen hybOpLS e + 250; omega,
      by change exprOpW hybOpWS e + 0 ≤ exprOpW hybOpWS e; omega, le_rfl,
      by show 1 + 2 ≤ 5; decide, rfl, by change exprVarCount e + exprOpW hybOpVarS e ≤ _; omega⟩
  have hSlotCapLe : ∀ {O' : Ops _} {Γ t}
      (c : Comp O' (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
        CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Γ t),
      compQWeight otccaTagLenCap c ≤ 18000 * compQWeight (fun _ => 1) c := by
    intro O' Γ t c; induction c with
    | ret _ | sample _ _ => exact Nat.zero_le _
    | query g _ => cases g <;> (dsimp only [compQWeight, otccaTagLenCap]; omega)
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [compQWeight]; omega
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  have hSlotCapGe : ∀ {O' : Ops _} {Γ t}
      (c : Comp O' (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
        CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Γ t),
      13000 * compQWeight (fun _ => 1) c ≤ compQWeight otccaTagLenCap c := by
    intro O' Γ t c; induction c with
    | ret _ | sample _ _ => exact Nat.zero_le _
    | query g _ => cases g <;> (dsimp only [compQWeight, otccaTagLenCap]; omega)
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [compQWeight]; omega
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  intro g
  have hChG := hCh (toFsTag g)
  cases g with
  | tr =>
      dsimp only [toFsTag] at hChG
      obtain ⟨hlR, hwR, _, _, _, _⟩ := rHyb_transmit_caps
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Iprg) (sL := sLP) (sW := sWP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qSC := fun _ => 1)
        (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps jPosR mSlotR
        sIdealP hIdP (some (fun x => sIdealP (.fst x))) hSpecP
      obtain ⟨hRealL, hRealW, hRealH⟩ :
          (macroCompLen hybOpLS sLP (fun _ => 0)
            (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
              (CryptoGames.FSAEAD.Thm5.Costed.transmitBody
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
                maxForwardJumps jPosR mSlotR sIdealP (some (fun x => sIdealP (.fst x))))) ≤ 38000 + 60 →
          liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
              (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (dynOpLen f8OpL) 200
              (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
                (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
                (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
                (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
              (realTrStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 38000 + 60) ∧
          compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (realTrStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 155000 ∧
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam))
            (realTrStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) := hRealLift
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
          (CryptoGames.FSAEAD.Thm5.Costed.transmitBody
            (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
            maxForwardJumps jPosR mSlotR sIdealP (some (fun x => sIdealP (.fst x)))))
        ((Nat.add_le_add (hWrapW _ _).le (hWrapSW _ _ _).le).trans hwR)
      obtain ⟨hlS, hwS, hqS, hscS, hlcS, hvS⟩ := rHyb_transmit_caps
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Imul) (sL := sLM) (sW := sWM) (sSC := sSCM) (qL := fun _ => 250) (qW := fun _ => 0) (qSC := fun _ => 2)
        (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps N N
        sIdealM hIdM (some sEncM) hSpecM
      have hSlot0 := hSlotLift (L0 := 38000 + 60)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
          (CryptoGames.FSAEAD.Thm5.Costed.transmitBody
            (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
            maxForwardJumps N N sIdealM (some sEncM)))
        ((Nat.add_le_add (hWrapW _ _).le (hWrapSW _ _ _).le).trans hwS)
        ((hWrapQ _ _).le.trans hqS)
        ((hSlotCapLe _).trans ((Nat.mul_le_mul_left 18000 ((hWrapQ _ _).le.trans hqS)).trans (by decide : 18000 * 1 ≤ 18000)))
        ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
        ((hWrapLC _).le.trans hlcS)
        (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
          ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
      obtain ⟨hSlotL, hSlotW, hSlotH⟩ :
          (macroCompLen hybOpLS sLM (fun _ => 250)
            (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
              (CryptoGames.FSAEAD.Thm5.Costed.transmitBody
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
                maxForwardJumps N N sIdealM (some sEncM))) ≤ 38000 + 60 →
          liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
              (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (dynOpLen f8OpL) 200
              (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
                (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
                (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
                (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
              (slotTrStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤
            (38000 + 60) + 18000 + 9 * ((320 + 2) + 2 * 85) + 60 * (85 + 2) +
              970 * (2 + 155000 / 34000) + 350) ∧
          compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (slotTrStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤ 155000 + 105000 * 1 ∧
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam))
            (slotTrStepExt ℓ Pt C Dh encPt encT lam stage qSim N) := hSlot0
      dsimp only [N, qSim, jPosR, mSlotR] at hRealW hRealH hSlotW hSlotH
      refine ⟨fun _hbqS hbN => ?_, ?_, ?_⟩
      · have hRealL := hRealL ((hWrapL _ _ _ _).trans (Nat.add_le_add_right (hlR hbM1 (hbJR hbN) (hbSR hbN)) 60))
        have hSlotL := hSlotL ((hWrapL _ _ _ _).trans (Nat.add_le_add_right (hlS hbM1 hbN hbN) 60))
        dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
        cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            toFsTag, routerQLenCap]
           simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
             dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]
           omega)
      · cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealW
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            toFsTag, routerQOpWCap]
           simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]
           omega)
      · cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealH
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag]
           simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps,
             Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM,
             hInitR.2.2, hInitS.2.2, hRealH, hSlotH, and_self])
  | ch =>
      dsimp only [toFsTag] at hChG
      obtain ⟨hlR, hwR, _, _, _, _⟩ := rHyb_challenge_caps
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Iprg) (sL := sLP) (sW := sWP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qSC := fun _ => 1)
        (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps jPosR mSlotR
        sIdealP hIdP (some (fun x => sIdealP (.fst x))) hSpecP
      obtain ⟨hRealL, hRealW, hRealH⟩ :
          (macroCompLen hybOpLS sLP (fun _ => 0)
            (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
              (CryptoGames.FSAEAD.Thm5.Costed.challengeBody
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
                maxForwardJumps jPosR mSlotR sIdealP (some (fun x => sIdealP (.fst x))))) ≤ 39000 + 60 →
          liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
              (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (dynOpLen f8OpL) 200
              (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
                (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
                (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
                (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
              (realChStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 39000 + 60) ∧
          compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (realChStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 150000 ∧
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam))
            (realChStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) := hRealLift
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
          (CryptoGames.FSAEAD.Thm5.Costed.challengeBody
            (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
            maxForwardJumps jPosR mSlotR sIdealP (some (fun x => sIdealP (.fst x)))))
        ((Nat.add_le_add (hWrapW _ _).le (hWrapSW _ _ _).le).trans hwR)
      obtain ⟨hlS, hwS, hqS, hscS, hlcS, hvS⟩ := rHyb_challenge_caps
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Imul) (sL := sLM) (sW := sWM) (sSC := sSCM) (qL := fun _ => 250) (qW := fun _ => 0) (qSC := fun _ => 2)
        (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps N N
        sIdealM hIdM (some sEncM) hSpecM
      have hSlot0 := hSlotLift (L0 := 39000 + 60)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
          (CryptoGames.FSAEAD.Thm5.Costed.challengeBody
            (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
            maxForwardJumps N N sIdealM (some sEncM)))
        ((Nat.add_le_add (hWrapW _ _).le (hWrapSW _ _ _).le).trans hwS)
        ((hWrapQ _ _).le.trans hqS)
        ((hSlotCapLe _).trans ((Nat.mul_le_mul_left 18000 ((hWrapQ _ _).le.trans hqS)).trans (by decide : 18000 * 1 ≤ 18000)))
        ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
        ((hWrapLC _).le.trans hlcS)
        (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
          ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
      obtain ⟨hSlotL, hSlotW, hSlotH⟩ :
          (macroCompLen hybOpLS sLM (fun _ => 250)
            (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
              (CryptoGames.FSAEAD.Thm5.Costed.challengeBody
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
                maxForwardJumps N N sIdealM (some sEncM))) ≤ 39000 + 60 →
          liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
              (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (dynOpLen f8OpL) 200
              (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
                (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
                (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
                (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
              (slotChStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤
            (39000 + 60) + 18000 + 9 * ((320 + 2) + 2 * 90) + 60 * (90 + 2) +
              970 * (2 + 150000 / 34000) + 350) ∧
          compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (slotChStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤ 150000 + 105000 * 1 ∧
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam))
            (slotChStepExt ℓ Pt C Dh encPt encT lam stage qSim N) := hSlot0
      dsimp only [N, qSim, jPosR, mSlotR] at hRealW hRealH hSlotW hSlotH
      refine ⟨fun _hbqS hbN => ?_, ?_, ?_⟩
      · have hRealL := hRealL ((hWrapL _ _ _ _).trans (Nat.add_le_add_right (hlR hbM1 (hbJR hbN) (hbSR hbN)) 60))
        have hSlotL := hSlotL ((hWrapL _ _ _ _).trans (Nat.add_le_add_right (hlS hbM1 hbN hbN) 60))
        dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
        cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            toFsTag, routerQLenCap]
           simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
             dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]
           omega)
      · cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealW
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            toFsTag, routerQOpWCap]
           simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]
           omega)
      · cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealH
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag]
           simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps,
             Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM,
             hInitR.2.2, hInitS.2.2, hRealH, hSlotH, and_self])
  | cs =>
      dsimp only [toFsTag] at hChG
      obtain ⟨hlR, hwR⟩ := rHyb_corruptSender_caps
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Iprg) (sL := sLP) (sW := sWP) (qL := fun _ => 0) (qW := fun _ => 0)
        (fun _ => le_rfl) (fun _ => rfl) qSim la
      obtain ⟨hRealL, hRealW, hRealH⟩ :
          (macroCompLen hybOpLS sLP (fun _ => 0)
            (.bind (.ret (.var (.succ .zero)))
              (CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (I₀ := Iprg)
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1 qSim la)) ≤ 9800 + 20 →
          liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
              (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (dynOpLen f8OpL) 200
              (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
                (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
                (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
                (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
              (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la) ≤ 9800 + 20) ∧
          compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la) ≤ 20000 ∧
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam))
            (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la) := hRealLift
        (.bind (.ret (.var (.succ .zero)))
          (CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (I₀ := Iprg)
            (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1 qSim la))
        ((Nat.add_le_add (hWrap1W _ _).le (hWrap1SW _ _ _).le).trans hwR)
      dsimp only [qSim] at hRealW hRealH
      refine ⟨fun hbqS _hbN => ?_, ?_, ?_⟩
      · have hRealL := hRealL ((hWrap1L _ _ _ _).trans (Nat.add_le_add_right (hlR hbqS) 20))
        dsimp only [qSim] at hRealL
        cases stage <;>
          (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            slotCsStepExt, toFsTag, routerQLenCap]
           simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
             dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]
           omega)
      · cases stage <;>
          (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            slotCsStepExt, toFsTag, routerQOpWCap]
           simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]
           omega)
      · cases stage <;>
          (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            slotCsStepExt, toFsTag]
           simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps,
             Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM,
             hInitR.2.2, hInitS.2.2, hRealH, and_self])
  | cr =>
      dsimp only [toFsTag] at hChG
      refine ⟨fun _ _ => ?_, ?_, ?_⟩
      · cases stage <;>
          (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            realCrStep, slotCrStep, liftStaticC, liftStaticE, toFsTag, routerQLenCap]
           simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
             dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]
           omega)
      · cases stage <;>
          (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            realCrStep, slotCrStep, liftStaticC, liftStaticE, toFsTag, routerQOpWCap]
           simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]
           omega)
      · cases stage <;>
          (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            realCrStep, slotCrStep, liftStaticC, liftStaticE, toFsTag]
           simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps,
             Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM,
             hInitR.2.2, hInitS.2.2, and_self])
  | dl =>
      dsimp only [toFsTag] at hChG
      obtain ⟨hlR, hwR, _, _, _, _⟩ := rHyb_deliver_caps
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Iprg) (sL := sLP) (sW := sWP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qSC := fun _ => 1)
        (qW1 := fun _ => 1) (qStep := 1)
        (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps qSim jPosR mSlotR la
        (some (fun _ => .ret .none)) hDecP
      have hReal0 := hRealLift (L0 := 46800 + 60)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
          (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := Iprg)
            (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
            maxForwardJumps qSim jPosR mSlotR la (some (fun _ => .ret .none))))
        ((Nat.add_le_add (hWrapW _ _).le (hWrapSW _ _ _).le).trans hwR)
      obtain ⟨hRealL, hRealW, hRealH⟩ :
          (macroCompLen hybOpLS sLP (fun _ => 0)
            (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
              (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := Iprg)
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
                maxForwardJumps qSim jPosR mSlotR la (some (fun _ => .ret .none)))) ≤ 46800 + 60 →
          liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
              (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (dynOpLen f8OpL) 200
              (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
                (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
                (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
                (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
              (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤ 46800 + 60) ∧
          compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤ 90000 ∧
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam))
            (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) := hReal0
      obtain ⟨hlS, hwS, hqS, hscS, hlcS, hvS⟩ := rHyb_deliver_caps
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Imul) (sL := sLM) (sW := sWM) (sSC := sSCM) (qL := fun _ => 250) (qW := fun _ => 0) (qSC := fun _ => 2)
        (qW1 := otccaTagLenCap) (qStep := 13000)
        (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps qSim N N la
        (some (fun x => sDecM x)) hDecM
      have hq1Of2 : ∀ {O' : Ops _} {Γ' t'}
          (c : Comp O' (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
            (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
            CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Γ' t'),
          compQWeight otccaTagLenCap c ≤ 2 * 13000 → compQWeight (fun _ => 1) c ≤ 2 :=
        fun c h => by have := hSlotCapGe c; omega
      have hSlot0 := hSlotLift (L0 := 46800 + 60)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
          (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := Imul)
            (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
            maxForwardJumps qSim N N la (some (fun x => sDecM x))))
        ((Nat.add_le_add (hWrapW _ _).le (hWrapSW _ _ _).le).trans hwS)
        ((hWrapQ _ _).le.trans (hq1Of2 _ hqS))
        ((hWrapQ _ _).le.trans hqS)
        ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
        ((hWrapLC _).le.trans hlcS)
        (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
          ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
      obtain ⟨hSlotL, hSlotW, hSlotH⟩ :
          (macroCompLen hybOpLS sLM (fun _ => 250)
            (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
              (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := Imul)
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
                maxForwardJumps qSim N N la (some (fun x => sDecM x)))) ≤ 46800 + 60 →
          liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
              (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (dynOpLen f8OpL) 200
              (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
                (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
                (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
                (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
              (slotDlStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤
            (46800 + 60) + (2 * 13000) + 9 * ((660 + 2) + 2 * 105) + 60 * (105 + 2) +
              970 * (4 + 90000 / 34000) + 350) ∧
          compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (slotDlStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤ 90000 + 105000 * 2 ∧
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam))
            (slotDlStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) := hSlot0
      dsimp only [N, qSim, jPosR, mSlotR] at hRealW hRealH hSlotW hSlotH
      have hPubL : ∀ {sTy : Ty (atomicSig ℓ Pt)},
          liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (dynOpQL (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
                (f8OpQL (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
                (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
                (.snd (.snd (.var .zero)))))) ≤ 2100 ∧
          exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
              (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
              (.snd (.snd (.var .zero)))))) ≤ 7300 ∧
          ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam))
            (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
              (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
              (.snd (.snd (.var .zero)))))) := by
        intro sTy
        have hEqLift : liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
            (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
            (.snd (.snd (.var .zero))))) =
            liftFsExprExt ℓ Pt C Dh encPt encT lam (liftStaticE (lPubOfExpr ℓ Pt C encT
              (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
              (.snd (.snd (.var .zero))))) := rfl
        rw [hEqLift]
        obtain ⟨hlp, hwp, hhp⟩ := rMacro_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
          (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
          (.snd (.snd (.var .zero))) trivial
        dsimp only [macroExprLen, exprOpW] at hlp hwp
        refine ⟨?_, ?_, exprOps_liftFsExprExt _ (exprOps_liftStaticE_fs _ hhp)⟩
        · rw [liftExprLen_liftFsExprExt]
          refine (liftExprLen_fsExt_le_macroS pe _).trans ?_
          rw [macroExprLen_liftStaticE_fs]; omega
        · rw [exprOpW_liftFsExprExt, exprOpW_liftStaticE]; exact hwp.trans (by omega)
      have hMapL : ∀ (sTy : Ty (atomicSig ℓ Pt)),
          let Γm : List (Ty (atomicSig ℓ Pt)) :=
            [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) sTy, .prod fig8PubAdT lctT,
             sTy, .opt sTy, lpubT, (fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)]
          tightExprLen (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm)
                (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) ≤ 400 ∧
          qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm)
                (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) = true ∧
          exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm)
              (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) = 0 := by
        intro sTy Γm
        refine ⟨?_, ?_, ?_⟩
        · rw [tightExprLen_liftStaticE_f8]
          simp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1,
            tightExprLen, tightExprLen_renameM]; omega
        · rw [qFree_liftStaticE_f8]
          simp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1,
            qFree, qFree_renameM, Bool.and_self]
        · rw [exprOpW_liftStaticE]; dsimp only [dynOpW]
          simp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1,
            exprOpW, exprOpW_renameM]
      have hPR := hPubL (sTy := hybSessStTy ℓ Pt)
      have hPS := hPubL (sTy := slotSessStTy ℓ Pt)
      have hMR := hMapL (hybSessStTy ℓ Pt)
      have hMS := hMapL (slotSessStTy ℓ Pt)
      refine ⟨fun _hbqS hbN => ?_, ?_, ?_⟩
      · have hRealL := hRealL ((hWrapL _ _ _ _).trans (Nat.add_le_add_right (hlR hbM hbM1 (hbJR hbN) (hbSR hbN)) 60))
        have hSlotL := hSlotL ((hWrapL _ _ _ _).trans (Nat.add_le_add_right (hlS hbM hbM1 hbN hbN) 60))
        dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
        cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            toFsTag, routerQLenCap]
           simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
             dynTagQL_f8WithChalLen_inl]
           have hPR' := hPR.1; have hPS' := hPS.1
           have hMR' := hMR.1; have hMS' := hMS.1
           have hMQ1 := hMR.2.1; have hMQ2 := hMS.2.1
           simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, hMQ1, hMQ2, ↓reduceIte]
           have hqP : ∀ b : Bool, (if b = true then 21 else 33) ≤ 33 := fun b => by cases b <;> simp
           have hqPR := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
             (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
               (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (hybSessStTy ℓ Pt))])
               (.snd (.snd (.var .zero)))))))
           have hqPS := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
             (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
               (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (slotSessStTy ℓ Pt))])
               (.snd (.snd (.var .zero)))))))
           have hQChal : dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
               (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
               (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
               (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
               (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)
               (.inr (.inr FSAEADTag.dl)) = chalLen .dl := rfl
           rw [hQChal]
           omega)
      · cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealW
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            toFsTag, routerQOpWCap]
           simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]
           have hPR' := hPR.2.1; have hPS' := hPS.2.1; have hMR' := hMR.2.2; have hMS' := hMS.2.2
           omega)
      · have hMapO : ∀ {Γ} (e1 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (fsRrT PlainT)))
            (e2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ lpubT),
            ExprOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
              (encPt := encPt) (encT := encT) (lam := lam) o = true) e1 →
            ExprOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
              (encPt := encPt) (encT := encT) (lam := lam) o = true) e2 →
            ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
              (encT := encT) (lam := lam))
              (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam e1 e2)) := by
          intro Γ e1 e2 h1 h2
          exact exprOps_liftStaticE_fig8 _ (by
            dsimp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1]
            simp only [ExprOps, Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM,
              h1, h2, and_self])
        have hMapOR := hMapO (Γ := [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) (hybSessStTy ℓ Pt),
          .prod fig8PubAdT lctT, hybSessStTy ℓ Pt, .opt (hybSessStTy ℓ Pt), lpubT,
          (fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (hybSessStTy ℓ Pt))])
          (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) trivial trivial
        have hMapOS := hMapO (Γ := [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) (slotSessStTy ℓ Pt),
          .prod fig8PubAdT lctT, slotSessStTy ℓ Pt, .opt (slotSessStTy ℓ Pt), lpubT,
          (fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (slotSessStTy ℓ Pt))])
          (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) trivial trivial
        cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealH
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag]
           simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps,
             Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM,
             hInitR.2.2, hInitS.2.2, hRealH, hSlotH, hPR.2.2, hPS.2.2,
             hMapOR, hMapOS, and_self])
  | ij =>
      dsimp only [toFsTag] at hChG
      obtain ⟨hlR, hwR, _, _, _, _⟩ := rHyb_inject_caps
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Iprg) (sL := sLP) (sW := sWP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qSC := fun _ => 1)
        (qW1 := fun _ => 1) (qStep := 1)
        (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps qSim jPosR mSlotR la
        (some (fun _ => .ret .none)) hDecP
      have hReal0 := hRealLift (L0 := 43800 + 60)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
          (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := Iprg)
            (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
            maxForwardJumps qSim jPosR mSlotR la (some (fun _ => .ret .none))))
        ((Nat.add_le_add (hWrapW _ _).le (hWrapSW _ _ _).le).trans hwR)
      obtain ⟨hRealL, hRealW, hRealH⟩ :
          (macroCompLen hybOpLS sLP (fun _ => 0)
            (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
              (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := Iprg)
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
                maxForwardJumps qSim jPosR mSlotR la (some (fun _ => .ret .none)))) ≤ 43800 + 60 →
          liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
              (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (dynOpLen f8OpL) 200
              (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
                (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
                (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
                (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
              (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤ 43800 + 60) ∧
          compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤ 90000 ∧
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam))
            (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) := hReal0
      obtain ⟨hlS, hwS, hqS, hscS, hlcS, hvS⟩ := rHyb_inject_caps
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Imul) (sL := sLM) (sW := sWM) (sSC := sSCM) (qL := fun _ => 250) (qW := fun _ => 0) (qSC := fun _ => 2)
        (qW1 := otccaTagLenCap) (qStep := 13000)
        (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps qSim N N la
        (some (fun x => sDecM x)) hDecM
      have hq1Of2 : ∀ {O' : Ops _} {Γ' t'}
          (c : Comp O' (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
            (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
            CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Γ' t'),
          compQWeight otccaTagLenCap c ≤ 2 * 13000 → compQWeight (fun _ => 1) c ≤ 2 :=
        fun c h => by have := hSlotCapGe c; omega
      have hSlot0 := hSlotLift (L0 := 43800 + 60)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
          (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := Imul)
            (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
            maxForwardJumps qSim N N la (some (fun x => sDecM x))))
        ((Nat.add_le_add (hWrapW _ _).le (hWrapSW _ _ _).le).trans hwS)
        ((hWrapQ _ _).le.trans (hq1Of2 _ hqS))
        ((hWrapQ _ _).le.trans hqS)
        ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
        ((hWrapLC _).le.trans hlcS)
        (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
          ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
      obtain ⟨hSlotL, hSlotW, hSlotH⟩ :
          (macroCompLen hybOpLS sLM (fun _ => 250)
            (.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
              (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := Imul)
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
                maxForwardJumps qSim N N la (some (fun x => sDecM x)))) ≤ 43800 + 60 →
          liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
              (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (dynOpLen f8OpL) 200
              (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
                (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
                (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
                (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
              (slotIjStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤
            (43800 + 60) + (2 * 13000) + 9 * ((650 + 2) + 2 * 105) + 60 * (105 + 2) +
              970 * (4 + 90000 / 34000) + 350) ∧
          compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (slotIjStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤ 90000 + 105000 * 2 ∧
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam))
            (slotIjStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) := hSlot0
      dsimp only [N, qSim, jPosR, mSlotR] at hRealW hRealH hSlotW hSlotH
      have hPubL : ∀ {sTy : Ty (atomicSig ℓ Pt)},
          liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (dynOpQL (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
                (f8OpQL (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
                (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
                (.snd (.snd (.var .zero)))))) ≤ 2100 ∧
          exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
              (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
              (.snd (.snd (.var .zero)))))) ≤ 7300 ∧
          ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam))
            (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
              (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
              (.snd (.snd (.var .zero)))))) := by
        intro sTy
        have hEqLift : liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
            (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
            (.snd (.snd (.var .zero))))) =
            liftFsExprExt ℓ Pt C Dh encPt encT lam (liftStaticE (lPubOfExpr ℓ Pt C encT
              (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
              (.snd (.snd (.var .zero))))) := rfl
        rw [hEqLift]
        obtain ⟨hlp, hwp, hhp⟩ := rMacro_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
          (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
          (.snd (.snd (.var .zero))) trivial
        dsimp only [macroExprLen, exprOpW] at hlp hwp
        refine ⟨?_, ?_, exprOps_liftFsExprExt _ (exprOps_liftStaticE_fs _ hhp)⟩
        · rw [liftExprLen_liftFsExprExt]
          refine (liftExprLen_fsExt_le_macroS pe _).trans ?_
          rw [macroExprLen_liftStaticE_fs]; omega
        · rw [exprOpW_liftFsExprExt, exprOpW_liftStaticE]; exact hwp.trans (by omega)
      have hMapL : ∀ (sTy : Ty (atomicSig ℓ Pt)),
          let Γm : List (Ty (atomicSig ℓ Pt)) :=
            [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) sTy, .prod fig8PubAdT lctT,
             sTy, .opt sTy, lpubT, (fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)]
          tightExprLen (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm)
                (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) ≤ 400 ∧
          qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm)
                (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) = true ∧
          exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)))
            (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm)
              (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) = 0 := by
        intro sTy Γm
        refine ⟨?_, ?_, ?_⟩
        · rw [tightExprLen_liftStaticE_f8]
          simp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1,
            tightExprLen, tightExprLen_renameM]; omega
        · rw [qFree_liftStaticE_f8]
          simp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1,
            qFree, qFree_renameM, Bool.and_self]
        · rw [exprOpW_liftStaticE]; dsimp only [dynOpW]
          simp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1,
            exprOpW, exprOpW_renameM]
      have hPR := hPubL (sTy := hybSessStTy ℓ Pt)
      have hPS := hPubL (sTy := slotSessStTy ℓ Pt)
      have hMR := hMapL (hybSessStTy ℓ Pt)
      have hMS := hMapL (slotSessStTy ℓ Pt)
      refine ⟨fun _hbqS hbN => ?_, ?_, ?_⟩
      · have hRealL := hRealL ((hWrapL _ _ _ _).trans (Nat.add_le_add_right (hlR hbM hbM1 (hbJR hbN) (hbSR hbN)) 60))
        have hSlotL := hSlotL ((hWrapL _ _ _ _).trans (Nat.add_le_add_right (hlS hbM hbM1 hbN hbN) 60))
        dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
        cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            toFsTag, routerQLenCap]
           simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
             dynTagQL_f8WithChalLen_inl]
           have hPR' := hPR.1; have hPS' := hPS.1
           have hMR' := hMR.1; have hMS' := hMS.1
           have hMQ1 := hMR.2.1; have hMQ2 := hMS.2.1
           simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, hMQ1, hMQ2, ↓reduceIte]
           have hqP : ∀ b : Bool, (if b = true then 21 else 33) ≤ 33 := fun b => by cases b <;> simp
           have hqPR := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
             (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
               (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (hybSessStTy ℓ Pt))])
               (.snd (.snd (.var .zero)))))))
           have hqPS := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
             (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
               (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (slotSessStTy ℓ Pt))])
               (.snd (.snd (.var .zero)))))))
           have hQChal : dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
               (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
               (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
               (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
               (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)
               (.inr (.inr FSAEADTag.ij)) = chalLen .ij := rfl
           rw [hQChal]
           omega)
      · cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealW
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
            toFsTag, routerQOpWCap]
           simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]
           have hPR' := hPR.2.1; have hPS' := hPS.2.1; have hMR' := hMR.2.2; have hMS' := hMS.2.2
           omega)
      · have hMapO : ∀ {Γ} (e1 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (fsRrT PlainT)))
            (e2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ lpubT),
            ExprOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
              (encPt := encPt) (encT := encT) (lam := lam) o = true) e1 →
            ExprOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
              (encPt := encPt) (encT := encT) (lam := lam) o = true) e2 →
            ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
              (encT := encT) (lam := lam))
              (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam e1 e2)) := by
          intro Γ e1 e2 h1 h2
          exact exprOps_liftStaticE_fig8 _ (by
            dsimp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1]
            simp only [ExprOps, Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM,
              h1, h2, and_self])
        have hMapOR := hMapO (Γ := [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) (hybSessStTy ℓ Pt),
          .prod fig8PubAdT lctT, hybSessStTy ℓ Pt, .opt (hybSessStTy ℓ Pt), lpubT,
          (fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (hybSessStTy ℓ Pt))])
          (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) trivial trivial
        have hMapOS := hMapO (Γ := [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) (slotSessStTy ℓ Pt),
          .prod fig8PubAdT lctT, slotSessStTy ℓ Pt, .opt (slotSessStTy ℓ Pt), lpubT,
          (fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (slotSessStTy ℓ Pt))])
          (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) trivial trivial
        cases stage <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hRealH
           dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag]
           simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps,
             Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM,
             hInitR.2.2, hInitS.2.2, hRealH, hSlotH, hPR.2.2, hPS.2.2,
             hMapOR, hMapOS, and_self])

/-- Unconditional `compOpW` and small-HMAC `CompOps` bounds on `routerQueryMacroExt` (independent of
`bits j`, `bits qR`, or `bits N`). -/
theorem routerQueryMacroExt_opW_and_ops (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (j qR : ℕ)
    (g : FSHdrTag) :
    compOpW (fun o : (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)).Op => match o with
        | .inl o => f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) o
        | .inr (.idKey _) => 0
        | .inr (.lIds66 _) => 332)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤ routerQOpWCap g ∧
    CompOps (fun o : (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)).Op => match o with
        | .inl o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) o = true
        | .inr _ => True)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) := by
  have h := (routerQueryMacroExt_caps (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) hℓ stage la j qR (fun _ => 1100) (fun _ => le_rfl) g).2
  refine ⟨(Computational.Proofs.WordRAM.Session.TightAdviceCore.compOpW_mono
    (fun o => by rcases o with o | (_ | _) <;> exact le_rfl) _).trans h.1, ?_⟩
  exact h.2

end RouterMacroBounds

/-! ## §5. Exported Multi-FS Tight Transfers (`compileFsMulti{,DF}AtomicExt`, `dummyFsStage2AtomicProgExt`) -/

section MultiFsTransfers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Bundled 7-tuple of sharp source bounds on a multi-session FS-AEAD shallow reduction `R₀`. -/
structure MultiFsSrcBounds {κ : Type} {G : OracleSpec κ} {CG : GameCodec _ G}
    (B0 L W QL QW V SC LC : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G CG .unit .unit .bool .bool) : Prop where
  qfLen :
    qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish ≤ L
  opW :
    compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W
  qLen :
    compQWeight routerQLenCap R₀.init + compQWeight routerQLenCap R₀.handle +
      compQWeight routerQLenCap R₀.finish ≤ QL
  qOpW :
    compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ QW
  varC :
    (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V
  smallCtrl :
    compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC
  loopCtrl :
    compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle + compLoopCtrlNodes R₀.finish ≤ LC

private theorem liftCompLen_elimDynComp_f8 (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) Γ t) :
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) f8OpL 75
        (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) ≤
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) c := by
  refine (liftCompLen_elimDynComp_le (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
    (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
    (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) f8OpL 75
    (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)
    (fun p => by
      dsimp only [pureOpLiftFig8, qFree, f8Tbl, fig8Tbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none']; rfl)
    (fun e => by
      dsimp only [pureOpLiftFig8, tightExprLen]
      exact Nat.add_le_add_left (by dsimp only [f8OpL, pureOpLenTight, isCompMFTbl0Op]; decide) _)
    (fun e => by
      dsimp only [pureOpLiftFig8, tightExprLen]
      exact Nat.add_le_add_left (by dsimp only [f8OpL, pureOpLenTight, isCompMFTbl0Op]; decide) _) c).trans ?_
  exact liftCompLen_mono _ _ _ _ (fun _ => le_rfl) (by decide : 75 ≤ 200) (fun _ => le_rfl) c

private theorem compOpW_elimDynComp_f8
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) Γ t) :
    compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) ≤
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))) c :=
  compOpW_elimDynComp_le (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) f8OpW
    (fun e => by
      dsimp only [pureOpLiftFig8, exprOpW]
      rw [Nat.add_comm]
      exact Nat.add_le_add_left (by dsimp only [f8OpW, pureOpWTight, AtomicPureOp.cost]; decide) _)
    (fun e => by
      dsimp only [pureOpLiftFig8, exprOpW]
      rw [Nat.add_comm]
      exact Nat.add_le_add_left (by dsimp only [f8OpW, pureOpWTight, AtomicPureOp.cost]; decide) _) c

private theorem compLeafNodes_compilePureAuxComp_fsMulti_le
    (qep qR B0 : ℕ) :
    ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
      compLeafNodes (compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c) ≤
      compSmallCtrlNodes c + compLoopCtrlNodes c + 1 := by
  intro Γ t c
  rw [compLeafNodes_compilePureAuxComp]
  have hsq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
      compSQWeight
        (fun s => compLeafNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s))
        (fun g => compLeafNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g)) c' ≤
      compLeafNodes c' := by
    intro Γ' t' c'; induction c' with
    | ret _ => exact Nat.zero_le _
    | sample s _ => cases s <;> (dsimp only [fsMultiPureAuxBundle, fsMultiSampMacro, compSQWeight, compLeafNodes]; omega)
    | query g _ => cases g <;> (dsimp only [fsMultiPureAuxBundle, compSQWeight, compLeafNodes]; omega)
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        exact Nat.add_le_add ih1 ih2
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  have h1 := hsq c
  have h2 := two_mul_compLeafNodes_le c
  omega

private theorem compSmallCtrlNodes_compilePureAuxComp_fsMulti_le
    (qep qR B0 : ℕ) :
    ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
      compSmallCtrlNodes (compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c) ≤
      3 * compSmallCtrlNodes c := by
  intro Γ t c
  rw [compSmallCtrlNodes_compilePureAuxComp]
  have hsq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
      compSQWeight
        (fun s => compSmallCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s) + 1)
        (fun g => compSmallCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g) + 1) c' ≤
      2 * compSmallCtrlNodes c' := by
    intro Γ' t' c'; induction c' with
    | ret _ => exact Nat.zero_le _
    | sample s _ => cases s <;> (dsimp only [fsMultiPureAuxBundle, fsMultiSampMacro, compSQWeight, compSmallCtrlNodes]; omega)
    | query g _ => cases g <;> (dsimp only [fsMultiPureAuxBundle, compSQWeight, compSmallCtrlNodes]; omega)
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [compSQWeight, compSmallCtrlNodes]
        exact (Nat.add_le_add ih1 ih2).trans (by omega)
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
        dsimp only [compSQWeight, compSmallCtrlNodes]
        exact ih.trans (by omega)
  have := hsq c; omega

private theorem compLoopCtrlNodes_compilePureAuxComp_fsMulti
    (qep qR B0 : ℕ) :
    ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
      compLoopCtrlNodes (compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c) =
      compLoopCtrlNodes c := by
  intro Γ t c
  rw [compLoopCtrlNodes_compilePureAuxComp]
  have hsq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
      compSQWeight
        (fun s => compLoopCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s))
        (fun g => compLoopCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g)) c' = 0 := by
    intro Γ' t' c'; induction c' with
    | ret _ => rfl
    | sample s _ => cases s <;> rfl
    | query g _ => cases g <;> rfl
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [compSQWeight]; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  rw [hsq c, Nat.add_zero]

private theorem liftCompLen_elimDynRed_f8 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out) :
    let E := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen) E.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen) E.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen) E.finish ≤
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) R.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) R.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) R.finish + 400 := by
  have hI := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen R.init
  have hH := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen R.handle
  have hF := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen R.finish
  dsimp only [elimDynRed, liftCompLen, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  rw [liftCompLen_renameM, liftCompLen_renameM, liftCompLen_renameM]
  simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega

private theorem compOpW_elimDynRed_f8 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (fsaeadHeaderIface ℓ Pt) G Cd rIn aIn aOut out) :
    let E := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R
    compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) E.init +
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) E.handle +
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) E.finish ≤
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) R.init +
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) R.handle +
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) R.finish := by
  have hI := compOpW_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) R.init
  have hH := compOpW_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) R.handle
  have hF := compOpW_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) R.finish
  dsimp only [elimDynRed, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  rw [compOpW_renameM, compOpW_renameM, compOpW_renameM]
  omega

private theorem redOps_elimDynRed_smallHmac {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (fsaeadHeaderIface ℓ Pt) G Cd rIn aIn aOut out)
    (hI : CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.init)
    (hH : CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.handle)
    (hF : CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.finish) :
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true)
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨trivial, trivial,
      (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2
        (compOps_elimDynComp_smallHmac _ hI),
      by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
  · exact ⟨trivial, trivial, trivial,
      (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2
        (compOps_elimDynComp_smallHmac _ hH),
      by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
  · exact ⟨trivial, trivial, trivial,
      (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2
        (compOps_elimDynComp_smallHmac _ hF)⟩

omit [SampleableType Pt] in
private theorem fig8AdaptersExt_bounds :
    liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ)))
        (fig8SplitInExt ℓ Pt C Dh encPt encT lam) ≤ 100 ∧
    tightExprLen (dynOpLen f8OpL) (liftStaticE (fig8AdaptQ ℓ Pt C Dh encPt encT lam)) ≤ 500 ∧
    tightExprLen (dynOpLen f8OpL) (liftStaticE (fig8AdaptR ℓ Pt C Dh encPt encT lam)) ≤ 2000 ∧
    tightExprLen (dynOpLen f8OpL) (liftStaticE (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)) ≤ 700 ∧
    tightExprLen (dynOpLen f8OpL) (liftStaticE (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)) ≤ 3000 ∧
    exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (fig8SplitInExt ℓ Pt C Dh encPt encT lam) = 0 ∧
    exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftStaticE (fig8AdaptQ ℓ Pt C Dh encPt encT lam)) = 0 ∧
    exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftStaticE (fig8AdaptR ℓ Pt C Dh encPt encT lam)) = 0 ∧
    exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftStaticE (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)) = 0 ∧
    exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftStaticE (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)) = 0 ∧
    exprVarCount (fig8SplitInExt ℓ Pt C Dh encPt encT lam) = 0 ∧
    exprVarCount (liftStaticE (fig8AdaptQ ℓ Pt C Dh encPt encT lam)) ≤ 30 ∧
    exprVarCount (liftStaticE (fig8AdaptR ℓ Pt C Dh encPt encT lam)) ≤ 60 ∧
    exprVarCount (liftStaticE (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)) ≤ 40 ∧
    exprVarCount (liftStaticE (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)) ≤ 80 ∧
    qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (fig8AdaptQ ℓ Pt C Dh encPt encT lam)) = true ∧
    qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (fig8AdaptR ℓ Pt C Dh encPt encT lam)) = true ∧
    qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)) = true ∧
    qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, liftExprLen, qFree, dynOpQTbl,
      tightExprLen, dynOpLen]
    simp only [Option.isSome, Bool.not_false, Bool.and_true, ↓reduceIte]; omega
  · rw [tightExprLen_liftStaticE_f8]; dsimp only [fig8AdaptQ, tightExprLen]; omega
  · rw [tightExprLen_liftStaticE_f8]; dsimp only [fig8AdaptR, tightExprLen]; omega
  · rw [tightExprLen_liftStaticE_f8]; dsimp only [fig8AdaptQDF, fig8AdaptQ, tightExprLen]; omega
  · rw [tightExprLen_liftStaticE_f8]; dsimp only [fig8AdaptRDF, fig8AdaptR, tightExprLen]; omega
  · rw [exprOpW_liftStaticE]; rfl
  · rw [exprOpW_liftStaticE]; rfl
  · rw [exprOpW_liftStaticE]; rfl
  · rw [exprOpW_liftStaticE]; rfl
  · rw [exprVarCount_liftStaticE]; dsimp only [fig8AdaptQ, exprVarCount]; omega
  · rw [exprVarCount_liftStaticE]; dsimp only [fig8AdaptR, exprVarCount]; omega
  · rw [exprVarCount_liftStaticE]; dsimp only [fig8AdaptQDF, fig8AdaptQ, exprVarCount]; omega
  · rw [exprVarCount_liftStaticE]; dsimp only [fig8AdaptRDF, fig8AdaptR, exprVarCount]; omega

set_option maxHeartbeats 400000 in
/-- Generic tight transfer for `elimDynRed LiftF (compileFsMultiAtomicExt ...)` (`redFSAuth`). -/
theorem elimDynRed_compileFsMultiAtomicExt_tight_le (hℓ : ℓ < 10 ^ 6)
    (stage la : Bool) (j qep qR B0 L W QL QW V SC LC : ℕ)
    (hqep : qep < 2 ^ 95) (hB0 : B0 < 2 ^ 95)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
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
      .unit .unit .bool .bool)
    (hB : MultiFsSrcBounds B0 L W QL QW V SC LC R₀) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤
      L + QL + 9 * V + 215 * SC + 1180 * LC + 12000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤ W + QW ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  intro R RS
  let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
  let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt)
    (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
    (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish)
  by_cases hG : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  · have hDef : compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ =
        substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) Cmid := by
      dsimp only [compileFsMultiAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]
    rw [hDef]
    obtain ⟨_, hj, hqR⟩ := hG
    have hbj : bits j ≤ 200 := bits_le_of_lt_two_pow (by decide) (by
      have h1 : (qep + 2) * B0 + B0 * B0 < 2 ^ 192 := by
        have ha : qep + 2 < 2 ^ 96 := by omega
        have hb : (qep + 2) * B0 < 2 ^ 96 * 2 ^ 95 := Nat.mul_lt_mul_of_lt_of_lt ha hB0
        have hc : B0 * B0 < 2 ^ 95 * 2 ^ 95 := Nat.mul_lt_mul_of_lt_of_lt hB0 hB0
        have hd : 2 ^ 96 * 2 ^ 95 + 2 ^ 95 * 2 ^ 95 ≤ 2 ^ 192 := by norm_num
        omega
      have h2 : 2 ^ 192 ≤ 2 ^ 200 := by norm_num
      omega)
    have hbqS : bits (2 * qR + 4) ≤ 200 := bits_le_of_lt_two_pow (by decide) (by
      have : 2 ^ 97 ≤ 2 ^ 200 := by norm_num
      omega)
    have hbN : bits (authHopCutoff maxForwardJumps qR la) ≤ 200 := bits_le_of_lt_two_pow (by decide) (by
      have h1 : authHopCutoff maxForwardJumps qR la ≤ 2 * (qR + maxForwardJumps + 2) * (maxForwardJumps + 2) + 20 := by
        dsimp only [authHopCutoff, maxForwardJumps]; split_ifs <;> omega
      have h2 : 2 ^ 130 ≤ 2 ^ 200 := by norm_num
      dsimp only [maxForwardJumps] at h1 ⊢; omega)
    have hRtr := routerQueryMacroExt_caps (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) hℓ stage la j qR (fun _ => 1100) (fun _ => le_rfl)
    let E1 := multiFsPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
    let qL1 : (withOpQ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1
        (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (fun _ => none)).Tag → ℕ :=
      fun (g : (withOpQ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1
        (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (fun _ => none)).Tag) =>
        match g with
        | .inl g₁ => f8OpQL (W := FsG Pt ℓ) g₁
        | .inr (.inl s) => nomatch s.2
        | .inr (.inr _) => 100
    have hQFL : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
        liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ))
          (fun _ => none) f8OpL 200 qL1 (compilePureAuxComp M₀ c) ≤
        qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115) c := by
      intro Γ t c
      refine liftCompLen_compilePureAuxComp_le_qf M₀ _ _ _ _ _ _ ckaQOp ckaTOpL ckaOpL (fun _ => 210)
        (fun _ => 115)
        (fun o hq => ckaOpMacro_qFree (W := FsG Pt ℓ) defaultIdOf B0 o hq)
        (fun o hq => ckaOpMacro_tightLen defaultIdOf B0 o hq)
        (fun o => ckaOpMacro_liftLen (W := FsG Pt ℓ) defaultIdOf B0 o)
        (fun s => by
          cases s <;>
            (dsimp only [M₀, fsMultiPureAuxBundle, fsMultiSampMacro, liftCompLen, liftExprLen,
              qFree, tightExprLen, Option.isSome]
             simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; omega))
        (fun g => by
          cases g <;>
            (dsimp only [M₀, fsMultiPureAuxBundle, liftCompLen, liftExprLen, qFree, tightExprLen, qL1]
             simp only [↓reduceIte]; omega)) c
    have hQFW : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
        compOpW f8OpW (compilePureAuxComp M₀ c) ≤ compOpW ckaOpW c :=
      compOpW_compilePureAuxComp_le M₀ f8OpW ckaOpW (ckaOpMacro_opW hℓ defaultIdOf B0)
        (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl)
    have hQFV : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
        compVarCount (compilePureAuxComp M₀ c) ≤
          compVarCount c + compOpW ckaVarC c + compQWeight (fun _ => 1) c := by
      intro Γ t c
      rw [compVarCount_compilePureAuxComp]
      have h1 : compOpW (fun o => exprVarCount (M₀.opMacro o)) c ≤ compOpW ckaVarC c :=
        Computational.Proofs.WordRAM.Session.TightAdviceCore.compOpW_mono
          (ckaOpMacro_varCount defaultIdOf B0) c
      have h2' : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
          compSQWeight (fun s => compVarCount (M₀.sampMacro s))
            (fun g => compVarCount (M₀.queryMacro g)) c' = compQWeight (fun _ => 1) c' := by
        intro Γ' t' c'; induction c' with
        | ret _ => rfl
        | sample s _ => cases s <;> rfl
        | query g _ => cases g <;> rfl
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            dsimp only [compSQWeight, compQWeight]; rw [ih1, ih2]
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      have h2 := h2' c
      omega
    have hMapSampL : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ}
        (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Δ _),
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
          (Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) ≤
        liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
          (fun g => dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (.inl g)) e + 200 +
          (if qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) e = true then 0 else 12) := by
      intro s Δ e
      dsimp only [liftCompLen]
      by_cases hst : (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) s).isSome = true
      · simp only [hst, ↓reduceDIte, dynTagQL, f8WithChalLen]; omega
      · have hf : (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) s).isSome = false := Bool.eq_false_iff.mpr hst
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; omega
    have hInitRE : liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (fun g => dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (.inl g))
        (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]))) ≤ 100 := by
      change liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ))) _ ≤ 100
      rw [liftExprLen_liftStaticE_f8, liftExprLen_of_qFree _ _ _ _ rfl]
      dsimp only [initRouterStExpr, tightExprLen]; omega
    obtain ⟨_, hQL, hRL, _, _, hSpW, hQW, hRW, _, _, hSpV, hQV, hRV, _, _, hQFQ, hQFR, _, _⟩ :=
      fig8AdaptersExt_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
    have hEnvI : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envId1
          (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (a := .unit)) := by
      intro u v; cases v with
      | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var .zero) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
      | succ w => exact nomatch w
    have hEnvHF : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
          (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
          (a := Cmid.σ) (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt)) := by
      intro u v; cases v with
      | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
      | succ w => cases w with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var (.succ .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w' => exact nomatch w'
    have hEnvF : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
          (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
          (a := Cmid.σ) (b := .bool) (r := routerStTy ℓ Pt)) := by
      intro u v; cases v with
      | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
      | succ w => cases w with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var (.succ .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w' => exact nomatch w'
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      rw [liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]
      refine (liftCompLen_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) (fun _ => 1100) _).trans ?_
      have hSubI := liftCompLen_substQueryComp_ultra E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
        (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) routerQLenCap
        (fun g => (hRtr g).1 hbqS hbN) 100 (by decide) hEnvI hInitRE Cmid.init
      have hSubH := liftCompLen_substQueryComp_ultra E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
        (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) routerQLenCap
        (fun g => (hRtr g).1 hbqS hbN) 100 (by decide) hEnvHF
        (by rw [liftExprLen_of_qFree _ _ _
              (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), (fig8SmCodec ℓ Pt).Q]) .zero)) rfl]
            dsimp only [tightExprLen]; omega) Cmid.handle
      have hSubF := liftCompLen_substQueryComp_ultra E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
        (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) routerQLenCap
        (fun g => (hRtr g).1 hbqS hbN) 100 (by decide) hEnvF
        (by rw [liftExprLen_of_qFree _ _ _
              (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero)) rfl]
            dsimp only [tightExprLen]; omega) Cmid.finish
      have hLI := hQFL R₀.init; have hLH := hQFL R₀.handle; have hLF := hQFL R₀.finish
      have hLSI : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
            (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init :=
        (le_of_eq (liftCompLen_liftStaticC_f8 (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (fun _ => none) 200 qL1
          (fun _ => rfl) (compilePureAuxComp M₀ R₀.init))).trans hLI
      have hLSH : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
            (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle :=
        (le_of_eq (liftCompLen_liftStaticC_f8 (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (fun _ => none) 200 qL1
          (fun _ => rfl) (compilePureAuxComp M₀ R₀.handle))).trans hLH
      have hLSF : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
            (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish :=
        (le_of_eq (liftCompLen_liftStaticC_f8 (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (fun _ => none) 200 qL1
          (fun _ => rfl) (compilePureAuxComp M₀ R₀.finish))).trans hLF
      have hVSI : compVarCount (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤
          compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init :=
        (le_of_eq (compVarCount_liftStaticC _)).trans (hQFV R₀.init)
      have hVSH : compVarCount (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤
          compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle :=
        (le_of_eq (compVarCount_liftStaticC _)).trans (hQFV R₀.handle)
      have hVSF : compVarCount (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤
          compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish :=
        (le_of_eq (compVarCount_liftStaticC _)).trans (hQFV R₀.finish)
      have hLfSI : compLeafNodes (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤
          compSmallCtrlNodes R₀.init + compLoopCtrlNodes R₀.init + 1 :=
        (le_of_eq (compLeafNodes_liftStaticC _)).trans
          (compLeafNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.init)
      have hLfSH : compLeafNodes (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤
          compSmallCtrlNodes R₀.handle + compLoopCtrlNodes R₀.handle + 1 :=
        (le_of_eq (compLeafNodes_liftStaticC _)).trans
          (compLeafNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.handle)
      have hLfSF : compLeafNodes (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤
          compSmallCtrlNodes R₀.finish + compLoopCtrlNodes R₀.finish + 1 :=
        (le_of_eq (compLeafNodes_liftStaticC _)).trans
          (compLeafNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.finish)
      have hSCSI : compSmallCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤ 3 * compSmallCtrlNodes R₀.init :=
        (le_of_eq (compSmallCtrlNodes_liftStaticC _)).trans
          (compSmallCtrlNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.init)
      have hSCSH : compSmallCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤ 3 * compSmallCtrlNodes R₀.handle :=
        (le_of_eq (compSmallCtrlNodes_liftStaticC _)).trans
          (compSmallCtrlNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.handle)
      have hSCSF : compSmallCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤ 3 * compSmallCtrlNodes R₀.finish :=
        (le_of_eq (compSmallCtrlNodes_liftStaticC _)).trans
          (compSmallCtrlNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.finish)
      have hLCSI : compLoopCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.init)) = compLoopCtrlNodes R₀.init :=
        (compLoopCtrlNodes_liftStaticC _).trans
          (compLoopCtrlNodes_compilePureAuxComp_fsMulti (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.init)
      have hLCSH : compLoopCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.handle)) = compLoopCtrlNodes R₀.handle :=
        (compLoopCtrlNodes_liftStaticC _).trans
          (compLoopCtrlNodes_compilePureAuxComp_fsMulti (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.handle)
      have hLCSF : compLoopCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.finish)) = compLoopCtrlNodes R₀.finish :=
        (compLoopCtrlNodes_liftStaticC _).trans
          (compLoopCtrlNodes_compilePureAuxComp_fsMulti (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.finish)
      have hQWI : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap
            (liftStaticC (compilePureAuxComp M₀ R₀.init)) = compQWeight routerQLenCap R₀.init :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQLenCap R₀.init)
      have hQWH : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap
            (liftStaticC (compilePureAuxComp M₀ R₀.handle)) = compQWeight routerQLenCap R₀.handle :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQLenCap R₀.handle)
      have hQWF : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap
            (liftStaticC (compilePureAuxComp M₀ R₀.finish)) = compQWeight routerQLenCap R₀.finish :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQLenCap R₀.finish)
      have hCmidI : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.init ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init + 400 ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap Cmid.init =
            compQWeight routerQLenCap R₀.init ∧
          compVarCount Cmid.init ≤ compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init + 10 ∧
          compLeafNodes Cmid.init ≤ compSmallCtrlNodes R₀.init + compLoopCtrlNodes R₀.init + 6 ∧
          compSmallCtrlNodes Cmid.init ≤ 3 * compSmallCtrlNodes R₀.init + 10 ∧
          compLoopCtrlNodes Cmid.init = compLoopCtrlNodes R₀.init := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, liftCompLen, compQWeight, compVarCount, compLeafNodes,
          compSmallCtrlNodes, compLoopCtrlNodes]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [liftCompLen_renameM]
          dsimp only [Expr.renameM, fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, dynOpQTbl, dynOpLen]
          simp only [liftExprLen, qFree, dynOpQTbl, tightExprLen, dynOpLen, Option.isSome,
            Bool.not_false, Bool.and_true, ↓reduceIte]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hLSI _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWI
        · rw [compVarCount_renameM]
          dsimp only [Expr.renameM]; simp only [exprVarCount, hSpV]
          refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hVSI _) _) _) _).trans ?_
          omega
        · rw [compLeafNodes_renameM]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hLfSI _) _) _) _).trans (by omega)
        · rw [compSmallCtrlNodes_renameM]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSCSI _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [compLoopCtrlNodes_renameM]
          simp only [Nat.zero_add, Nat.add_zero]; exact hLCSI
      have hCmidH : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.handle ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle + 3000 ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap Cmid.handle =
            compQWeight routerQLenCap R₀.handle ∧
          compVarCount Cmid.handle ≤ compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle + 110 ∧
          compLeafNodes Cmid.handle ≤ compSmallCtrlNodes R₀.handle + compLoopCtrlNodes R₀.handle + 6 ∧
          compSmallCtrlNodes Cmid.handle ≤ 3 * compSmallCtrlNodes R₀.handle + 10 ∧
          compLoopCtrlNodes Cmid.handle = compLoopCtrlNodes R₀.handle := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, liftCompLen, compQWeight, compVarCount, compLeafNodes,
          compSmallCtrlNodes, compLoopCtrlNodes]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [liftCompLen_renameM]
          simp only [liftExprLen, qFree, tightExprLen]
          rw [qFree_renameM, qFree_renameM, hQFQ, hQFR, tightExprLen_renameM, tightExprLen_renameM]
          simp only [Bool.and_true, ↓reduceIte]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hLSH _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWH
        · rw [compVarCount_renameM]
          simp only [exprVarCount]
          rw [exprVarCount_renameM, exprVarCount_renameM]
          refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hVSH _) _) _) _).trans ?_
          omega
        · rw [compLeafNodes_renameM]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hLfSH _) _) _) _).trans (by omega)
        · rw [compSmallCtrlNodes_renameM]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSCSH _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [compLoopCtrlNodes_renameM]
          simp only [Nat.zero_add, Nat.add_zero]; exact hLCSH
      have hCmidF : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.finish ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish + 400 ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap Cmid.finish =
            compQWeight routerQLenCap R₀.finish ∧
          compVarCount Cmid.finish ≤ compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish + 20 ∧
          compLeafNodes Cmid.finish ≤ compSmallCtrlNodes R₀.finish + compLoopCtrlNodes R₀.finish + 6 ∧
          compSmallCtrlNodes Cmid.finish ≤ 3 * compSmallCtrlNodes R₀.finish + 10 ∧
          compLoopCtrlNodes Cmid.finish = compLoopCtrlNodes R₀.finish := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, liftCompLen, compQWeight, compVarCount, compLeafNodes,
          compSmallCtrlNodes, compLoopCtrlNodes]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [liftCompLen_renameM]
          dsimp only [Expr.renameM]
          simp only [liftExprLen, qFree, tightExprLen, Bool.true_and, ↓reduceIte]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hLSF _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWF
        · rw [compVarCount_renameM]
          dsimp only [Expr.renameM]; simp only [exprVarCount]
          refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hVSF _) _) _) _).trans ?_
          omega
        · rw [compLeafNodes_renameM]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hLfSF _) _) _) _).trans (by omega)
        · rw [compSmallCtrlNodes_renameM]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSCSF _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [compLoopCtrlNodes_renameM]
          simp only [Nat.zero_add, Nat.add_zero]; exact hLCSF
      have hB_L := hB.qfLen; have hB_Q := hB.qLen; have hB_V := hB.varC
      have hB_SC := hB.smallCtrl; have hB_LC := hB.loopCtrl
      dsimp only [substQueryRed, liftCompLen]
      refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_right (Nat.add_le_add_right hSubI _) _)
        (Nat.add_le_add_right (Nat.add_le_add_right hSubH _) _))
        (Nat.add_le_add_right (Nat.add_le_add_right hSubF _) _)) 400).trans ?_
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
      omega
    · dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC,
        compOpW_inlOpsC, compOpW_inlOpsC]
      have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
          f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
        funext o; rcases o with (p | (_ | _)) | _ <;> rfl
      rw [hopW]
      refine (compOpW_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) _).trans ?_
      have hSubI := compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpW f8OpW) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvI
        (rExpr := liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])))
        (by rw [exprOpW_liftStaticE]; rfl) Cmid.init
      have hSubH := compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpW f8OpW) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvHF
        (rExpr := Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), (fig8SmCodec ℓ Pt).Q]) .zero))
        le_rfl Cmid.handle
      have hSubF := compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpW f8OpW) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvF
        (rExpr := Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero))
        le_rfl Cmid.finish
      have hQMono : ∀ {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
            (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t),
          compQWeight (fun g => compOpW (dynOpW f8OpW)
            (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g)) c ≤
          compQWeight routerQOpWCap c := by
        intro Γ t c; induction c with
        | ret _ | sample _ _ => exact le_rfl
        | query g _ => exact (hRtr g).2.1
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            exact Nat.add_le_add ih1 ih2
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      have hQI := hQMono Cmid.init; have hQH := hQMono Cmid.handle; have hQF := hQMono Cmid.finish
      have hWI : compOpW (dynOpW f8OpW) (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤ compOpW ckaOpW R₀.init :=
        (le_of_eq (compOpW_liftStaticC_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) _)).trans (hQFW R₀.init)
      have hWH : compOpW (dynOpW f8OpW) (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤ compOpW ckaOpW R₀.handle :=
        (le_of_eq (compOpW_liftStaticC_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) _)).trans (hQFW R₀.handle)
      have hWF : compOpW (dynOpW f8OpW) (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤ compOpW ckaOpW R₀.finish :=
        (le_of_eq (compOpW_liftStaticC_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) _)).trans (hQFW R₀.finish)
      have hQWI : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap
            (liftStaticC (compilePureAuxComp M₀ R₀.init)) = compQWeight routerQOpWCap R₀.init :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.init)
      have hQWH : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap
            (liftStaticC (compilePureAuxComp M₀ R₀.handle)) = compQWeight routerQOpWCap R₀.handle :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.handle)
      have hQWF : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap
            (liftStaticC (compilePureAuxComp M₀ R₀.finish)) = compQWeight routerQOpWCap R₀.finish :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.finish)
      have hCmidWI : compOpW (dynOpW f8OpW) Cmid.init ≤ compOpW ckaOpW R₀.init ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.init =
            compQWeight routerQOpWCap R₀.init := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, compOpW, exprOpW, compQWeight]
        refine ⟨?_, ?_⟩
        · rw [compOpW_renameM, exprOpW_renameM, hSpW]
          dsimp only [exprOpW]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hWI _) _) _) _).trans (by omega)
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWI
      have hCmidWH : compOpW (dynOpW f8OpW) Cmid.handle ≤ compOpW ckaOpW R₀.handle ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.handle =
            compQWeight routerQOpWCap R₀.handle := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, compOpW, exprOpW, compQWeight]
        refine ⟨?_, ?_⟩
        · rw [compOpW_renameM, exprOpW_renameM, exprOpW_renameM, hQW, hRW]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hWH _) _) _) _).trans (by omega)
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWH
      have hCmidWF : compOpW (dynOpW f8OpW) Cmid.finish ≤ compOpW ckaOpW R₀.finish ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.finish =
            compQWeight routerQOpWCap R₀.finish := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, compOpW, exprOpW, compQWeight]
        refine ⟨?_, ?_⟩
        · rw [compOpW_renameM, exprOpW_renameM, exprOpW_renameM]
          dsimp only [exprOpW]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hWF _) _) _) _).trans (by omega)
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWF
      have hB_W := hB.opW; have hB_QW := hB.qOpW
      dsimp only [substQueryRed, compOpW, exprOpW]
      simp only [Nat.add_zero]
      refine (Nat.add_le_add (Nat.add_le_add hSubI hSubH) hSubF).trans ?_
      simp only [Nat.mul_zero, Nat.add_zero]
      exact (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add hCmidWI.1 (hQI.trans (le_of_eq hCmidWI.2)))
        (Nat.add_le_add hCmidWH.1 (hQH.trans (le_of_eq hCmidWH.2))))
        (Nat.add_le_add hCmidWF.1 (hQF.trans (le_of_eq hCmidWF.2)))).trans (by omega)
    · have hCmidOps : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)) (liftStaticC (compilePureAuxComp M₀ c)) := fun c =>
        compOps_liftStaticC_fig8 _
          (Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_compilePureAuxComp M₀
            (P := fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
              (encPt := encPt) (encT := encT) (lam := lam) o = true)
            (exprOps_ckaOpMacro_smallHmac defaultIdOf B0)
            (fun s => by cases s <;> trivial)
            (fun g => by cases g <;> trivial) c)
      refine redOps_elimDynRed_smallHmac _ ?_ ?_ ?_
      · dsimp only [substQueryRed]
        exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtr g).2.2)
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])))
          (fun _ v => by cases v with | zero => trivial | succ w => exact nomatch w)
          (by dsimp only [initRouterStExpr, liftStaticE, ExprOps]; repeat' constructor) Cmid.init
          ⟨by dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, ExprOps]; trivial,
           trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
           by dsimp only [CompOps, ExprOps]; repeat' constructor⟩,
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
      · dsimp only [substQueryRed]
        exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtr g).2.2)
          (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), (fig8SmCodec ℓ Pt).Q]) .zero))
          (fun _ v => by cases v with | zero => dsimp only [ExprOps]; trivial | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
          (by dsimp only [ExprOps]) Cmid.handle
          ⟨trivial, ⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2
              (exprOps_liftStaticE_fig8 _ (by dsimp only [fig8AdaptQ, ExprOps]; repeat' constructor))⟩,
           trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
           ⟨⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2
              (exprOps_liftStaticE_fig8 _ (by dsimp only [fig8AdaptR, ExprOps]; repeat' constructor))⟩,
            by dsimp only [CompOps, ExprOps]; repeat' constructor⟩⟩,
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
      · dsimp only [substQueryRed]
        exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtr g).2.2)
          (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero))
          (fun _ v => by cases v with | zero => trivial | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
          (by dsimp only [ExprOps]) Cmid.finish
          ⟨trivial, by dsimp only [ckaToFig8AdaptersExt, Expr.wkTop1, CompOps, ExprOps]; repeat' constructor,
           trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
           by dsimp only [ckaToFig8AdaptersExt, Expr.wkTop1, CompOps, ExprOps]; repeat' constructor⟩,
          by dsimp only [CompOps, ExprOps]⟩
  · let R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (fsaeadHeaderIface ℓ Pt) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
      { σ := .unit
        init := .ret (.pair .unit .unit)
        handle := .ret (.pair (.inl .none) .unit)
        finish := .ret (.bool false) }
    have hDef : compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ = R_fb := by
      dsimp only [compileFsMultiAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]
    rw [hDef]
    refine ⟨?_, ?_, redOps_elimDynRed_smallHmac R_fb (by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor)
      (by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor)
      (by dsimp only [R_fb, CompOps, ExprOps])⟩
    · have hER := liftCompLen_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) (fun _ => 1100) R_fb
      change liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).init)) +
        liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).handle)) +
        liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).finish)) ≤ _
      rw [liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]
      refine hER.trans ?_
      dsimp only [R_fb, liftCompLen]
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
    · have hER := compOpW_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) R_fb
      change compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).init)) +
        compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).handle)) +
        compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).finish)) ≤ _
      rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC,
        compOpW_inlOpsC, compOpW_inlOpsC]
      have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
          f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
        funext o; rcases o with (p | (_ | _)) | _ <;> rfl
      rw [hopW]
      refine hER.trans ?_
      dsimp only [R_fb, compOpW, exprOpW]; exact Nat.zero_le _

set_option maxHeartbeats 400000 in
/-- Generic tight transfer for `elimDynRed LiftF (compileFsMultiDFAtomicExt ...)` (`B_fs`, `B_fs_u`). -/
theorem elimDynRed_compileFsMultiDFAtomicExt_tight_le (hℓ : ℓ < 10 ^ 6)
    (stage la : Bool) (j qep qR B0 L W QL QW V SC LC : ℕ)
    (hqep : qep < 2 ^ 95) (hB0 : B0 < 2 ^ 95)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8DFG Pt ℓ)
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hB : MultiFsSrcBounds B0 L W QL QW V SC LC R₀) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤
      L + QL + 9 * V + 215 * SC + 1180 * LC + 14000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤ W + QW ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  intro R RS
  let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
  let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt)
    (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
    (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish)
  by_cases hG : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  · have hDef : compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ =
        substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) Cmid := by
      dsimp only [compileFsMultiDFAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]
    rw [hDef]
    obtain ⟨_, hj, hqR⟩ := hG
    have hbj : bits j ≤ 200 := bits_le_of_lt_two_pow (by decide) (by
      have h1 : (qep + 2) * B0 + B0 * B0 < 2 ^ 192 := by
        have ha : qep + 2 < 2 ^ 96 := by omega
        have hb : (qep + 2) * B0 < 2 ^ 96 * 2 ^ 95 := Nat.mul_lt_mul_of_lt_of_lt ha hB0
        have hc : B0 * B0 < 2 ^ 95 * 2 ^ 95 := Nat.mul_lt_mul_of_lt_of_lt hB0 hB0
        have hd : 2 ^ 96 * 2 ^ 95 + 2 ^ 95 * 2 ^ 95 ≤ 2 ^ 192 := by norm_num
        omega
      have h2 : 2 ^ 192 ≤ 2 ^ 200 := by norm_num
      omega)
    have hbqS : bits (2 * qR + 4) ≤ 200 := bits_le_of_lt_two_pow (by decide) (by
      have : 2 ^ 97 ≤ 2 ^ 200 := by norm_num
      omega)
    have hbN : bits (authHopCutoff maxForwardJumps qR la) ≤ 200 := bits_le_of_lt_two_pow (by decide) (by
      have h1 : authHopCutoff maxForwardJumps qR la ≤ 2 * (qR + maxForwardJumps + 2) * (maxForwardJumps + 2) + 20 := by
        dsimp only [authHopCutoff, maxForwardJumps]; split_ifs <;> omega
      have h2 : 2 ^ 130 ≤ 2 ^ 200 := by norm_num
      dsimp only [maxForwardJumps] at h1 ⊢; omega)
    have hRtr := routerQueryMacroExt_caps (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) hℓ stage la j qR (fun _ => 1100) (fun _ => le_rfl)
    let E1 := multiFsPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
    let qL1 : (withOpQ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1
        (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (fun _ => none)).Tag → ℕ :=
      fun (g : (withOpQ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1
        (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (fun _ => none)).Tag) =>
        match g with
        | .inl g₁ => f8OpQL (W := FsG Pt ℓ) g₁
        | .inr (.inl s) => nomatch s.2
        | .inr (.inr _) => 100
    have hQFL : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
        liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ))
          (fun _ => none) f8OpL 200 qL1 (compilePureAuxComp M₀ c) ≤
        qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115) c := by
      intro Γ t c
      refine liftCompLen_compilePureAuxComp_le_qf M₀ _ _ _ _ _ _ ckaQOp ckaTOpL ckaOpL (fun _ => 210)
        (fun _ => 115)
        (fun o hq => ckaOpMacro_qFree (W := FsG Pt ℓ) defaultIdOf B0 o hq)
        (fun o hq => ckaOpMacro_tightLen defaultIdOf B0 o hq)
        (fun o => ckaOpMacro_liftLen (W := FsG Pt ℓ) defaultIdOf B0 o)
        (fun s => by
          cases s <;>
            (dsimp only [M₀, fsMultiPureAuxBundle, fsMultiSampMacro, liftCompLen, liftExprLen,
              qFree, tightExprLen, Option.isSome]
             simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; omega))
        (fun g => by
          cases g <;>
            (dsimp only [M₀, fsMultiPureAuxBundle, liftCompLen, liftExprLen, qFree, tightExprLen, qL1]
             simp only [↓reduceIte]; omega)) c
    have hQFW : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
        compOpW f8OpW (compilePureAuxComp M₀ c) ≤ compOpW ckaOpW c :=
      compOpW_compilePureAuxComp_le M₀ f8OpW ckaOpW (ckaOpMacro_opW hℓ defaultIdOf B0)
        (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl)
    have hQFV : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
        compVarCount (compilePureAuxComp M₀ c) ≤
          compVarCount c + compOpW ckaVarC c + compQWeight (fun _ => 1) c := by
      intro Γ t c
      rw [compVarCount_compilePureAuxComp]
      have h1 : compOpW (fun o => exprVarCount (M₀.opMacro o)) c ≤ compOpW ckaVarC c :=
        Computational.Proofs.WordRAM.Session.TightAdviceCore.compOpW_mono
          (ckaOpMacro_varCount defaultIdOf B0) c
      have h2' : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
          compSQWeight (fun s => compVarCount (M₀.sampMacro s))
            (fun g => compVarCount (M₀.queryMacro g)) c' = compQWeight (fun _ => 1) c' := by
        intro Γ' t' c'; induction c' with
        | ret _ => rfl
        | sample s _ => cases s <;> rfl
        | query g _ => cases g <;> rfl
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            dsimp only [compSQWeight, compQWeight]; rw [ih1, ih2]
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      have h2 := h2' c
      omega
    have hMapSampL : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ}
        (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Δ _),
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
          (Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) ≤
        liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
          (fun g => dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (.inl g)) e + 200 +
          (if qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) e = true then 0 else 12) := by
      intro s Δ e
      dsimp only [liftCompLen]
      by_cases hst : (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) s).isSome = true
      · simp only [hst, ↓reduceDIte, dynTagQL, f8WithChalLen]; omega
      · have hf : (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) s).isSome = false := Bool.eq_false_iff.mpr hst
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; omega
    have hInitRE : liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (fun g => dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (.inl g))
        (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]))) ≤ 100 := by
      change liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ))) _ ≤ 100
      rw [liftExprLen_liftStaticE_f8, liftExprLen_of_qFree _ _ _ _ rfl]
      dsimp only [initRouterStExpr, tightExprLen]; omega
    obtain ⟨_, _, _, hQL, hRL, hSpW, _, _, hQW, hRW, hSpV, _, _, hQV, hRV, _, _, hQFQ, hQFR⟩ :=
      fig8AdaptersExt_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
    have hEnvI : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envId1
          (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (a := .unit)) := by
      intro u v; cases v with
      | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var .zero) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
      | succ w => exact nomatch w
    have hEnvHF : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
          (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
          (a := Cmid.σ) (b := (fig8SmCodecDF ℓ Pt).Q) (r := routerStTy ℓ Pt)) := by
      intro u v; cases v with
      | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
      | succ w => cases w with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var (.succ .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w' => exact nomatch w'
    have hEnvF : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
          (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
          (a := Cmid.σ) (b := .bool) (r := routerStTy ℓ Pt)) := by
      intro u v; cases v with
      | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
      | succ w => cases w with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var (.succ .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w' => exact nomatch w'
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      rw [liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]
      refine (liftCompLen_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) (fun _ => 1100) _).trans ?_
      have hSubI := liftCompLen_substQueryComp_ultra E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
        (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) routerQLenCap
        (fun g => (hRtr g).1 hbqS hbN) 100 (by decide) hEnvI hInitRE Cmid.init
      have hSubH := liftCompLen_substQueryComp_ultra E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
        (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) routerQLenCap
        (fun g => (hRtr g).1 hbqS hbN) 100 (by decide) hEnvHF
        (by rw [liftExprLen_of_qFree _ _ _
              (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), (fig8SmCodecDF ℓ Pt).Q]) .zero)) rfl]
            dsimp only [tightExprLen]; omega) Cmid.handle
      have hSubF := liftCompLen_substQueryComp_ultra E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
        (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) routerQLenCap
        (fun g => (hRtr g).1 hbqS hbN) 100 (by decide) hEnvF
        (by rw [liftExprLen_of_qFree _ _ _
              (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero)) rfl]
            dsimp only [tightExprLen]; omega) Cmid.finish
      have hLI := hQFL R₀.init; have hLH := hQFL R₀.handle; have hLF := hQFL R₀.finish
      have hLSI : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
            (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init :=
        (le_of_eq (liftCompLen_liftStaticC_f8 (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (fun _ => none) 200 qL1
          (fun _ => rfl) (compilePureAuxComp M₀ R₀.init))).trans hLI
      have hLSH : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
            (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle :=
        (le_of_eq (liftCompLen_liftStaticC_f8 (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (fun _ => none) 200 qL1
          (fun _ => rfl) (compilePureAuxComp M₀ R₀.handle))).trans hLH
      have hLSF : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
            (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish :=
        (le_of_eq (liftCompLen_liftStaticC_f8 (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (fun _ => none) 200 qL1
          (fun _ => rfl) (compilePureAuxComp M₀ R₀.finish))).trans hLF
      have hVSI : compVarCount (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤
          compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init :=
        (le_of_eq (compVarCount_liftStaticC _)).trans (hQFV R₀.init)
      have hVSH : compVarCount (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤
          compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle :=
        (le_of_eq (compVarCount_liftStaticC _)).trans (hQFV R₀.handle)
      have hVSF : compVarCount (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤
          compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish :=
        (le_of_eq (compVarCount_liftStaticC _)).trans (hQFV R₀.finish)
      have hLfSI : compLeafNodes (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤
          compSmallCtrlNodes R₀.init + compLoopCtrlNodes R₀.init + 1 :=
        (le_of_eq (compLeafNodes_liftStaticC _)).trans
          (compLeafNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.init)
      have hLfSH : compLeafNodes (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤
          compSmallCtrlNodes R₀.handle + compLoopCtrlNodes R₀.handle + 1 :=
        (le_of_eq (compLeafNodes_liftStaticC _)).trans
          (compLeafNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.handle)
      have hLfSF : compLeafNodes (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤
          compSmallCtrlNodes R₀.finish + compLoopCtrlNodes R₀.finish + 1 :=
        (le_of_eq (compLeafNodes_liftStaticC _)).trans
          (compLeafNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.finish)
      have hSCSI : compSmallCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤ 3 * compSmallCtrlNodes R₀.init :=
        (le_of_eq (compSmallCtrlNodes_liftStaticC _)).trans
          (compSmallCtrlNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.init)
      have hSCSH : compSmallCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤ 3 * compSmallCtrlNodes R₀.handle :=
        (le_of_eq (compSmallCtrlNodes_liftStaticC _)).trans
          (compSmallCtrlNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.handle)
      have hSCSF : compSmallCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤ 3 * compSmallCtrlNodes R₀.finish :=
        (le_of_eq (compSmallCtrlNodes_liftStaticC _)).trans
          (compSmallCtrlNodes_compilePureAuxComp_fsMulti_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.finish)
      have hLCSI : compLoopCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.init)) = compLoopCtrlNodes R₀.init :=
        (compLoopCtrlNodes_liftStaticC _).trans
          (compLoopCtrlNodes_compilePureAuxComp_fsMulti (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.init)
      have hLCSH : compLoopCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.handle)) = compLoopCtrlNodes R₀.handle :=
        (compLoopCtrlNodes_liftStaticC _).trans
          (compLoopCtrlNodes_compilePureAuxComp_fsMulti (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.handle)
      have hLCSF : compLoopCtrlNodes (liftStaticC (compilePureAuxComp M₀ R₀.finish)) = compLoopCtrlNodes R₀.finish :=
        (compLoopCtrlNodes_liftStaticC _).trans
          (compLoopCtrlNodes_compilePureAuxComp_fsMulti (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.finish)
      have hQWI : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap
            (liftStaticC (compilePureAuxComp M₀ R₀.init)) = compQWeight routerQLenCap R₀.init :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQLenCap R₀.init)
      have hQWH : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap
            (liftStaticC (compilePureAuxComp M₀ R₀.handle)) = compQWeight routerQLenCap R₀.handle :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQLenCap R₀.handle)
      have hQWF : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap
            (liftStaticC (compilePureAuxComp M₀ R₀.finish)) = compQWeight routerQLenCap R₀.finish :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQLenCap R₀.finish)
      have hCmidI : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.init ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init + 400 ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap Cmid.init =
            compQWeight routerQLenCap R₀.init ∧
          compVarCount Cmid.init ≤ compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init + 10 ∧
          compLeafNodes Cmid.init ≤ compSmallCtrlNodes R₀.init + compLoopCtrlNodes R₀.init + 6 ∧
          compSmallCtrlNodes Cmid.init ≤ 3 * compSmallCtrlNodes R₀.init + 10 ∧
          compLoopCtrlNodes Cmid.init = compLoopCtrlNodes R₀.init := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, liftCompLen, compQWeight, compVarCount, compLeafNodes,
          compSmallCtrlNodes, compLoopCtrlNodes]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [liftCompLen_renameM]
          dsimp only [Expr.renameM, fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, dynOpQTbl, dynOpLen]
          simp only [liftExprLen, qFree, dynOpQTbl, tightExprLen, dynOpLen, Option.isSome,
            Bool.not_false, Bool.and_true, ↓reduceIte]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hLSI _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWI
        · rw [compVarCount_renameM]
          dsimp only [Expr.renameM]; simp only [exprVarCount, hSpV]
          refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hVSI _) _) _) _).trans ?_
          omega
        · rw [compLeafNodes_renameM]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hLfSI _) _) _) _).trans (by omega)
        · rw [compSmallCtrlNodes_renameM]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSCSI _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [compLoopCtrlNodes_renameM]
          simp only [Nat.zero_add, Nat.add_zero]; exact hLCSI
      have hCmidH : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.handle ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle + 4200 ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap Cmid.handle =
            compQWeight routerQLenCap R₀.handle ∧
          compVarCount Cmid.handle ≤ compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle + 140 ∧
          compLeafNodes Cmid.handle ≤ compSmallCtrlNodes R₀.handle + compLoopCtrlNodes R₀.handle + 6 ∧
          compSmallCtrlNodes Cmid.handle ≤ 3 * compSmallCtrlNodes R₀.handle + 10 ∧
          compLoopCtrlNodes Cmid.handle = compLoopCtrlNodes R₀.handle := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, liftCompLen, compQWeight, compVarCount, compLeafNodes,
          compSmallCtrlNodes, compLoopCtrlNodes]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [liftCompLen_renameM]
          simp only [liftExprLen, qFree, tightExprLen]
          rw [qFree_renameM, qFree_renameM, hQFQ, hQFR, tightExprLen_renameM, tightExprLen_renameM]
          simp only [Bool.and_true, ↓reduceIte]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hLSH _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWH
        · rw [compVarCount_renameM]
          simp only [exprVarCount]
          rw [exprVarCount_renameM, exprVarCount_renameM]
          refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hVSH _) _) _) _).trans ?_
          omega
        · rw [compLeafNodes_renameM]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hLfSH _) _) _) _).trans (by omega)
        · rw [compSmallCtrlNodes_renameM]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSCSH _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [compLoopCtrlNodes_renameM]
          simp only [Nat.zero_add, Nat.add_zero]; exact hLCSH
      have hCmidF : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.finish ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish + 400 ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap Cmid.finish =
            compQWeight routerQLenCap R₀.finish ∧
          compVarCount Cmid.finish ≤ compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish + 20 ∧
          compLeafNodes Cmid.finish ≤ compSmallCtrlNodes R₀.finish + compLoopCtrlNodes R₀.finish + 6 ∧
          compSmallCtrlNodes Cmid.finish ≤ 3 * compSmallCtrlNodes R₀.finish + 10 ∧
          compLoopCtrlNodes Cmid.finish = compLoopCtrlNodes R₀.finish := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, liftCompLen, compQWeight, compVarCount, compLeafNodes,
          compSmallCtrlNodes, compLoopCtrlNodes]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [liftCompLen_renameM]
          dsimp only [Expr.renameM]
          simp only [liftExprLen, qFree, tightExprLen, Bool.true_and, ↓reduceIte]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hLSF _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWF
        · rw [compVarCount_renameM]
          dsimp only [Expr.renameM]; simp only [exprVarCount]
          refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hVSF _) _) _) _).trans ?_
          omega
        · rw [compLeafNodes_renameM]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hLfSF _) _) _) _).trans (by omega)
        · rw [compSmallCtrlNodes_renameM]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSCSF _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [compLoopCtrlNodes_renameM]
          simp only [Nat.zero_add, Nat.add_zero]; exact hLCSF
      have hB_L := hB.qfLen; have hB_Q := hB.qLen; have hB_V := hB.varC
      have hB_SC := hB.smallCtrl; have hB_LC := hB.loopCtrl
      dsimp only [substQueryRed, liftCompLen]
      refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_right (Nat.add_le_add_right hSubI _) _)
        (Nat.add_le_add_right (Nat.add_le_add_right hSubH _) _))
        (Nat.add_le_add_right (Nat.add_le_add_right hSubF _) _)) 400).trans ?_
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
      omega
    · dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC,
        compOpW_inlOpsC, compOpW_inlOpsC]
      have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
          f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
        funext o; rcases o with (p | (_ | _)) | _ <;> rfl
      rw [hopW]
      refine (compOpW_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) _).trans ?_
      have hSubI := compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpW f8OpW) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvI
        (rExpr := liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])))
        (by rw [exprOpW_liftStaticE]; rfl) Cmid.init
      have hSubH := compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpW f8OpW) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvHF
        (rExpr := Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), (fig8SmCodecDF ℓ Pt).Q]) .zero))
        le_rfl Cmid.handle
      have hSubF := compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpW f8OpW) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvF
        (rExpr := Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero))
        le_rfl Cmid.finish
      have hQMono : ∀ {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
            (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t),
          compQWeight (fun g => compOpW (dynOpW f8OpW)
            (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g)) c ≤
          compQWeight routerQOpWCap c := by
        intro Γ t c; induction c with
        | ret _ | sample _ _ => exact le_rfl
        | query g _ => exact (hRtr g).2.1
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            exact Nat.add_le_add ih1 ih2
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      have hQI := hQMono Cmid.init; have hQH := hQMono Cmid.handle; have hQF := hQMono Cmid.finish
      have hWI : compOpW (dynOpW f8OpW) (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤ compOpW ckaOpW R₀.init :=
        (le_of_eq (compOpW_liftStaticC_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) _)).trans (hQFW R₀.init)
      have hWH : compOpW (dynOpW f8OpW) (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤ compOpW ckaOpW R₀.handle :=
        (le_of_eq (compOpW_liftStaticC_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) _)).trans (hQFW R₀.handle)
      have hWF : compOpW (dynOpW f8OpW) (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤ compOpW ckaOpW R₀.finish :=
        (le_of_eq (compOpW_liftStaticC_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) _)).trans (hQFW R₀.finish)
      have hQWI : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap
            (liftStaticC (compilePureAuxComp M₀ R₀.init)) = compQWeight routerQOpWCap R₀.init :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.init)
      have hQWH : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap
            (liftStaticC (compilePureAuxComp M₀ R₀.handle)) = compQWeight routerQOpWCap R₀.handle :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.handle)
      have hQWF : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap
            (liftStaticC (compilePureAuxComp M₀ R₀.finish)) = compQWeight routerQOpWCap R₀.finish :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.finish)
      have hCmidWI : compOpW (dynOpW f8OpW) Cmid.init ≤ compOpW ckaOpW R₀.init ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.init =
            compQWeight routerQOpWCap R₀.init := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, compOpW, exprOpW, compQWeight]
        refine ⟨?_, ?_⟩
        · rw [compOpW_renameM, exprOpW_renameM, hSpW]
          dsimp only [exprOpW]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hWI _) _) _) _).trans (by omega)
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWI
      have hCmidWH : compOpW (dynOpW f8OpW) Cmid.handle ≤ compOpW ckaOpW R₀.handle ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.handle =
            compQWeight routerQOpWCap R₀.handle := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, compOpW, exprOpW, compQWeight]
        refine ⟨?_, ?_⟩
        · rw [compOpW_renameM, exprOpW_renameM, exprOpW_renameM, hQW, hRW]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hWH _) _) _) _).trans (by omega)
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWH
      have hCmidWF : compOpW (dynOpW f8OpW) Cmid.finish ≤ compOpW ckaOpW R₀.finish ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.finish =
            compQWeight routerQOpWCap R₀.finish := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          Expr.wkTop1, callAdaptR, compOpW, exprOpW, compQWeight]
        refine ⟨?_, ?_⟩
        · rw [compOpW_renameM, exprOpW_renameM, exprOpW_renameM]
          dsimp only [exprOpW]
          exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hWF _) _) _) _).trans (by omega)
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWF
      have hB_W := hB.opW; have hB_QW := hB.qOpW
      dsimp only [substQueryRed, compOpW, exprOpW]
      simp only [Nat.add_zero]
      refine (Nat.add_le_add (Nat.add_le_add hSubI hSubH) hSubF).trans ?_
      simp only [Nat.mul_zero, Nat.add_zero]
      exact (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add hCmidWI.1 (hQI.trans (le_of_eq hCmidWI.2)))
        (Nat.add_le_add hCmidWH.1 (hQH.trans (le_of_eq hCmidWH.2))))
        (Nat.add_le_add hCmidWF.1 (hQF.trans (le_of_eq hCmidWF.2)))).trans (by omega)
    · have hCmidOps : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)) (liftStaticC (compilePureAuxComp M₀ c)) := fun c =>
        compOps_liftStaticC_fig8 _
          (Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_compilePureAuxComp M₀
            (P := fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
              (encPt := encPt) (encT := encT) (lam := lam) o = true)
            (exprOps_ckaOpMacro_smallHmac defaultIdOf B0)
            (fun s => by cases s <;> trivial)
            (fun g => by cases g <;> trivial) c)
      refine redOps_elimDynRed_smallHmac _ ?_ ?_ ?_
      · dsimp only [substQueryRed]
        exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtr g).2.2)
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])))
          (fun _ v => by cases v with | zero => trivial | succ w => exact nomatch w)
          (by dsimp only [initRouterStExpr, liftStaticE, ExprOps]; repeat' constructor) Cmid.init
          ⟨by dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, ExprOps]; trivial,
           trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
           by dsimp only [CompOps, ExprOps]; repeat' constructor⟩,
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
      · dsimp only [substQueryRed]
        exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtr g).2.2)
          (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), (fig8SmCodecDF ℓ Pt).Q]) .zero))
          (fun _ v => by cases v with | zero => dsimp only [ExprOps]; trivial | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
          (by dsimp only [ExprOps]) Cmid.handle
          ⟨trivial, ⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2
              (exprOps_liftStaticE_fig8 _ (by dsimp only [fig8AdaptQDF, fig8AdaptQ, ExprOps]; repeat' constructor))⟩,
           trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
           ⟨⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2
              (exprOps_liftStaticE_fig8 _ (by dsimp only [fig8AdaptRDF, fig8AdaptR, ExprOps]; repeat' constructor))⟩,
            by dsimp only [CompOps, ExprOps]; repeat' constructor⟩⟩,
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
      · dsimp only [substQueryRed]
        exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtr g).2.2)
          (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero))
          (fun _ v => by cases v with | zero => trivial | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
          (by dsimp only [ExprOps]) Cmid.finish
          ⟨trivial, by dsimp only [ckaDFToFig8AdaptersExt, Expr.wkTop1, CompOps, ExprOps]; repeat' constructor,
           trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
           by dsimp only [ckaDFToFig8AdaptersExt, Expr.wkTop1, CompOps, ExprOps]; repeat' constructor⟩,
          by dsimp only [CompOps, ExprOps]⟩
  · let R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (fsaeadHeaderIface ℓ Pt) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
      { σ := .unit
        init := .ret (.pair .unit .unit)
        handle := .ret (.pair (.inl .none) .unit)
        finish := .ret (.bool false) }
    have hDef : compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ = R_fb := by
      dsimp only [compileFsMultiDFAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]
    rw [hDef]
    refine ⟨?_, ?_, redOps_elimDynRed_smallHmac R_fb (by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor)
      (by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor)
      (by dsimp only [R_fb, CompOps, ExprOps])⟩
    · have hER := liftCompLen_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) (fun _ => 1100) R_fb
      change liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).init)) +
        liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).handle)) +
        liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).finish)) ≤ _
      rw [liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]
      refine hER.trans ?_
      dsimp only [R_fb, liftCompLen]
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
    · have hER := compOpW_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) R_fb
      change compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).init)) +
        compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).handle)) +
        compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb).finish)) ≤ _
      rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC,
        compOpW_inlOpsC, compOpW_inlOpsC]
      have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
          f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
        funext o; rcases o with (p | (_ | _)) | _ <;> rfl
      rw [hopW]
      refine hER.trans ?_
      dsimp only [R_fb, compOpW, exprOpW]; exact Nat.zero_le _

set_option maxHeartbeats 400000 in
/-- Tight bound for `elimDynRed LiftF dummyFsStage2AtomicProgExt` (fallback branch). -/
theorem elimDynRed_dummyFsStage2AtomicProgExt_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam)
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤ 6000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish = 0 ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  intro R RS
  by_cases hG : ℓ < 10 ^ 6
  · let R_pos := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam
      (I₂ := fsaeadHeaderIface ℓ Pt)
      (C₁ := prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      (fSortCKA ℓ Pt) (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) .unit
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
      (.ret (.bool false))
    have hDef : dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam = R_pos := by
      dsimp only [dummyFsStage2AtomicProgExt, ReductionDsl.MacroLift.guardRed]
      split_ifs; rfl
    dsimp only [R, RS]
    rw [hDef]
    obtain ⟨_, _, _, hQL, hRL, hSpW, _, _, hQW, hRW, _, _, _, _, _, _, _, hQFQ, hQFR⟩ :=
      fig8AdaptersExt_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
    refine ⟨?_, ?_, ?_⟩
    · have hER := liftCompLen_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) (fun _ => 1100) R_pos
      change liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_pos).init)) +
        liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_pos).handle)) +
        liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_pos).finish)) ≤ _
      rw [liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]
      refine hER.trans ?_
      dsimp only [R_pos, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
        Expr.wkTop1, callAdaptR, liftStaticC, liftCompLen]
      rw [liftCompLen_renameM, liftCompLen_renameM, liftCompLen_renameM]
      dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, dynOpQTbl, dynOpLen]
      simp only [liftCompLen, liftExprLen, qFree, tightExprLen]
      rw [qFree_renameM, qFree_renameM, qFree_renameM, qFree_renameM, qFree_renameM,
        hQFQ, hQFR, tightExprLen_renameM, tightExprLen_renameM, tightExprLen_renameM,
        tightExprLen_renameM, tightExprLen_renameM]
      simp only [liftExprLen, qFree, dynOpQTbl, tightExprLen, dynOpLen, liftStaticE, Option.isSome,
        Bool.not_false, Bool.and_true, ↓reduceIte]
      omega
    · have hER := compOpW_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) R_pos
      change compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_pos).init)) +
        compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_pos).handle)) +
        compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_pos).finish)) = 0
      rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC,
        compOpW_inlOpsC, compOpW_inlOpsC]
      have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
          f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
        funext o; rcases o with (p | (_ | _)) | _ <;> rfl
      rw [hopW]
      refine Nat.eq_zero_of_le_zero (hER.trans ?_)
      dsimp only [R_pos, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
        Expr.wkTop1, callAdaptR, liftStaticC]
      simp only [compOpW, exprOpW, compOpW_renameM, exprOpW_renameM, hSpW, hQW, hRW]
      dsimp only [liftStaticE, exprOpW]; omega
    · refine redOps_elimDynRed_smallHmac R_pos ?_ ?_ ?_
      · exact ⟨by dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, ExprOps]; trivial,
          trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (by
            dsimp only [liftStaticC, liftStaticE, CompOps, ExprOps]; repeat' constructor),
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
      · exact ⟨trivial, ⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2
            (exprOps_liftStaticE_fig8 _ (by dsimp only [fig8AdaptQDF, fig8AdaptQ, ExprOps]; repeat' constructor))⟩,
          trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (by
            dsimp only [liftStaticC, liftStaticE, CompOps, ExprOps]; repeat' constructor),
          ⟨⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2
            (exprOps_liftStaticE_fig8 _ (by dsimp only [fig8AdaptRDF, fig8AdaptR, ExprOps]; repeat' constructor))⟩,
           by dsimp only [CompOps, ExprOps]; repeat' constructor⟩⟩
      · exact ⟨trivial, by dsimp only [ckaDFToFig8AdaptersExt, Expr.wkTop1, CompOps, ExprOps]; repeat' constructor,
          trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (by
            dsimp only [liftStaticC, liftStaticE, CompOps, ExprOps]),
          by dsimp only [ckaDFToFig8AdaptersExt, Expr.wkTop1, CompOps, ExprOps]; repeat' constructor⟩
  · let R_neg : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (fsaeadHeaderIface ℓ Pt) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
      { σ := .unit
        init := .ret (.pair .unit .unit)
        handle := .ret (.pair (.inl .none) .unit)
        finish := .ret (.bool false) }
    have hDef : dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam = R_neg := by
      dsimp only [dummyFsStage2AtomicProgExt, ReductionDsl.MacroLift.guardRed]
      split_ifs; rfl
    dsimp only [R, RS]
    rw [hDef]
    refine ⟨?_, ?_, redOps_elimDynRed_smallHmac R_neg (by dsimp only [R_neg, CompOps, ExprOps]; repeat' constructor)
      (by dsimp only [R_neg, CompOps, ExprOps]; repeat' constructor)
      (by dsimp only [R_neg, CompOps, ExprOps])⟩
    · have hER := liftCompLen_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) (fun _ => 1100) R_neg
      change liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_neg).init)) +
        liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_neg).handle)) +
        liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_neg).finish)) ≤ _
      rw [liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]
      refine hER.trans ?_
      dsimp only [R_neg, liftCompLen]
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
    · have hER := compOpW_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) R_neg
      change compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_neg).init)) +
        compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_neg).handle)) +
        compOpW (sessOpWTight ℓ) (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
            (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_neg).finish)) = 0
      rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC,
        compOpW_inlOpsC, compOpW_inlOpsC]
      have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
          f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
        funext o; rcases o with (p | (_ | _)) | _ <;> rfl
      rw [hopW]
      exact Nat.eq_zero_of_le_zero (hER.trans (by dsimp only [R_neg, compOpW, exprOpW]; exact le_rfl))

/-- Tight bound for `elimDynRed LiftF (liftStaticRed (dummyFig8SmRed ...))`. -/
theorem elimDynRed_liftStaticRed_dummyFig8SmRed_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (liftStaticRed (dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤ 1000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish = 0 ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  let R₀ := liftStaticRed (dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))
  refine ⟨?_, ?_, ?_⟩
  · have hER := liftCompLen_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) (fun _ => 1100) R₀
    change liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
          (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R₀).init)) +
      liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
          (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R₀).handle)) +
      liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
          (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R₀).finish)) ≤ _
    rw [liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
      liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
      liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]
    refine hER.trans ?_
    dsimp only [R₀, liftStaticRed, dummyFig8SmRed, liftStaticC, liftStaticE, liftCompLen]
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
  · dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC,
      compOpW_inlOpsC, compOpW_inlOpsC]
    dsimp only [elimDynRed, liftStaticRed, dummyFig8SmRed, elimDynComp, elimDynExpr,
      liftStaticC, liftStaticE, compOpW, exprOpW]; rfl
  · dsimp only [elimDynRed, liftStaticRed, dummyFig8SmRed, elimDynComp, elimDynExpr,
      liftStaticC, liftStaticE, RedOps, CompOps, ExprOps]; repeat' constructor

/-- Tight bound for `elimDynRed LiftF (liftStaticRed (dummyFig8SmDFRed ...))`. -/
theorem elimDynRed_liftStaticRed_dummyFig8SmDFRed_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤ 1000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish = 0 ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  let R₀ := liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))
  refine ⟨?_, ?_, ?_⟩
  · have hER := liftCompLen_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) (fun _ => 1100) R₀
    change liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
          (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R₀).init)) +
      liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
          (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R₀).handle)) +
      liftCompLen _ _ _ _ _ _ _ (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC
          (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsC (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R₀).finish)) ≤ _
    rw [liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
      liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
      liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]
    refine hER.trans ?_
    dsimp only [R₀, liftStaticRed, dummyFig8SmDFRed, liftStaticC, liftStaticE, liftCompLen]
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
  · dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC,
      compOpW_inlOpsC, compOpW_inlOpsC]
    dsimp only [elimDynRed, liftStaticRed, dummyFig8SmDFRed, elimDynComp, elimDynExpr,
      liftStaticC, liftStaticE, compOpW, exprOpW]; rfl
  · dsimp only [elimDynRed, liftStaticRed, dummyFig8SmDFRed, elimDynComp, elimDynExpr,
      liftStaticC, liftStaticE, RedOps, CompOps, ExprOps]; repeat' constructor

end MultiFsTransfers

end Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros
