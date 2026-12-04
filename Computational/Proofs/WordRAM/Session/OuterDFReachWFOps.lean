/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported RedOps and RedGenOK1 theorems
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import fig8UnliftedOpB, sessUnliftedOpB, sessPureOpB, and RedGenOK1 helpers appear in exported theorems
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted

/-!
# `RedOps` Coverage and `RedGenOK1` Corollaries for `OuterDF` Reductions (`OuterDFReachWFOps`)

**Not trusted.** Discharges pre-lift and post-lift operator coverage (`RedOps`) for the `OuterDF`
slice of `v1SessionRedsHaltedClamped`:

* **§1 Parametric compiler `RedOps` combinators**: proves operator-predicate preservation across
  `guardRed`, `compilePureAuxRed`, `substQueryRed` (`BundlesMultiFsBase`), `clampDFRed`, and
  `clampDFFsRed` without unfolding any shallow reduction AST.
* **§2 Unconditional `RedOps` for all 7 `DeliverForge` families (`challSimDF`, `B_cka`, `B_prng`,
  `B_fs`, `B_cka_u`, `B_prng_u`, `B_fs_u`)**: proves `RedOps (fun o => fig8UnliftedOpB o = true)`,
  transfers across `fig8ToSessOps`, `liftSessBaseRed`, and `reSampR` to `RedOps sessPureOpB` and
  `RedQueriesIn (fun g => sessFlatTag g = true)`, and closes `RedGenOK1` at `B = 35`,
  `RAMMacros.none` (`64 ≤ w ≤ 192`) for all four CKA/PRNG `DeliverForge` families (`B_cka`,
  `B_prng`, `B_cka_u`, `B_prng_u`).
* **§3 `simFig8` and `simDeliverForge` wrapper `RedOps` reduction**: discharges the exposed outer
  init/finish/dispatch combinators of `simFig8RedProgHalted` and `simDeliverForgeRedProgHalted`,
  reducing their `RedOps` to `CompOps` on the module-opaque step leaves and `.ghostStateSplit`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec LawfulBitCodec RAMMacros Fits)
open ReductionDsl (Sig Ty Var Ops Expr Comp Iface GameCodec CostedReduction
  AtomicPureOp AtomicBaseUnif UniformSamplerTag FSAEADTag SMTagDF
  atomicSig atomicFsOps atomicFig8Ops atomicSessionOps
  ckaTargetIface prngTargetIface fsaeadHeaderIface fig8SmIface fig8SmIfaceDF
  coinOnlyBaseIface slotOtccaTargetIface)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (lIds)
open CryptoVerification.E2E (Bytes v1SessionRedsPaper v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq)
open CryptoVerification.E2E.RAM (CkaG PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Session.OuterDFReachWFOps

open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compLitK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono
  exprOps_renameM compOps_renameM)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps sessBaseIface
  liftSessBaseRed reSampEC sessReSampFn sessReSampWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB sessUnliftedOpB
  sessPureOpB sessPureExtCode sessBaseExtCodeC sessFlatTag sessWireAnsA
  ckaSessQueryCode prngSessQueryCode
  fig8ToSessOps_redOps reSamp_liftSessBaseRed_redOps reSamp_liftFig8_redOps
  reSamp_liftFig8_queriesIn_flat fig8RedGenOK1_cka fig8RedGenOK1_prng)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsPureOpB fsPreOpB0 fsPreOpB
  exprOps_compilePureExpr compOps_compilePureComp)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureExpr compilePureComp)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle PureAuxAdapters
  compilePureAuxExpr compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (prgZeroMacroBundle multiMacroBundle
  slotSwMacroBundle)
open Computational.Proofs.ReductionDsl.Fig8Atomic (opPure opPtEncPk opSym opGrp
  pkLitExpr idKeyLitExpr optBytesEqExpr optPtEqExpr lPubOfExpr chainGenExpr
  aeadEncExpr aeadDecExpr appAux unitsPowExpr fsInitSendExpr fsInitRecvExpr fsSendExpr fsRecvExpr
  ckaInitAExpr ckaInitBExpr ckaSendExpr ckaRecvExpr prngInitExpr prngUpExpr
  lamIExpr defaultEExpr eqPtExpr eqMExpr lctEqBody eqEExpr smEqCtExpr smBlankExpr)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmDFRed clampDFRed clampDFFsRed
  clampSessionCostedReductions clampSessionCostedReductionFamily
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductionFamily_of_gt)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8SplitIn fig8AdaptQ
  fig8AdaptR fig8AdaptQDF fig8AdaptRDF smToFig8Adapters smDFToFig8Adapters
  ckaToFig8Adapters ckaDFToFig8Adapters)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (smOpMacro smSampMacro
  smDFSampMacro ckaOpMacro ckaSampMacro prngSampMacro fsSampMacro
  smPureAuxBundle smDFPureAuxBundle ckaPureAuxBundle prngPureAuxBundle fsPureAuxBundle
  compileSmAtomic compileSmDFAtomic compileCkaAtomic compileCkaDFAtomic
  compilePrngAtomic compilePrngDFAtomic compileFsAtomic compileFsDFAtomic)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (exprWk1 liftEnv1 liftEnv2
  liftEnvFst liftEnvFold liftEnvPred2 liftEnvMk3 envId1 envFst2 envSwapFst2
  substExpr substNoQueryComp callBinaryComp substQueryComp substQueryRed
  liftFsExpr liftBaseSamp liftFsCoinComp liftFsSlotComp liftNoQuerySlotComp
  hybSessStTy saltSlotStAtomTy toFsTag
  initHybSessStExpr emptySaltSlotAtomExpr realTrStep realChStep realCsStep realCrStep
  realDlStep realIjStep slotOtccaImpl liftSlotHybStep slotTrStep slotChStep slotCsStep
  slotCrStep slotDlStep slotIjStep initRouterStExpr ensureSessInit initRealSessComp
  initSlotSessComp mapRrWithPubExpr runLazyPubSess routerQueryMacro
  fsMultiSampMacro fsMultiPureAuxBundle compileFsMultiAtomic compileFsMultiDFAtomic)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg
  redCKAAuthDFCasePaperAtomicProg redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsStage2AtomicProg
  dummyPrngStage2AtomicProg redCKAAuthDFPaperBucketAtomicProg
  redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (
  redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiBucketAtomicProg
  redFSAuthDFPaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg
  redFSAuthDFShiftedDir2PaperMultiAtomicProg)

/-! ## 1. Parametric Compiler `RedOps` Combinators -/

section GenericCombinators

theorem redOps_guardRed {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {P : O.Op → Prop} (cond : Prop) [Decidable cond] (R : CostedReduction O I G Cd rIn aIn aOut out)
    (dAIn : Expr O [] aIn) (dR : Expr O [] Cd.R) (dOut : Expr O [] out)
    (hR : RedOps P R) (hdAIn : ExprOps P dAIn) (hdR : ExprOps P dR) (hdOut : ExprOps P dOut) :
    RedOps P (guardRed cond R dAIn dR dOut) := by
  unfold guardRed
  split_ifs
  · exact hR
  · exact ⟨⟨(exprOps_renameM dAIn _).2 hdAIn, trivial⟩, ⟨(exprOps_renameM dR _).2 hdR, trivial⟩,
      (exprOps_renameM dOut _).2 hdOut⟩

theorem exprOps_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {P : O₂.Op → Prop} (hOp : ∀ o, ExprOps P (M.opMacro o)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      ExprOps P (compilePureAuxExpr M e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil => trivial
  | _, _, .op o a =>
    ⟨exprOps_compilePureAuxExpr M hOp a, (exprOps_renameM (M.opMacro o) _).2 (hOp o)⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => exprOps_compilePureAuxExpr M hOp a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b | _, _, .tget a b | _, _, .letE a b =>
    ⟨exprOps_compilePureAuxExpr M hOp a, exprOps_compilePureAuxExpr M hOp b⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c =>
    ⟨exprOps_compilePureAuxExpr M hOp a, exprOps_compilePureAuxExpr M hOp b, exprOps_compilePureAuxExpr M hOp c⟩

theorem compOps_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {P : O₂.Op → Prop} (hOp : ∀ o, ExprOps P (M.opMacro o))
    (hSamp : ∀ s, CompOps P (M.sampMacro s)) (hQuery : ∀ g, CompOps P (M.queryMacro g)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      CompOps P (compilePureAuxComp M c)
  | _, _, .ret e => exprOps_compilePureAuxExpr M hOp e
  | _, _, .bind c k =>
    ⟨compOps_compilePureAuxComp M hOp hSamp hQuery c, compOps_compilePureAuxComp M hOp hSamp hQuery k⟩
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    ⟨exprOps_compilePureAuxExpr M hOp b, compOps_compilePureAuxComp M hOp hSamp hQuery c,
      compOps_compilePureAuxComp M hOp hSamp hQuery d⟩
  | _, _, .sample s e =>
    ⟨exprOps_compilePureAuxExpr M hOp e, (compOps_renameM (M.sampMacro s) _).2 (hSamp s)⟩
  | _, _, .query g e =>
    ⟨exprOps_compilePureAuxExpr M hOp e, (compOps_renameM (M.queryMacro g) _).2 (hQuery g)⟩
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body
  | _, _, .mapM _ e body =>
    ⟨exprOps_compilePureAuxExpr M hOp e, compOps_compilePureAuxComp M hOp hSamp hQuery body⟩
  | _, _, .consumeFirstM _ l p mk =>
    ⟨exprOps_compilePureAuxExpr M hOp l, compOps_compilePureAuxComp M hOp hSamp hQuery p,
      exprOps_compilePureAuxExpr M hOp mk⟩
  | _, _, .foldM _ l z f =>
    ⟨exprOps_compilePureAuxExpr M hOp l, exprOps_compilePureAuxExpr M hOp z,
      compOps_compilePureAuxComp M hOp hSamp hQuery f⟩

theorem redOps_compilePureAuxRed {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂} (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (Ad : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁) {P : O₂.Op → Prop} (hOp : ∀ o, ExprOps P (M.opMacro o))
    (hSamp : ∀ s, CompOps P (M.sampMacro s)) (hQuery : ∀ g, CompOps P (M.queryMacro g))
    (hSplit : ExprOps P Ad.splitIn) (hAIn : ExprOps P Ad.adaptAIn) (hQ : ExprOps P Ad.adaptQ)
    (hR : ExprOps P Ad.adaptR) (hAOut : ExprOps P Ad.adaptAOut) (hOut : ExprOps P Ad.adaptOut) :
    RedOps P (compilePureAuxRed M Ad R) :=
  ⟨⟨hSplit, trivial, trivial, (compOps_renameM (compilePureAuxComp M R.init) _).2
        (compOps_compilePureAuxComp M hOp hSamp hQuery R.init),
      ⟨trivial, (exprOps_renameM Ad.adaptAIn _).2 hAIn⟩, trivial, trivial⟩,
    ⟨trivial, ⟨trivial, (exprOps_renameM Ad.adaptQ _).2 hQ⟩, trivial,
      (compOps_renameM (compilePureAuxComp M R.handle) _).2
        (compOps_compilePureAuxComp M hOp hSamp hQuery R.handle),
      ⟨trivial, (exprOps_renameM Ad.adaptR _).2 hR⟩, trivial, trivial⟩,
    ⟨trivial, ⟨trivial, (exprOps_renameM Ad.adaptAOut _).2 hAOut⟩, trivial,
      (compOps_renameM (compilePureAuxComp M R.finish) _).2
        (compOps_compilePureAuxComp M hOp hSamp hQuery R.finish),
      trivial, (exprOps_renameM Ad.adaptOut _).2 hOut⟩⟩

private theorem exprOps_exprWk1 {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {a t : Ty S} {Γ : List (Ty S)} {e : Expr O Γ t} (he : ExprOps P e) : ExprOps P (exprWk1 (a := a) e) :=
  (exprOps_renameM e _).2 he

private theorem envMap_liftEnv1_ops {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {a : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v)) : ∀ ⦃u⦄ (v : Var (a :: Γ) u), ExprOps P (liftEnv1 envMap v)
  | _, .zero => trivial
  | _, .succ w => exprOps_exprWk1 (h w)

private theorem envMap_liftEnv2_ops {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {a b : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v)) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), ExprOps P (liftEnv2 envMap v)
  | _, .zero => trivial
  | _, .succ .zero => trivial
  | _, .succ (.succ w) => exprOps_exprWk1 (exprOps_exprWk1 (h w))

private theorem envMap_liftEnvFst_ops {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {a rStTy : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v)) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), ExprOps P (liftEnvFst (rStTy := rStTy) envMap v)
  | _, .zero => trivial
  | _, .succ w => exprOps_exprWk1 (h w)

private theorem envMap_liftEnvFold_ops {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {a b rStTy : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v)) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), ExprOps P (liftEnvFold (rStTy := rStTy) envMap v)
  | _, .zero => trivial
  | _, .succ .zero => trivial
  | _, .succ (.succ w) => exprOps_exprWk1 (exprOps_exprWk1 (h w))

private theorem envMap_liftEnvPred2_ops {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {a x : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v)) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), ExprOps P (liftEnvPred2 (x := x) envMap v)
  | _, .zero => trivial
  | _, .succ w => exprOps_exprWk1 (exprOps_exprWk1 (h w))

private theorem envMap_liftEnvMk3_ops {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {a y x : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v)) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), ExprOps P (liftEnvMk3 (y := y) (x := x) envMap v)
  | _, .zero => trivial
  | _, .succ w => exprOps_exprWk1 (exprOps_exprWk1 (exprOps_exprWk1 (h w)))

theorem exprOps_substExpr {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e) :
    ∀ {Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (_ : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v)),
      ExprOps P (substExpr envMap e) := by
  induction e with
  | var v => intro Δ envMap hEnv; exact hEnv v
  | unit | bool _ | nat _ | none | nil => intro Δ envMap hEnv; trivial
  | op o a ih => intro Δ envMap hEnv; exact ⟨he.1, ih he.2 envMap hEnv⟩
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
    intro Δ envMap hEnv; exact ih he envMap hEnv
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2
  | and a b ih1 ih2 | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2
  | appendL _ a b ih1 ih2 | tget a b ih1 ih2 =>
    intro Δ envMap hEnv; exact ⟨ih1 he.1 envMap hEnv, ih2 he.2 envMap hEnv⟩
  | letE a b ih1 ih2 | findB _ a b ih1 ih2 | anyB _ a b ih1 ih2 | mapB _ a b ih1 ih2 =>
    intro Δ envMap hEnv
    exact ⟨ih1 he.1 envMap hEnv, ih2 he.2 (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv)⟩
  | ite a b c ih1 ih2 ih3 | tset a b c ih1 ih2 ih3 =>
    intro Δ envMap hEnv
    exact ⟨ih1 he.1 envMap hEnv, ih2 he.2.1 envMap hEnv, ih3 he.2.2 envMap hEnv⟩
  | caseOpt a b c ih1 ih2 ih3 =>
    intro Δ envMap hEnv
    exact ⟨ih1 he.1 envMap hEnv, ih2 he.2.1 envMap hEnv, ih3 he.2.2 (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv)⟩
  | caseSum a b c ih1 ih2 ih3 =>
    intro Δ envMap hEnv
    exact ⟨ih1 he.1 envMap hEnv, ih2 he.2.1 (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv),
      ih3 he.2.2 (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv)⟩
  | foldrB _ a b c ih1 ih2 ih3 =>
    intro Δ envMap hEnv
    exact ⟨ih1 he.1 envMap hEnv, ih2 he.2.1 envMap hEnv, ih3 he.2.2 (liftEnv2 envMap) (envMap_liftEnv2_ops hEnv)⟩

theorem compOps_substNoQueryComp {S : Sig} {O : Ops S} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {P : O.Op → Prop}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)} (e : Expr O Δ (I₁.smp.sDom s)),
      ExprOps P e → CompOps P (mapSamp s e)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (_ : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v))
      (c : Comp O I₁ Γ t) (hc0 : c.queries (fun _ => 1) (fun _ => 0) = 0),
      CompOps P c → CompOps P (substNoQueryComp mapSamp envMap c hc0)
  | _, _, _, envMap, hEnv, .ret e, _, hc => exprOps_substExpr e hc envMap hEnv
  | _, _, _, envMap, hEnv, .bind c k, _, hc =>
    ⟨compOps_substNoQueryComp mapSamp hSamp envMap hEnv c _ hc.1,
      compOps_substNoQueryComp mapSamp hSamp (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv) k _ hc.2⟩
  | _, _, _, envMap, hEnv, .ite b c d, _, hc =>
    ⟨exprOps_substExpr b hc.1 envMap hEnv, compOps_substNoQueryComp mapSamp hSamp envMap hEnv c _ hc.2.1,
      compOps_substNoQueryComp mapSamp hSamp envMap hEnv d _ hc.2.2⟩
  | _, _, _, envMap, hEnv, .caseOpt e n s, _, hc =>
    ⟨exprOps_substExpr e hc.1 envMap hEnv, compOps_substNoQueryComp mapSamp hSamp envMap hEnv n _ hc.2.1,
      compOps_substNoQueryComp mapSamp hSamp (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv) s _ hc.2.2⟩
  | _, _, _, envMap, hEnv, .caseSum e l r, _, hc =>
    ⟨exprOps_substExpr e hc.1 envMap hEnv,
      compOps_substNoQueryComp mapSamp hSamp (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv) l _ hc.2.1,
      compOps_substNoQueryComp mapSamp hSamp (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv) r _ hc.2.2⟩
  | _, _, _, envMap, hEnv, .sample s e, _, hc =>
    hSamp s (substExpr envMap e) (exprOps_substExpr e hc envMap hEnv)
  | _, _, _, _, _, .query _ _, hc0, _ => by simp [Comp.queries] at hc0
  | _, _, _, envMap, hEnv, .iter 0 e _, _, hc => ⟨exprOps_substExpr e hc.1 envMap hEnv, trivial⟩
  | _, _, _, envMap, hEnv, .iter (_ + 1) e body, _, hc =>
    ⟨exprOps_substExpr e hc.1 envMap hEnv,
      compOps_substNoQueryComp mapSamp hSamp (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv) body _ hc.2⟩
  | _, _, _, envMap, hEnv, .foldM 0 l z _, _, hc =>
    ⟨exprOps_substExpr l hc.1 envMap hEnv, exprOps_substExpr z hc.2.1 envMap hEnv, trivial⟩
  | _, _, _, envMap, hEnv, .foldM (_ + 1) l z f, _, hc =>
    ⟨exprOps_substExpr l hc.1 envMap hEnv, exprOps_substExpr z hc.2.1 envMap hEnv,
      compOps_substNoQueryComp mapSamp hSamp (liftEnv2 envMap) (envMap_liftEnv2_ops hEnv) f _ hc.2.2⟩
  | _, _, _, envMap, hEnv, .findM 0 l _, _, hc => ⟨exprOps_substExpr l hc.1 envMap hEnv, trivial⟩
  | _, _, _, envMap, hEnv, .findM (_ + 1) l p, _, hc =>
    ⟨exprOps_substExpr l hc.1 envMap hEnv,
      compOps_substNoQueryComp mapSamp hSamp (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv) p _ hc.2⟩
  | _, _, _, envMap, hEnv, .anyM 0 l _, _, hc => ⟨exprOps_substExpr l hc.1 envMap hEnv, trivial⟩
  | _, _, _, envMap, hEnv, .anyM (_ + 1) l p, _, hc =>
    ⟨exprOps_substExpr l hc.1 envMap hEnv,
      compOps_substNoQueryComp mapSamp hSamp (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv) p _ hc.2⟩
  | _, _, _, _, _, .mapM 0 _ _, _, _ => trivial
  | _, _, _, envMap, hEnv, .mapM (_ + 1) l f, _, hc =>
    ⟨exprOps_substExpr l hc.1 envMap hEnv,
      compOps_substNoQueryComp mapSamp hSamp (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv) f _ hc.2⟩
  | _, _, _, _, _, .consumeFirstM 0 _ _ _, _, _ => ⟨trivial, trivial⟩
  | _, _, _, envMap, hEnv, .consumeFirstM (_ + 1) l p mk, _, hc =>
    ⟨exprOps_substExpr l hc.1 envMap hEnv,
      compOps_substNoQueryComp mapSamp hSamp (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv) p _ hc.2.1,
      exprOps_substExpr mk hc.2.2 (liftEnv1 envMap) (envMap_liftEnv1_ops hEnv)⟩

private theorem exprOps_snd_var {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {a b : Ty S} {Γ : List (Ty S)} (v : Var Γ (.prod a b)) : ExprOps (O := O) P (.snd (.var v)) :=
  trivial

theorem compOps_substQueryComp {S : Sig} {O : Ops S} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {rStTy : Ty S} {P : O.Op → Prop}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)} (e : Expr O Δ (I₁.smp.sDom s)),
      ExprOps P e → CompOps P (mapSamp s e))
    (hQImpl : ∀ g, CompOps P (qImpl g)) : ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (_ : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v))
      (rExpr : Expr O Δ rStTy) (_ : ExprOps P rExpr)
      (c : Comp O I₁ Γ t),
      CompOps P c → CompOps P (substQueryComp mapSamp qImpl envMap rExpr c)
  | _, _, _, envMap, hEnv, rExpr, hrE, .ret e, hc =>
    ⟨exprOps_substExpr e hc envMap hEnv, hrE⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .bind c k, hc =>
    ⟨compOps_substQueryComp mapSamp qImpl hSamp hQImpl envMap hEnv rExpr hrE c hc.1,
      compOps_substQueryComp mapSamp qImpl hSamp hQImpl (liftEnvFst envMap)
        (envMap_liftEnvFst_ops hEnv) (.snd (.var .zero)) (exprOps_snd_var .zero) k hc.2⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .ite b c d, hc =>
    ⟨exprOps_substExpr b hc.1 envMap hEnv,
      compOps_substQueryComp mapSamp qImpl hSamp hQImpl envMap hEnv rExpr hrE c hc.2.1,
      compOps_substQueryComp mapSamp qImpl hSamp hQImpl envMap hEnv rExpr hrE d hc.2.2⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .caseOpt e n s, hc =>
    ⟨exprOps_substExpr e hc.1 envMap hEnv,
      compOps_substQueryComp mapSamp qImpl hSamp hQImpl envMap hEnv rExpr hrE n hc.2.1,
      compOps_substQueryComp mapSamp qImpl hSamp hQImpl (liftEnv1 envMap)
        (envMap_liftEnv1_ops hEnv) (exprWk1 rExpr) (exprOps_exprWk1 hrE) s hc.2.2⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .caseSum e l r, hc =>
    ⟨exprOps_substExpr e hc.1 envMap hEnv, compOps_substQueryComp mapSamp qImpl hSamp hQImpl (liftEnv1 envMap)
        (envMap_liftEnv1_ops hEnv) (exprWk1 rExpr) (exprOps_exprWk1 hrE) l hc.2.1,
      compOps_substQueryComp mapSamp qImpl hSamp hQImpl (liftEnv1 envMap)
        (envMap_liftEnv1_ops hEnv) (exprWk1 rExpr) (exprOps_exprWk1 hrE) r hc.2.2⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .sample s e, hc =>
    ⟨hSamp s _ (exprOps_substExpr e hc envMap hEnv), trivial, exprOps_exprWk1 hrE⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .query g e, hc =>
    ⟨⟨exprOps_substExpr e hc envMap hEnv, hrE⟩, trivial, trivial, (compOps_renameM (qImpl g) _).2 (hQImpl g)⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .iter _ e body, hc =>
    ⟨⟨exprOps_substExpr e hc.1 envMap hEnv, hrE⟩,
      compOps_substQueryComp mapSamp qImpl hSamp hQImpl (liftEnvFst envMap)
        (envMap_liftEnvFst_ops hEnv) (.snd (.var .zero)) (exprOps_snd_var .zero) body hc.2⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .foldM _ l z f, hc =>
    ⟨exprOps_substExpr l hc.1 envMap hEnv, ⟨exprOps_substExpr z hc.2.1 envMap hEnv, hrE⟩,
      compOps_substQueryComp mapSamp qImpl hSamp hQImpl (liftEnvFold envMap)
        (envMap_liftEnvFold_ops hEnv) (.snd (.var (.succ .zero))) (exprOps_snd_var (.succ .zero))
        f hc.2.2⟩
  | _, _, _, _, _, rExpr, hrE, .findM 0 _ _, _ => ⟨trivial, hrE⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .findM (K + 1) l p, hc => by
    dsimp only [substQueryComp]
    split_ifs with hc0
    · exact ⟨compOps_substNoQueryComp mapSamp hSamp envMap hEnv (.findM (K + 1) l p) hc0 hc,
        trivial, exprOps_exprWk1 hrE⟩
    · exact ⟨exprOps_substExpr l hc.1 envMap hEnv, ⟨trivial, hrE⟩, trivial,
        ⟨compOps_substQueryComp mapSamp qImpl hSamp hQImpl (liftEnvPred2 envMap)
          (envMap_liftEnvPred2_ops hEnv) (.snd (.var (.succ .zero)))
          (exprOps_snd_var (.succ .zero)) p hc.2,
          ⟨trivial, trivial, trivial⟩, trivial⟩,
        trivial⟩
  | _, _, _, _, _, rExpr, hrE, .anyM 0 _ _, _ => ⟨trivial, hrE⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .anyM (K + 1) l p, hc => by
    dsimp only [substQueryComp]
    split_ifs with hc0
    · exact ⟨compOps_substNoQueryComp mapSamp hSamp envMap hEnv (.anyM (K + 1) l p) hc0 hc,
        trivial, exprOps_exprWk1 hrE⟩
    · exact ⟨exprOps_substExpr l hc.1 envMap hEnv, ⟨trivial, hrE⟩, trivial, trivial,
        compOps_substQueryComp mapSamp qImpl hSamp hQImpl (liftEnvPred2 envMap)
          (envMap_liftEnvPred2_ops hEnv) (.snd (.var (.succ .zero)))
          (exprOps_snd_var (.succ .zero)) p hc.2⟩
  | _, _, _, _, _, rExpr, hrE, .mapM 0 _ _, _ => ⟨trivial, hrE⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .mapM (K + 1) l f, hc => by
    dsimp only [substQueryComp]
    split_ifs with hc0
    · exact ⟨compOps_substNoQueryComp mapSamp hSamp envMap hEnv (.mapM (K + 1) l f) hc0 hc,
        trivial, exprOps_exprWk1 hrE⟩
    · exact ⟨⟨exprOps_substExpr l hc.1 envMap hEnv, ⟨trivial, hrE⟩,
          compOps_substQueryComp mapSamp qImpl hSamp hQImpl (liftEnvPred2 envMap)
            (envMap_liftEnvPred2_ops hEnv) (.snd (.var (.succ .zero)))
            (exprOps_snd_var (.succ .zero)) f hc.2,
          ⟨trivial, trivial⟩, trivial⟩,
        ⟨trivial, trivial, trivial, trivial⟩, trivial, trivial⟩
  | _, _, _, _, _, rExpr, hrE, .consumeFirstM 0 _ _ _, _ => ⟨⟨trivial, trivial⟩, hrE⟩
  | _, _, _, envMap, hEnv, rExpr, hrE, .consumeFirstM (K + 1) l p mk, hc => by
    dsimp only [substQueryComp]
    split_ifs with hc0
    · exact ⟨compOps_substNoQueryComp mapSamp hSamp envMap hEnv (.consumeFirstM (K + 1) l p mk) hc0 hc,
        trivial, exprOps_exprWk1 hrE⟩
    · refine ⟨⟨exprOps_substExpr l hc.1 envMap hEnv, ⟨⟨trivial, trivial⟩, hrE⟩, trivial,
          ⟨⟨trivial, trivial, trivial⟩, trivial⟩,
          compOps_substQueryComp mapSamp qImpl hSamp hQImpl (liftEnvPred2 envMap)
            (envMap_liftEnvPred2_ops hEnv) (.snd (.var (.succ .zero)))
            (exprOps_snd_var (.succ .zero)) p hc.2.1,
          trivial,
          ⟨⟨trivial, exprOps_substExpr mk hc.2.2 (liftEnvMk3 envMap)
              (envMap_liftEnvMk3_ops hEnv), trivial⟩, trivial⟩,
          ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩,
        ⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem redOps_substQueryRed {S : Sig} {O : Ops S} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {κ : Type} {G : OracleSpec κ} {C_game : GameCodec S G}
    {rIn aIn aOut out rStTy : Ty S} {P : O.Op → Prop} (rInit : Expr O [rIn] rStTy)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (R : CostedReduction O I₁ G C_game rIn aIn aOut out) (hrInit : ExprOps P rInit)
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)} (e : Expr O Δ (I₁.smp.sDom s)),
      ExprOps P e → CompOps P (mapSamp s e))
    (hQImpl : ∀ g, CompOps P (qImpl g)) (hR : RedOps P R) : RedOps P (substQueryRed rInit mapSamp qImpl R) := by
  have henv1 : ∀ ⦃u⦄ (v : Var [rIn] u), ExprOps P (envId1 v)
    | _, .zero => trivial
  have henv2 : ∀ {b : Ty S} ⦃u⦄ (v : Var [R.σ, b] u), ExprOps P (envFst2 (r := rStTy) v)
    | _, _, .zero => trivial
    | _, _, .succ .zero => trivial
  exact ⟨⟨compOps_substQueryComp mapSamp qImpl hSamp hQImpl envId1 henv1 rInit hrInit R.init hR.1,
      trivial, trivial, trivial⟩,
    ⟨compOps_substQueryComp mapSamp qImpl hSamp hQImpl envFst2 henv2 (.snd (.var .zero))
        (exprOps_snd_var .zero) R.handle hR.2.1,
      trivial, trivial, trivial⟩,
    ⟨compOps_substQueryComp mapSamp qImpl hSamp hQImpl envFst2 henv2 (.snd (.var .zero))
        (exprOps_snd_var .zero) R.finish hR.2.2,
      trivial⟩⟩

end GenericCombinators

/-! ## 2. `fig8UnliftedOpB` Coverage for `BundlesCompilers` and `BundlesMultiFsBase` -/

section Fig8Macros

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

local notation "Fig8OpOK" =>
  (fun o : (aFig8Ops).Op => fig8UnliftedOpB o = true)

private theorem fig8Op_pkLit {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps Fig8OpOK (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, pk.bytes.toList_length]

private theorem fig8Op_idKeyLit {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps Fig8OpOK (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8,
    ik.publicKey.bytes.toList_length]

private theorem fig8Op_optBytesEq {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (aFig8Ops) Γ (.opt (.base (.bytes 32)))) (hx : ExprOps Fig8OpOK x) (hy : ExprOps Fig8OpOK y) :
    ExprOps Fig8OpOK (optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fig8Op_optPtEq {Γ : List (Ty (atomicSig ℓ Pt))} (x y : Expr (aFig8Ops) Γ (.opt (.base .pt)))
    (hx : ExprOps Fig8OpOK x) (hy : ExprOps Fig8OpOK y) :
    ExprOps Fig8OpOK (optPtEqExpr ℓ Pt C Dh encPt encT lam x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fig8Op_lPubOf {Γ : List (Ty (atomicSig ℓ Pt))} (cV : Expr (aFig8Ops) Γ ReductionDsl.wireSaltCtT)
    (hc : ExprOps Fig8OpOK cV) : ExprOps Fig8OpOK (lPubOfExpr ℓ Pt C Dh encPt encT lam cV) := by
  have hzero8 : Fig8OpOK (.inl (.inl (.bytesLit 8 (List.replicate 8 0#8)))) := by
    simp [fig8UnliftedOpB, compMFOpB, compLitK]
  dsimp only [lPubOfExpr, opPure, ExprOps]
  exact ⟨hc, ⟨rfl, rfl, trivial, hzero8, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩

private theorem fig8Op_chainGen {Γ : List (Ty (atomicSig ℓ Pt))} (ck : Expr (aFig8Ops) Γ ReductionDsl.BV256)
    (hck : ExprOps Fig8OpOK ck) : ExprOps Fig8OpOK (chainGenExpr ℓ Pt C Dh encPt encT lam ck) := by
  dsimp only [chainGenExpr, opSym, opPure, ExprOps]
  refine ⟨hck, ⟨rfl, trivial, ?_, trivial⟩, ⟨rfl, trivial, ?_, trivial⟩⟩ <;>
    simp [fig8UnliftedOpB, compMFOpB, compLitK]

private theorem fig8Op_aeadEnc : ExprOps Fig8OpOK (aeadEncExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [aeadEncExpr, opSym, opPure, opPtEncPk, ExprOps]
  repeat' first
    | exact fig8Op_pkLit _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fig8Op_aeadDec : ExprOps Fig8OpOK (aeadDecExpr ℓ Pt C Dh encPt encT lam) := by
  have hzero8 : Fig8OpOK (.inl (.inl (.bytesLit 8 (List.replicate 8 0#8)))) := by
    simp [fig8UnliftedOpB, compMFOpB, compLitK]
  dsimp only [aeadDecExpr, opSym, opPure, opPtEncPk, ExprOps]
  repeat' first
    | exact fig8Op_pkLit _
    | exact fig8Op_optBytesEq _ _ trivial trivial
    | exact hzero8
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fig8Op_appAux {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} (f : Expr (aFig8Ops)
      [a, .prod ReductionDsl.IdKey ReductionDsl.IdKey] b)
    (arg : Expr (aFig8Ops) Γ a) (vAux : Var Γ (.prod ReductionDsl.IdKey ReductionDsl.IdKey))
    (hf : ExprOps Fig8OpOK f) (harg : ExprOps Fig8OpOK arg) :
    ExprOps Fig8OpOK (appAux ℓ Pt C Dh encPt encT lam f arg vAux) :=
  ⟨harg, (exprOps_renameM f _).2 hf⟩

private theorem fig8Op_unitsPow : ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
      ExprOps Fig8OpOK (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k)
  | 0, _ => ⟨trivial, trivial⟩
  | k + 1, _ => ⟨fig8Op_unitsPow k, trivial, trivial⟩

private theorem fig8Op_fsSend : ExprOps Fig8OpOK (fsSendExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fsSendExpr, ExprOps]
  exact ⟨fig8Op_chainGen _ trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩,
    fig8Op_appAux _ _ _ fig8Op_aeadEnc ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩

private theorem fig8Op_fsRecv (B0 B : ℕ) : ExprOps Fig8OpOK (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B) := by
  dsimp only [fsRecvExpr, ExprOps]
  refine ⟨fig8Op_lPubOf _ trivial, trivial, ⟨⟨by simp, ?_, by simp⟩, trivial,
      ⟨fig8Op_appAux _ _ _ fig8Op_aeadDec (by dsimp only [ExprOps]; simp),
        trivial, by simp⟩⟩⟩
  refine ⟨by simp, ⟨⟨⟨by simp, fig8Op_unitsPow 15⟩, by simp, ⟨fig8Op_chainGen _ trivial, by simp⟩⟩,
      fig8Op_chainGen _ trivial, by simp⟩,
    trivial⟩

private theorem fig8Op_eqM : ExprOps Fig8OpOK (eqMExpr ℓ Pt C Dh encPt encT lam) :=
  ⟨⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    fig8Op_optBytesEq _ _ trivial trivial, ⟨rfl, trivial, trivial⟩⟩

private theorem fig8Op_lctEqBody {Γ : List (Ty (atomicSig ℓ Pt))} (c1 c2 : Expr (aFig8Ops) Γ ReductionDsl.lctT)
    (h1 : ExprOps Fig8OpOK c1) (h2 : ExprOps Fig8OpOK c2) :
    ExprOps Fig8OpOK (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2) :=
  ⟨⟨h1, h2⟩, ⟨rfl, h1, h2⟩, ⟨rfl, h1, h2⟩, ⟨rfl, h1, h2⟩⟩

private theorem fig8Op_smEqCt : ExprOps Fig8OpOK (smEqCtExpr ℓ Pt C Dh encPt encT lam) :=
  ⟨⟨trivial, trivial⟩, fig8Op_optPtEq _ _ trivial trivial, fig8Op_lctEqBody _ _ trivial trivial⟩

private theorem fig8Op_defaultE : ExprOps Fig8OpOK (defaultEExpr ℓ Pt C Dh encPt encT lam) := by
  refine ⟨trivial, ⟨⟨?_, trivial⟩, ⟨rfl, trivial⟩⟩, ⟨rfl, trivial⟩⟩
  simp [fig8UnliftedOpB, compMFOpB, compLitK]

theorem exprOps_smOpMacro (o) : ExprOps Fig8OpOK (smOpMacro ℓ Pt C Dh encPt encT lam o) := by
  cases o with
  | init | send | receive _ | injOK | stOK | relabelSt => trivial
  | eqMsg => exact fig8Op_eqM
  | eqCt => exact fig8Op_smEqCt
  | blank => exact ⟨trivial, rfl, trivial⟩

theorem exprOps_ckaOpMacro (B0 : ℕ) (o) : ExprOps Fig8OpOK (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) := by
  cases o with
  | ckaInitA => exact ⟨rfl, trivial, rfl, trivial⟩
  | ckaInitB | prngInit => trivial
  | ckaSend =>
    exact ⟨trivial, ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial, trivial⟩,
      ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial⟩⟩
  | ckaReceive =>
    exact ⟨trivial, ⟨trivial, rfl, trivial⟩, ⟨trivial, rfl, trivial, trivial⟩⟩
  | prngUp => exact ⟨rfl, rfl, trivial⟩
  | fsInitSender => exact ⟨trivial, trivial⟩
  | fsInitReceiver => exact ⟨trivial, trivial, trivial⟩
  | fsSend => exact fig8Op_fsSend
  | fsReceive B => exact fig8Op_fsRecv B0 B
  | eqT | eqI | lamI => exact ⟨rfl, trivial⟩
  | eqM => exact fig8Op_eqM
  | eqE => exact fig8Op_lctEqBody _ _ trivial trivial
  | defaultE => exact fig8Op_defaultE

private theorem fig8Op_splitIn : ExprOps Fig8OpOK (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) :=
  ⟨trivial, fig8Op_idKeyLit _, fig8Op_idKeyLit _⟩

private theorem fig8Op_adaptQDF : ExprOps Fig8OpOK (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptQDF, ExprOps]; trivial

private theorem fig8Op_adaptRDF : ExprOps Fig8OpOK (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptRDF, ExprOps]; trivial

theorem redOps_compileSmDFAtomic [SampleableType Pt] (R) :
    RedOps Fig8OpOK (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R exprOps_smOpMacro
      (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial)
      fig8Op_splitIn trivial fig8Op_adaptQDF fig8Op_adaptRDF trivial trivial)
    trivial trivial trivial

theorem redOps_compileCkaDFAtomic [SampleableType Pt] (B0 : ℕ) (R) :
    RedOps Fig8OpOK (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro B0)
      (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial)
      fig8Op_splitIn trivial fig8Op_adaptQDF fig8Op_adaptRDF trivial trivial)
    trivial trivial trivial

theorem redOps_compilePrngDFAtomic [SampleableType Pt] (B0 : ℕ) (R) :
    RedOps Fig8OpOK (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro B0)
      (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial)
      fig8Op_splitIn trivial fig8Op_adaptQDF fig8Op_adaptRDF trivial trivial)
    trivial trivial trivial

theorem redOps_compileFsDFAtomic [SampleableType Pt] (B0 : ℕ) (R) :
    RedOps Fig8OpOK (compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro B0)
      (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial)
      fig8Op_splitIn trivial fig8Op_adaptQDF fig8Op_adaptRDF trivial trivial)
    trivial trivial trivial

/-! ### `BundlesMultiFsBase` (`compileFsMultiDFAtomic`) `RedOps` -/

private theorem fsPreOpB_imp_fig8Op (o : (atomicFsOps ℓ Pt C encT).Op) (ho : fsPreOpB C encT o) :
    fig8UnliftedOpB (Dh := Dh) (encPt := encPt) (lam := lam) (.inl o) = true := by
  rcases o with o₁ | _
  · dsimp only [fsPreOpB, Sum.elim] at ho
    dsimp only [fig8UnliftedOpB]
    cases o₁ with
    | signalMsgParse => rfl
    | _ => exact ho
  · rfl

private theorem exprOps_liftFsExpr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (he : ExprOps (fsPreOpB C encT) e) :
    ExprOps Fig8OpOK (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o a ih => exact ⟨fsPreOpB_imp_fig8Op o he.1, ih he.2⟩
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih => exact ih he
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2
  | and a b ih1 ih2 | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2
  | appendL _ a b ih1 ih2 | findB _ a b ih1 ih2 | anyB _ a b ih1 ih2
  | mapB _ a b ih1 ih2 | tget a b ih1 ih2 | letE a b ih1 ih2 =>
    exact ⟨ih1 he.1, ih2 he.2⟩
  | ite a b c ih1 ih2 ih3 | caseOpt a b c ih1 ih2 ih3 | caseSum a b c ih1 ih2 ih3
  | foldrB _ a b c ih1 ih2 ih3 | tset a b c ih1 ih2 ih3 =>
    exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩

private theorem compOps_liftBaseSamp [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag AtomicBaseUnif) (e : Expr (aFig8Ops) Γ ((ReductionDsl.atomicBaseSamplers ℓ Pt).sDom s))
    (he : ExprOps Fig8OpOK e) : CompOps Fig8OpOK (liftBaseSamp s e) := by
  rcases s with _ | _ | (_ | _ | _) <;> exact he

private theorem compOps_liftFsCoinComp [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t)
    (hc : CompOps (fsPreOpB C encT) c) :
    CompOps Fig8OpOK (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c) := by
  induction c with
  | ret e => exact exprOps_liftFsExpr e hc
  | bind c k ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite b c d ih1 ih2 | caseOpt b c d ih1 ih2 | caseSum b c d ih1 ih2 =>
    exact ⟨exprOps_liftFsExpr b hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | sample s e => exact compOps_liftBaseSamp s _ (exprOps_liftFsExpr e hc)
  | query g _ => exact nomatch g
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
    exact ⟨exprOps_liftFsExpr e hc.1, ih hc.2⟩
  | consumeFirstM _ l p mk ih =>
    exact ⟨exprOps_liftFsExpr l hc.1, ih hc.2.1, exprOps_liftFsExpr mk hc.2.2⟩
  | foldM _ l z f ih =>
    exact ⟨exprOps_liftFsExpr l hc.1, exprOps_liftFsExpr z hc.2.1, ih hc.2.2⟩

private theorem compOps_liftFsSlotComp [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : CompOps (fsPreOpB C encT) c) :
    CompOps Fig8OpOK (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c) := by
  induction c with
  | ret e | sample _ e | query _ e => exact exprOps_liftFsExpr e hc
  | bind c k ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite b c d ih1 ih2 | caseOpt b c d ih1 ih2 | caseSum b c d ih1 ih2 =>
    exact ⟨exprOps_liftFsExpr b hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
    exact ⟨exprOps_liftFsExpr e hc.1, ih hc.2⟩
  | consumeFirstM _ l p mk ih =>
    exact ⟨exprOps_liftFsExpr l hc.1, ih hc.2.1, exprOps_liftFsExpr mk hc.2.2⟩
  | foldM _ l z f ih =>
    exact ⟨exprOps_liftFsExpr l hc.1, exprOps_liftFsExpr z hc.2.1, ih hc.2.2⟩

private theorem compOps_liftNoQuerySlotComp [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (dflt : Expr (aFig8Ops) [] (.opt ReductionDsl.wireSaltCtT))
    (dfltM : Expr (aFig8Ops) [] (.opt ReductionDsl.PlainT))
    (hd : ExprOps Fig8OpOK dflt) (hdM : ExprOps Fig8OpOK dfltM)
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) (hc : CompOps (fsPreOpB C encT) c) :
    CompOps Fig8OpOK (liftNoQuerySlotComp dflt dfltM c) := by
  induction c with
  | ret e => exact exprOps_liftFsExpr e hc
  | bind c k ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite b c d ih1 ih2 | caseOpt b c d ih1 ih2 | caseSum b c d ih1 ih2 =>
    exact ⟨exprOps_liftFsExpr b hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | sample s e => exact compOps_liftBaseSamp s _ (exprOps_liftFsExpr e hc)
  | query g _ =>
    cases g with
    | enc => exact (exprOps_renameM dflt _).2 hd
    | dec => exact (exprOps_renameM dfltM _).2 hdM
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
    exact ⟨exprOps_liftFsExpr e hc.1, ih hc.2⟩
  | consumeFirstM _ l p mk ih =>
    exact ⟨exprOps_liftFsExpr l hc.1, ih hc.2.1, exprOps_liftFsExpr mk hc.2.2⟩
  | foldM _ l z f ih =>
    exact ⟨exprOps_liftFsExpr l hc.1, exprOps_liftFsExpr z hc.2.1, ih hc.2.2⟩

end Fig8Macros

section FsHelpers

variable {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

local notation "sSig" => atomicSig ℓ Pt

private theorem compMFOpB_imp_fsPureOpB (o : AtomicPureOp) (h : compMFOpB o = true) : fsPureOpB o = true := by
  cases o <;> first | rfl | exact h

private theorem fsPreOpB0_imp_fsPreOpB (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : fsPreOpB0 C encT o) : fsPreOpB C encT o := by
  rcases o with o₁ | _
  · exact compMFOpB_imp_fsPureOpB o₁ h
  · trivial

private theorem fsPreOpB0_pkLit {Γ : List (Ty (sSig))} (pk : PublicKey) : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, pk.bytes.toList_length]

private theorem fsPreOpB0_idKeyLit {Γ : List (Ty (sSig))} (ik : IdentityKey) : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8,
    CryptoVerification.E2E.toU8, ik.publicKey.bytes.toList_length]

private theorem fsPreOpB0_optBytesEq {Γ : List (Ty (sSig))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base (.bytes 32))))
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fsPreOpB0_optPtEq {Γ : List (Ty (sSig))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base .pt)))
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩,
    ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩

private theorem fsPreOpB0_eqFig8PubAd {Γ : List (Ty (sSig))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.fig8PubAdT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, fsPreOpB0_optPtEq C encT _ _ trivial trivial,
    ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
      ⟨rfl, trivial, trivial⟩, fsPreOpB0_optBytesEq C encT _ _ trivial trivial⟩⟩

private theorem fsPreOpB0_eqSlotAd {Γ : List (Ty (sSig))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, fsPreOpB0_eqFig8PubAd C encT _ _ trivial trivial⟩

private theorem fsPreOpB0_eqWireSaltCt {Γ : List (Ty (sSig))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSaltCtT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

private theorem fsPreOpB_lPubOf {Γ : List (Ty (sSig))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSaltCtT) (hc : ExprOps (fsPreOpB C encT) cV) :
    ExprOps (fsPreOpB C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr ℓ Pt C encT cV) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, ExprOps]
  refine ⟨hc, ?_⟩
  repeat' first
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fsPreOpB0_chainGen {Γ : List (Ty (sSig))}
    (ck : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.BV256) (hck : ExprOps (fsPreOpB0 C encT) ck) :
    ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.chainGenExpr ℓ Pt C encT ck) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.chainGenExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  refine ⟨hck, ?_⟩
  repeat' first
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fsPreOpB0_lIds {Γ : List (Ty (sSig))}
    (tE : Expr (atomicFsOps ℓ Pt C encT) Γ .nat) (ht : ExprOps (fsPreOpB0 C encT) tE) : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.lIdsExpr ℓ Pt C encT idOf tE) := by
  refine ⟨⟨ht, trivial⟩, ⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
  · show compMFOpB (.bytesLit 66 (lIds idOf 1).toList) = true
    simp [compMFOpB, compLitK]
  · show compMFOpB (.bytesLit 66 (lIds idOf 0).toList) = true
    simp [compMFOpB, compLitK]

private theorem fsPreOpB0_lHeader {Γ : List (Ty (sSig))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT) (ha : ExprOps (fsPreOpB0 C encT) aE) :
    ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.lHeaderExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩
  repeat' first
    | exact fsPreOpB0_pkLit C encT _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fsPreOpB0_eqWireSignalHdr {Γ : List (Ty (sSig))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSignalHdrT)
    (hx : ExprOps (fsPreOpB0 C encT) x) (hy : ExprOps (fsPreOpB0 C encT) y) : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    fsPreOpB0_optBytesEq C encT _ _ trivial trivial⟩

private theorem fsPreOpB0_aeadKEnc : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.aeadKEncExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  repeat' first
    | exact fsPreOpB0_pkLit C encT _
    | exact fsPreOpB0_idKeyLit C encT _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fsPreOpB_aeadKDec : ExprOps (fsPreOpB C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.aeadKDecExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (fsPreOpB0_idKeyLit C encT _)
    | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
        (fsPreOpB0_eqWireSignalHdr C encT _ _ trivial (fsPreOpB0_lHeader C encT _ trivial))
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fsPreOpB0_aeadREnc : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.aeadREncExpr ℓ Pt C encT idOf) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.aeadREncExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact fsPreOpB0_idKeyLit C encT _
    | exact (exprOps_renameM (Computational.Proofs.ReductionDsl.FsAtomicOps.aeadKEncExpr ℓ Pt C encT idOf) _).2
        (fsPreOpB0_aeadKEnc C encT idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fsPreOpB_aeadRDec : ExprOps (fsPreOpB C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.aeadRDecExpr ℓ Pt C encT idOf) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.aeadRDecExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (fsPreOpB0_idKeyLit C encT _)
    | exact (exprOps_renameM (Computational.Proofs.ReductionDsl.FsAtomicOps.aeadKDecExpr ℓ Pt C encT idOf) _).2
        (fsPreOpB_aeadKDec C encT idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fsPreOpB0_signalEncodeSerOnly : ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr ℓ Pt C encT) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact fsPreOpB0_idKeyLit C encT _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fsPreOpB0_sampleIdeal {ι : Type} {T : OracleSpec ι} {I : Iface (sSig) T}
    (sampU : ∀ {Γ : List (Ty (sSig))} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (sSig))} (b : AtomicBaseUnif), CompOps (fsPreOpB0 C encT) (sampU (Γ := Γ) b)) :
    CompOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp ℓ Pt C encT sampU) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp,
    Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp,
    Computational.Proofs.ReductionDsl.FsAtomicOps.saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, CompOps, ExprOps]
  repeat' first
    | exact hU _
    | exact fsPreOpB0_lHeader C encT _ trivial
    | exact (exprOps_renameM
        (Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr ℓ Pt C encT) _).2
        (fsPreOpB0_signalEncodeSerOnly C encT)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fsPreOpB_hybOpMacro [DecidableEq Pt] (o) : ExprOps (fsPreOpB C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicBundles.hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (fsPreOpB0_chainGen C encT _ trivial)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (fsPreOpB0_aeadREnc C encT idOf)
  · exact fsPreOpB_aeadRDec C encT idOf
  · trivial
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
      (fsPreOpB0_eqFig8PubAd C encT _ _ trivial trivial)
  · exact ⟨by show fsPureOpB .plainEq = true; rfl, trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
      (fsPreOpB0_eqWireSaltCt C encT _ _ trivial trivial)
  · trivial

private theorem fsPreOpB_swOpMacro [DecidableEq Pt] (o) : ExprOps (fsPreOpB C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (fsPreOpB0_aeadKEnc C encT idOf)
  · exact fsPreOpB_aeadKDec C encT idOf
  · trivial
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
      (fsPreOpB0_eqSlotAd C encT _ _ trivial trivial)
  · exact ⟨by show fsPureOpB .plainEq = true; rfl, trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
      (fsPreOpB0_eqWireSaltCt C encT _ _ trivial trivial)
  · exact ⟨by show fsPureOpB .bv256Eq = true; rfl, trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (fsPreOpB0_aeadREnc C encT idOf)
  · exact fsPreOpB_aeadRDec C encT idOf
  · trivial
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
      (fsPreOpB0_eqSlotAd C encT _ _ trivial trivial)
  · exact ⟨by show fsPureOpB .plainEq = true; rfl, trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
      (fsPreOpB0_eqWireSaltCt C encT _ _ trivial trivial)
  · exact ⟨by show fsPureOpB .bv256Eq = true; rfl, trivial, trivial⟩
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (fsPreOpB0_lIds C encT idOf _ trivial)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _ (fsPreOpB0_lHeader C encT _ trivial)
  · exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
      (fsPreOpB0_eqWireSignalHdr C encT _ _ trivial trivial)
  · exact ⟨by show fsPureOpB .fitPlain = true; rfl, trivial⟩

private theorem fsPreOpB_compilePrgZero [DecidableEq Pt] {Γ t} (c) : CompOps (fsPreOpB C encT)
      (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) (Γ := Γ) (t := t) c) := by
  refine compOps_compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
    (fsPreOpB_hybOpMacro C encT idOf) ?_ (fun g => nomatch g) c
  intro s
  rcases s with (e | ⟨⟩) | (_ | _ | (_ | _))
  · exact nomatch e
  · dsimp only [prgZeroMacroBundle]
    exact CompOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
      (fsPreOpB0_sampleIdeal (ℓ := ℓ) C encT _ (fun _ => trivial))
  all_goals trivial

private theorem fsPreOpB_compileMulti [DecidableEq Pt] {Γ t} (c) : CompOps (fsPreOpB C encT)
      (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) (Γ := Γ) (t := t) c) :=
  compOps_compilePureComp _ (fsPreOpB_hybOpMacro C encT idOf)
    (fun s => by
      rcases s with ⟨⟩ | (_ | _ | (_ | _))
      · dsimp only [multiMacroBundle]
        exact CompOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
          (fsPreOpB0_sampleIdeal (ℓ := ℓ) C encT _ (fun _ => trivial))
      all_goals trivial)
    (fun g => by cases g <;> trivial) c

private theorem fsPreOpB_compileSlotSw [DecidableEq Pt] {Γ t} (c) : CompOps (fsPreOpB C encT)
      (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) (Γ := Γ) (t := t) c) :=
  compOps_compilePureComp _ (fsPreOpB_swOpMacro C encT idOf)
    (fun s => by
      rcases s with ⟨⟩ | (_ | _ | (_ | _))
      · dsimp only [slotSwMacroBundle]
        exact CompOps.mono (fsPreOpB0_imp_fsPreOpB C encT) _
          (fsPreOpB0_sampleIdeal (ℓ := ℓ) C encT _ (fun _ => trivial))
      · trivial
      · trivial
      · exact ⟨trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
      · trivial)
    (fun g => by cases g <;> trivial) c

end FsHelpers

section MultiFsRouter

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}

local notation "Fig8OpOK" =>
  (fun o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op => fig8UnliftedOpB o = true)

omit [SampleableType Pt] in
private theorem fig8Op_initHybSessSt : ExprOps Fig8OpOK (initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam) :=
  exprOps_liftFsExpr _ (exprOps_compilePureExpr _ (fsPreOpB_hybOpMacro C encT idOf) _)

private theorem fig8Op_slotOtccaImpl (nf : Bool) (qSim : ℕ) (g) :
    CompOps Fig8OpOK (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim g) := by
  have hnone1 : ExprOps Fig8OpOK (.none : Expr _ [] (.opt ReductionDsl.wireSaltCtT)) := trivial
  have hnone2 : ExprOps Fig8OpOK (.none : Expr _ [] (.opt ReductionDsl.PlainT)) := trivial
  cases g with
  | enc =>
    exact ⟨⟨trivial, trivial⟩, (compOps_renameM _ _).2 (compOps_liftNoQuerySlotComp .none .none hnone1 hnone2 _
        (fsPreOpB_compileSlotSw C encT idOf _)),
      trivial, trivial, trivial, trivial⟩
  | dec =>
    exact ⟨⟨trivial, trivial⟩, (compOps_renameM _ _).2 (compOps_liftNoQuerySlotComp .none .none hnone1 hnone2 _
        (fsPreOpB_compileSlotSw C encT idOf _)),
      trivial, trivial, trivial, trivial⟩

private theorem fig8Op_liftSlotHybStep {qTy rTy : Ty (atomicSig ℓ Pt)} (nf : Bool) (qSim : ℕ)
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) [qTy, hybSessStTy ℓ Pt]
      (.prod rTy (hybSessStTy ℓ Pt)))
    (hc : CompOps (fsPreOpB C encT) c) :
    CompOps Fig8OpOK (liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim c) := by
  have henv : ∀ ⦃u⦄ (v : Var [qTy, hybSessStTy ℓ Pt] u),
      ExprOps (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) Fig8OpOK
        (envSwapFst2 (r := .tbl (saltSlotStAtomTy ℓ Pt)) v) := by
    intro u v
    cases v with
    | zero => dsimp only [envSwapFst2, ExprOps]; trivial
    | succ w =>
      cases w with
      | zero => dsimp only [envSwapFst2, ExprOps]; trivial
      | succ z => exact nomatch z
  exact ⟨compOps_substQueryComp (fun s {_} e => liftBaseSamp s e)
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
      (fun s {_} e he => compOps_liftBaseSamp s e he)
      (fig8Op_slotOtccaImpl nf qSim)
      envSwapFst2 henv (.snd (.var (.succ .zero))) (exprOps_snd_var (.succ .zero))
      (liftFsSlotComp c) (compOps_liftFsSlotComp c hc),
    trivial, trivial, trivial⟩

omit [SampleableType Pt] in
private theorem fig8Op_mapRrWithPub {Γ : List (Ty (atomicSig ℓ Pt))}
    (optRrE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.fsRrT ReductionDsl.PlainT)))
    (pubE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.lpubT)
    (h1 : ExprOps Fig8OpOK optRrE) (h2 : ExprOps Fig8OpOK pubE) :
    ExprOps Fig8OpOK (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam optRrE pubE) :=
  ⟨h1, trivial, trivial, trivial, trivial, trivial, trivial,
    exprOps_exprWk1 (exprOps_exprWk1 (exprOps_exprWk1 h2)), trivial⟩

private theorem fig8Op_runLazyPubSess {sTy : Ty (atomicSig ℓ Pt)}
    (mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy)
    (trS chS csS crS dlS ijS) (hInit : CompOps Fig8OpOK mkInit)
    (hTr : CompOps Fig8OpOK trS) (hCh : CompOps Fig8OpOK chS)
    (hCs : CompOps Fig8OpOK csS) (hCr : CompOps Fig8OpOK crS)
    (hDl : CompOps Fig8OpOK dlS) (hIj : CompOps Fig8OpOK ijS) (g : FSAEADTag) : CompOps Fig8OpOK
      (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g) := by
  have hens : CompOps Fig8OpOK (ensureSessInit ℓ Pt C Dh encPt encT lam mkInit) :=
    ⟨trivial, (compOps_renameM mkInit _).2 hInit, trivial⟩
  cases g with
  | tr =>
    exact ⟨trivial, (compOps_renameM _ _).2 hens, ⟨⟨trivial, trivial⟩, trivial⟩,
      (compOps_renameM trS _).2 hTr, trivial, trivial, trivial⟩
  | ch =>
    exact ⟨trivial, (compOps_renameM _ _).2 hens, ⟨⟨trivial, trivial⟩, trivial, trivial⟩,
      (compOps_renameM chS _).2 hCh, trivial, trivial, trivial⟩
  | cs =>
    exact ⟨trivial, (compOps_renameM _ _).2 hens, (compOps_renameM csS _).2 hCs,
      trivial, trivial, trivial⟩
  | cr =>
    exact ⟨trivial, (compOps_renameM _ _).2 hens, (compOps_renameM crS _).2 hCr,
      trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  | dl =>
    exact ⟨exprOps_liftFsExpr _ (fsPreOpB_lPubOf C encT _ trivial),
      ⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 hens,
      ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM dlS _).2 hDl, trivial,
      fig8Op_mapRrWithPub _ _ trivial trivial, trivial, trivial⟩
  | ij =>
    exact ⟨exprOps_liftFsExpr _ (fsPreOpB_lPubOf C encT _ trivial),
      ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial,
      (compOps_renameM _ _).2 hens, ⟨⟨trivial, trivial⟩, trivial⟩,
      (compOps_renameM ijS _).2 hIj, trivial,
      fig8Op_mapRrWithPub _ _ trivial trivial, trivial, trivial⟩

private theorem fig8Op_routerQueryMacro (stage la : Bool) (j qR : ℕ) (g) : CompOps Fig8OpOK
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g) := by
  have hcsReal : CompOps Fig8OpOK (realCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la) :=
    compOps_liftFsCoinComp _ (fsPreOpB_compilePrgZero C encT idOf _)
  have hrealStep := fun (jP mS : ℕ) => fig8Op_runLazyPubSess (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
    (realTrStep ℓ Pt C Dh encPt encT idOf lam jP mS) (realChStep ℓ Pt C Dh encPt encT idOf lam jP mS)
    (realCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la) (realCrStep ℓ Pt C Dh encPt encT lam)
    (realDlStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jP mS la)
    (realIjStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jP mS la) ⟨trivial, fig8Op_initHybSessSt⟩
    (compOps_liftFsCoinComp _ (fsPreOpB_compilePrgZero C encT idOf _))
    (compOps_liftFsCoinComp _ (fsPreOpB_compilePrgZero C encT idOf _)) hcsReal ⟨trivial, trivial⟩
    (compOps_liftFsCoinComp _ (fsPreOpB_compilePrgZero C encT idOf _))
    (compOps_liftFsCoinComp _ (fsPreOpB_compilePrgZero C encT idOf _)) (toFsTag g)
  have hslotStep := fun (nf : Bool) (N : ℕ) => fig8Op_runLazyPubSess
    (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
    (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N)
    (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N)
    (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) (2 * qR + 4) la)
    (slotCrStep ℓ Pt C Dh encPt encT lam)
    (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N la)
    (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N la)
    ⟨trivial, fig8Op_initHybSessSt, trivial, trivial⟩
    (fig8Op_liftSlotHybStep nf _ _ (fsPreOpB_compileMulti C encT idOf _))
    (fig8Op_liftSlotHybStep nf _ _ (fsPreOpB_compileMulti C encT idOf _))
    ⟨trivial, (compOps_renameM _ _).2 hcsReal, trivial, trivial, trivial⟩
    ⟨trivial, trivial⟩
    (fig8Op_liftSlotHybStep nf _ _ (fsPreOpB_compileMulti C encT idOf _))
    (fig8Op_liftSlotHybStep nf _ _ (fsPreOpB_compileMulti C encT idOf _)) (toFsTag g)
  dsimp only [routerQueryMacro]
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ?_, ?_⟩
  · cases stage
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hslotStep _ _),
        trivial, trivial, trivial, trivial, trivial⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hrealStep _ _),
        trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  · cases stage
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hrealStep _ _),
        trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hslotStep _ _),
        trivial, trivial, trivial, trivial, trivial⟩

theorem redOps_compileFsMultiDFAtomic (stage la : Bool) (j qep qR B0 : ℕ) (R) :
    RedOps Fig8OpOK (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) := by
  dsimp only [compileFsMultiDFAtomic]
  split_ifs
  · exact redOps_substQueryRed _ _ _ _
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      (fun _ {_} _ he => he)
      (fig8Op_routerQueryMacro stage la j qR)
      (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro B0)
        (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial)
        fig8Op_splitIn trivial fig8Op_adaptQDF fig8Op_adaptRDF trivial trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

end MultiFsRouter

/-! ## 3. Unconditional `RedOps`, `RedQueriesIn`, and `RedGenOK1` for All 7 `DeliverForge` Families -/

section DeliverForgeClamped

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

omit [SampleableType Pt] in
private theorem redOps_dummyFig8SmDFRed {ιT : Type} {T : OracleSpec ιT} (I : Iface (atomicSig ℓ Pt) T) :
    RedOps (fun o => fig8UnliftedOpB o = true) (dummyFig8SmDFRed ℓ C Dh encPt encT lam I) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

private theorem redOps_raw_challSimDF (qep' : ℕ) : RedOps (fun o => fig8UnliftedOpB o = true)
      (v1SessionRedsHaltedRaw ℓ C K idA idB Dh encPt encT decT lam qep' q).challSimDF := by
  rw [v1SessionRedsHaltedRaw_eq]
  exact redOps_compileSmDFAtomic _

private theorem redOps_raw_B_cka (qep' : ℕ) (tL : Option ℕ) (t : ℕ) : RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedRaw ℓ C K idA idB Dh encPt encT decT lam qep' q).B_cka tL t) := by
  rw [v1SessionRedsHaltedRaw_eq]
  exact redOps_compileCkaDFAtomic _ _

private theorem redOps_raw_B_prng (qep' : ℕ) (tL : Option ℕ) (t : ℕ) : RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedRaw ℓ C K idA idB Dh encPt encT decT lam qep' q).B_prng tL t) := by
  rw [v1SessionRedsHaltedRaw_eq]
  exact redOps_compilePrngDFAtomic _ _

private theorem redOps_raw_B_fs (qep' : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedRaw ℓ C K idA idB Dh encPt encT decT lam qep' q).B_fs
        stage la j tL t) := by
  rw [v1SessionRedsHaltedRaw_eq]
  dsimp only [v1SessionRedsPaper, redFSAuthDFCasePaperMultiAtomicProg]
  split_ifs
  · dsimp only [redFSAuthDFShiftedDir2PaperMultiAtomicProg]
    split_ifs <;> [exact redOps_compileFsMultiDFAtomic _ _ _ _ _ _ _; exact redOps_compileFsDFAtomic 0 _]
  · dsimp only [redFSAuthDFShiftedPaperMultiAtomicProg]
    split_ifs <;> [exact redOps_compileFsMultiDFAtomic _ _ _ _ _ _ _; exact redOps_compileFsDFAtomic 0 _]
  · dsimp only [redFSAuthDFPaperMultiAtomicProg]
    split_ifs <;> [exact redOps_compileFsMultiDFAtomic _ _ _ _ _ _ _; exact redOps_compileFsDFAtomic 0 _]

private theorem redOps_raw_B_cka_u (qep' : ℕ) (tL : Option ℕ) (par : Bool) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedRaw ℓ C K idA idB Dh encPt encT decT lam qep' q).B_cka_u
        tL par) := by
  rw [v1SessionRedsHaltedRaw_eq]
  exact redOps_compileCkaDFAtomic _ _

private theorem redOps_raw_B_prng_u (qep' : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedRaw ℓ C K idA idB Dh encPt encT decT lam qep' q).B_prng_u
        tL par t) := by
  rw [v1SessionRedsHaltedRaw_eq]
  dsimp only [v1SessionRedsPaper, redPRNGAuthDFPaperBucketHybridAtomicProg]
  split_ifs
  · exact redOps_compilePrngDFAtomic _ _
  · exact redOps_compilePrngDFAtomic _ _
  · exact redOps_compilePrngDFAtomic 0 _

private theorem redOps_raw_B_fs_u (qep' : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedRaw ℓ C K idA idB Dh encPt encT decT lam qep' q).B_fs_u
        stage la j tL par t) := by
  rw [v1SessionRedsHaltedRaw_eq]
  dsimp only [v1SessionRedsPaper]
  split_ifs
  · dsimp only [redFSAuthDFPaperMultiBucketAtomicProg]
    split_ifs <;> [exact redOps_compileFsMultiDFAtomic _ _ _ _ _ _ _; exact redOps_compileFsDFAtomic 0 _]
  · exact redOps_compileFsDFAtomic 0 _

/-- **1. `challSimDF` pre-lift `RedOps` on `v1SessionRedsHaltedClamped`.** -/
theorem v1SessionRedsHaltedClamped_challSimDF_redOps : RedOps (fun o => fig8UnliftedOpB o = true)
      (v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF := by
  rw [v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]
  split_ifs
  · exact redOps_raw_challSimDF C K idA idB Dh encPt encT decT lam q qep
  · exact redOps_raw_challSimDF C K idA idB Dh encPt encT decT lam q (q + 4)

/-- **2. `B_cka` pre-lift `RedOps` on `v1SessionRedsHaltedClamped` (for all `tL, t`).** -/
theorem v1SessionRedsHaltedClamped_B_cka_redOps (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]
  split_ifs
  · exact redOps_raw_B_cka C K idA idB Dh encPt encT decT lam q qep tL t
  · dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs
    · exact redOps_raw_B_cka C K idA idB Dh encPt encT decT lam q (q + 4) tL t
    · exact redOps_dummyFig8SmDFRed C Dh encPt encT lam _

/-- **3. `B_prng` pre-lift `RedOps` on `v1SessionRedsHaltedClamped` (for all `tL, t`).** -/
theorem v1SessionRedsHaltedClamped_B_prng_redOps (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]
  split_ifs
  · exact redOps_raw_B_prng C K idA idB Dh encPt encT decT lam q qep tL t
  · dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs
    · exact redOps_raw_B_prng C K idA idB Dh encPt encT decT lam q (q + 4) tL t
    · exact redOps_dummyFig8SmDFRed C Dh encPt encT lam _

/-- **4. `B_fs` pre-lift `RedOps` on `v1SessionRedsHaltedClamped` (for all `stage, la, j, tL, t`).** -/
theorem v1SessionRedsHaltedClamped_B_fs_redOps (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]
  split_ifs
  · exact redOps_raw_B_fs C K idA idB Dh encPt encT decT lam q qep stage la j tL t
  · dsimp only [clampSessionCostedReductions, clampDFFsRed]
    split_ifs
    · exact redOps_raw_B_fs C K idA idB Dh encPt encT decT lam q (q + 4) stage la j tL t
    · exact redOps_dummyFig8SmDFRed C Dh encPt encT lam _

/-- **5. `B_cka_u` pre-lift `RedOps` on `v1SessionRedsHaltedClamped` (for all `tL, par`).** -/
theorem v1SessionRedsHaltedClamped_B_cka_u_redOps (tL : Option ℕ) (par : Bool) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u
        tL par) := by
  rw [v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]
  split_ifs
  · exact redOps_raw_B_cka_u C K idA idB Dh encPt encT decT lam q qep tL par
  · dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact redOps_raw_B_cka_u C K idA idB Dh encPt encT decT lam q (q + 4) tL par
    · exact redOps_dummyFig8SmDFRed C Dh encPt encT lam _

/-- **6. `B_prng_u` pre-lift `RedOps` on `v1SessionRedsHaltedClamped` (for all `tL, par, t`).** -/
theorem v1SessionRedsHaltedClamped_B_prng_u_redOps (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u
        tL par t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]
  split_ifs
  · exact redOps_raw_B_prng_u C K idA idB Dh encPt encT decT lam q qep tL par t
  · dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact redOps_raw_B_prng_u C K idA idB Dh encPt encT decT lam q (q + 4) tL par t
    · exact redOps_dummyFig8SmDFRed C Dh encPt encT lam _

/-- **7. `B_fs_u` pre-lift `RedOps` on `v1SessionRedsHaltedClamped` (for all `stage, la, j, tL, par, t`).** -/
theorem v1SessionRedsHaltedClamped_B_fs_u_redOps (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]
  split_ifs
  · exact redOps_raw_B_fs_u C K idA idB Dh encPt encT decT lam q qep stage la j tL par t
  · dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact redOps_raw_B_fs_u C K idA idB Dh encPt encT decT lam q (q + 4) stage la j tL par t
    · exact redOps_dummyFig8SmDFRed C Dh encPt encT lam _

/-! ### Post-lift `RedOps sessPureOpB` + `RedQueriesIn sessFlatTag` + Closed CKA/PRNG `RedGenOK1` -/

end DeliverForgeClamped

/-! ## 4. `simFig8` and `simDeliverForge` Outer Wrapper `RedOps` Reduction -/

section SimWrappers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

/-- Clamped `simFig8` equals `simFig8RedProgHalted` at `min qep (q + 4)`. -/
theorem v1SessionRedsHaltedClamped_simFig8_eq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).simFig8 =
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHalted
      (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q := by
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT
        decT lam hle, Nat.min_eq_left hle, v1SessionRedsHaltedRaw_eq]
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT
        decT lam (Nat.lt_of_not_ge hle), Nat.min_eq_right (Nat.le_of_not_ge hle)]
    simp [v1SessionRedsHaltedRaw_eq]

/-- Clamped `simDeliverForge` equals `simDeliverForgeRedProgHalted` at `min qep (q + 4)`. -/
theorem v1SessionRedsHaltedClamped_simDeliverForge_eq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).simDeliverForge =
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted
      (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q := by
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT
        decT lam hle, Nat.min_eq_left hle, v1SessionRedsHaltedRaw_eq]
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT
        decT lam (Nat.lt_of_not_ge hle), Nat.min_eq_right (Nat.le_of_not_ge hle)]
    simp [v1SessionRedsHaltedRaw_eq]

end SimWrappers

end Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
